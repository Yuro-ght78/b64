// b64.cpp - Fast, streaming, single-file Base64 encoder/decoder (RFC 4648)
//
// Build:   g++ -std=c++17 -O3 -o b64 b64.cpp
//          clang++ -std=c++17 -O3 -o b64 b64.cpp
//          cl /std:c++17 /O2 /EHsc b64.cpp
//
// Features:
//   * Standard and URL-safe alphabets, optional padding, optional line wrapping
//   * Streaming (constant memory): any file size, stdin/stdout pipes
//   * Table-driven encoder (12-bit pair lookup), 4-chars-at-a-time decoder
//   * Safe output: written to a temporary file, fsync'ed, then atomically renamed;
//     an existing destination is never touched unless the whole run succeeds;
//     refuses to write onto its own input file
//   * Strict mode (padding + zero trailing bits) separate from whitespace policy
//   * Exact error offsets; guards against alphabet mix-ups when skipping garbage
//   * Built-in tests: --selftest, --fuzz N [--seed S], --bench [MiB]
//   * libFuzzer entry point (build with clang, add -DB64_LIBFUZZER and
//     -fsanitize=fuzzer,address,undefined; see README)
//
// License: MIT

#include <algorithm>
#include <cerrno>
#include <chrono>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <initializer_list>
#include <string>
#include <vector>

#include <sys/stat.h>
#include <sys/types.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <fcntl.h>
#include <io.h>
#include <process.h>
#include <windows.h>
#else
#include <sys/resource.h>
#include <unistd.h>
#endif

namespace {

constexpr const char* kVersion = "1.1.0";
constexpr char kAlphaStd[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
constexpr char kAlphaUrl[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
constexpr size_t kIoBuf = size_t(1) << 20;            // 1 MiB I/O buffers
constexpr size_t kEncChunk = 3u * 32768u;             // encode block (multiple of 3)
constexpr unsigned long long kMaxWrap = 1ull << 30;   // sane upper bound for --wrap
static_assert(kEncChunk % 3 == 0, "encode chunk must be a multiple of 3");

bool is_ws(int c) { return c == ' ' || c == '\t' || c == '\n' || c == '\v' || c == '\f' || c == '\r'; }

// ---------------------------------------------------------------------------
// Buffered output sink: FILE*, in-memory string (tests) or discard (benchmark)
// ---------------------------------------------------------------------------
class Output {
 public:
  Output() : null_(true) {}
  explicit Output(FILE* f) : f_(f), buf_(kIoBuf) {}
  explicit Output(std::string* s) : str_(s) {}

  bool write(const void* data, size_t n) {
    if (!ok_) return false;
    if (null_) return true;
    const char* p = static_cast<const char*>(data);
    if (str_) {
      str_->append(p, n);
      return true;
    }
    if (n >= buf_.size()) {
      if (!flush_buffer()) return false;
      if (fwrite(p, 1, n, f_) != n) ok_ = false;
      return ok_;
    }
    if (n > buf_.size() - pos_ && !flush_buffer()) return false;
    std::memcpy(buf_.data() + pos_, p, n);
    pos_ += n;
    return true;
  }

  // Writes buffered data and flushes the stdio layer; returns false on any error.
  bool flush() {
    if (!flush_buffer()) return false;
    if (f_ && fflush(f_) != 0) ok_ = false;
    return ok_;
  }

 private:
  bool flush_buffer() {
    if (pos_ && ok_) {
      if (fwrite(buf_.data(), 1, pos_, f_) != pos_) ok_ = false;
    }
    pos_ = 0;
    return ok_;
  }

  FILE* f_ = nullptr;
  std::string* str_ = nullptr;
  bool null_ = false;
  std::vector<char> buf_;
  size_t pos_ = 0;
  bool ok_ = true;
};

// ---------------------------------------------------------------------------
// Streaming encoder
// ---------------------------------------------------------------------------
class Encoder {
 public:
  Encoder(bool url, bool pad, size_t wrap)
      : alpha_(url ? kAlphaUrl : kAlphaStd), pad_(pad), wrap_(wrap),
        tab_(4096), cbuf_(kEncChunk / 3 * 4) {
    for (unsigned i = 0; i < 4096; ++i) {
      tab_[i].c[0] = alpha_[i >> 6];
      tab_[i].c[1] = alpha_[i & 63];
    }
  }

  bool feed(const uint8_t* p, size_t n, Output& out) {
    while (carry_n_ && carry_n_ < 3 && n) {
      carry_[carry_n_++] = *p++;
      --n;
    }
    if (carry_n_ == 3) {
      if (!emit(carry_, 3, out)) return false;
      carry_n_ = 0;
    }
    size_t full = n / 3 * 3;
    if (full && !emit(p, full, out)) return false;
    p += full;
    n -= full;
    while (n) {
      carry_[carry_n_++] = *p++;
      --n;
    }
    return true;
  }

  bool finish(Output& out) {
    char t[4];
    size_t len = 0;
    if (carry_n_ == 1) {
      uint32_t v = carry_[0];
      t[len++] = alpha_[v >> 2];
      t[len++] = alpha_[(v & 3) << 4];
      if (pad_) { t[len++] = '='; t[len++] = '='; }
    } else if (carry_n_ == 2) {
      uint32_t v = (uint32_t(carry_[0]) << 8) | carry_[1];
      t[len++] = alpha_[v >> 10];
      t[len++] = alpha_[(v >> 4) & 63];
      t[len++] = alpha_[(v & 15) << 2];
      if (pad_) t[len++] = '=';
    }
    carry_n_ = 0;
    if (len && !put(t, len, out)) return false;
    if (wrap_ && col_ > 0) {
      col_ = 0;
      if (!out.write("\n", 1)) return false;
    }
    return true;
  }

 private:
  struct Pair { char c[2]; };

  bool emit(const uint8_t* s, size_t len, Output& out) {
    while (len) {
      size_t take = std::min(len, kEncChunk);
      char* o = cbuf_.data();
      for (size_t i = 0; i < take; i += 3) {
        uint32_t v = (uint32_t(s[i]) << 16) | (uint32_t(s[i + 1]) << 8) | s[i + 2];
        std::memcpy(o, tab_[v >> 12].c, 2);
        std::memcpy(o + 2, tab_[v & 0xFFF].c, 2);
        o += 4;
      }
      if (!put(cbuf_.data(), size_t(o - cbuf_.data()), out)) return false;
      s += take;
      len -= take;
    }
    return true;
  }

  bool put(const char* s, size_t n, Output& out) {
    if (!wrap_) return out.write(s, n);
    while (n) {
      size_t room = wrap_ - col_;
      size_t t = n < room ? n : room;
      if (!out.write(s, t)) return false;
      s += t;
      n -= t;
      col_ += t;
      if (col_ == wrap_) {
        if (!out.write("\n", 1)) return false;
        col_ = 0;
      }
    }
    return true;
  }

  const char* alpha_;
  bool pad_;
  size_t wrap_;
  size_t col_ = 0;
  std::vector<Pair> tab_;
  std::vector<char> cbuf_;
  uint8_t carry_[3] = {0, 0, 0};
  size_t carry_n_ = 0;
};

// ---------------------------------------------------------------------------
// Streaming decoder. Each rule is an independent policy switch:
//   require_padding      - '=' padding must be present (canonical length)
//   reject_trailing_bits - unused low bits of the last character must be zero
//   reject_whitespace    - any whitespace byte is an error
//   ignore_garbage       - bytes outside the alphabet are skipped (and counted).
//                          Characters of the *other* alphabet ('-' '_' vs '+' '/')
//                          are never skipped: that is almost surely a mix-up.
// ---------------------------------------------------------------------------
struct DecodeOptions {
  bool url = false;
  bool require_padding = false;
  bool reject_trailing_bits = false;
  bool reject_whitespace = false;
  bool ignore_garbage = false;
};

class Decoder {
 public:
  explicit Decoder(const DecodeOptions& o) : opt_(o) {
    std::memset(T_, kBad, sizeof(T_));
    const char* a = o.url ? kAlphaUrl : kAlphaStd;
    const char* other = o.url ? kAlphaStd : kAlphaUrl;
    T_[uint8_t(other[62])] = kWrongAlpha;
    T_[uint8_t(other[63])] = kWrongAlpha;
    for (int i = 0; i < 64; ++i) T_[uint8_t(a[i])] = uint8_t(i);
    for (char c : {' ', '\t', '\n', '\v', '\f', '\r'}) T_[uint8_t(c)] = kWs;
    T_[uint8_t('=')] = kPad;
  }

  bool feed(const uint8_t* p, size_t n, Output& out) {
    if (n > SIZE_MAX / 2) return fail("input chunk too large", total_);
    size_t need = n / 4 * 3 + 16;
    if (obuf_.size() < need) obuf_.resize(need);
    uint8_t* o = obuf_.data();
    const uint8_t* start = p;
    const uint8_t* end = p + n;
    const uint64_t base = total_;

    while (p < end) {
      // Fast path: four valid alphabet characters on a quartet boundary.
      if (q_ == 0 && !done_ && end - p >= 4) {
        uint32_t a = T_[p[0]], b = T_[p[1]], c = T_[p[2]], d = T_[p[3]];
        if (((a | b | c | d) & 0xC0) == 0) {
          uint32_t v = (a << 18) | (b << 12) | (c << 6) | d;
          o[0] = uint8_t(v >> 16);
          o[1] = uint8_t(v >> 8);
          o[2] = uint8_t(v);
          o += 3;
          p += 4;
          continue;
        }
      }
      const uint8_t* cp = p++;
      const uint64_t at = base + uint64_t(cp - start);  // exact byte offset of *cp
      const uint8_t t = T_[*cp];

      if (t == kWs) {
        if (opt_.reject_whitespace) return fail("whitespace not allowed", at);
        continue;
      }
      if (t == kBad) {
        if (opt_.ignore_garbage) { ++skipped_; continue; }
        return fail("invalid character", at);
      }
      if (t == kWrongAlpha) {
        return fail(opt_.url ? "character from the standard alphabet (+ or /); omit --url"
                             : "character from the URL-safe alphabet (- or _); use --url",
                    at);
      }
      if (done_) return fail("data after end of padding", at);

      if (t == kPad) {
        if (q_ < 2) return fail("unexpected padding", at);
        if (q_ == 2 && pad_ == 0) { pad_ = 1; continue; }
        if (!finalize(o)) return false;
      } else {
        if (pad_) return fail("invalid padding", at);
        acc_ = (acc_ << 6) | t;
        last_data_off_ = at;
        if (++q_ == 4) {
          o[0] = uint8_t(acc_ >> 16);
          o[1] = uint8_t(acc_ >> 8);
          o[2] = uint8_t(acc_);
          o += 3;
          q_ = 0;
          acc_ = 0;
        }
      }
    }
    total_ += n;
    return out.write(obuf_.data(), size_t(o - obuf_.data()));
  }

  bool finish(Output& out) {
    if (q_ == 0 && pad_ == 0) return true;
    if (q_ == 1) return fail("truncated input", total_);
    if (pad_ == 1) return fail("incomplete padding", total_);
    if (opt_.require_padding) return fail("missing padding", total_);
    uint8_t tmp[4];
    uint8_t* o = tmp;
    if (!finalize(o)) return false;
    return out.write(tmp, size_t(o - tmp));
  }

  const std::string& error() const { return err_; }
  uint64_t error_offset() const { return err_off_; }
  uint64_t skipped() const { return skipped_; }

 private:
  static constexpr uint8_t kWs = 0x40, kBad = 0x80, kPad = 0x81, kWrongAlpha = 0x82;

  bool finalize(uint8_t*& o) {
    if (q_ == 2) {
      if (opt_.reject_trailing_bits && (acc_ & 0xF)) return fail("non-zero trailing bits", last_data_off_);
      *o++ = uint8_t(acc_ >> 4);
    } else {  // q_ == 3
      if (opt_.reject_trailing_bits && (acc_ & 0x3)) return fail("non-zero trailing bits", last_data_off_);
      *o++ = uint8_t(acc_ >> 10);
      *o++ = uint8_t(acc_ >> 2);
    }
    q_ = 0;
    pad_ = 0;
    acc_ = 0;
    done_ = true;
    return true;
  }

  bool fail(const char* msg, uint64_t off) {
    err_ = msg;
    err_off_ = off;
    return false;
  }

  DecodeOptions opt_;
  uint8_t T_[256];
  uint32_t acc_ = 0;
  int q_ = 0, pad_ = 0;
  bool done_ = false;
  uint64_t total_ = 0, skipped_ = 0, last_data_off_ = 0;
  std::vector<uint8_t> obuf_;
  std::string err_;
  uint64_t err_off_ = 0;
};

// ---------------------------------------------------------------------------
// Test helpers (self-test, fuzzer, benchmark)
// ---------------------------------------------------------------------------
uint64_t g_rng = 88172645463325252ull;
uint64_t rnd() {
  g_rng ^= g_rng << 13;
  g_rng ^= g_rng >> 7;
  g_rng ^= g_rng << 17;
  return g_rng;
}

std::string enc_str(const std::string& in, bool url, bool pad, size_t wrap, bool chop) {
  std::string res;
  Output out(&res);
  Encoder e(url, pad, wrap);
  size_t i = 0;
  while (i < in.size()) {
    size_t n = chop ? 1 + rnd() % 7 : in.size();
    n = std::min(n, in.size() - i);
    e.feed(reinterpret_cast<const uint8_t*>(in.data()) + i, n, out);
    i += n;
  }
  e.finish(out);
  return res;
}

struct DecResult {
  bool ok = false;
  std::string out, err;
  uint64_t off = 0, skipped = 0;
};

// chop: 0 = one block, 1 = random small blocks, 2 = one byte at a time
DecResult dec_run(const std::string& in, const DecodeOptions& o, int chop) {
  DecResult r;
  Output out(&r.out);
  Decoder d(o);
  r.ok = true;
  size_t i = 0;
  while (i < in.size()) {
    size_t n = chop == 0 ? in.size() : chop == 1 ? 1 + rnd() % 9 : 1;
    n = std::min(n, in.size() - i);
    if (!d.feed(reinterpret_cast<const uint8_t*>(in.data()) + i, n, out)) { r.ok = false; break; }
    i += n;
  }
  if (r.ok && !d.finish(out)) r.ok = false;
  if (!r.ok) { r.err = d.error(); r.off = d.error_offset(); }
  r.skipped = d.skipped();
  return r;
}

// Decoder invariants that must hold for ANY input:
//  1. the result does not depend on how the input is split into blocks
//  2. whatever strict mode accepts is exactly the canonical encoding
bool consistent(const std::string& in, const DecodeOptions& o, std::string& why) {
  DecResult a = dec_run(in, o, 0), b = dec_run(in, o, 1), c = dec_run(in, o, 2);
  auto same = [](const DecResult& x, const DecResult& y) {
    if (x.ok != y.ok) return false;
    if (x.ok) return x.out == y.out && x.skipped == y.skipped;
    return x.err == y.err && x.off == y.off;
  };
  if (!same(a, b) || !same(a, c)) { why = "result depends on block boundaries"; return false; }
  if (!a.ok && (a.err.empty() || a.off > in.size())) { why = "bad error report"; return false; }
  if (a.ok && o.require_padding && o.reject_trailing_bits && !o.ignore_garbage) {
    std::string stripped;
    for (char ch : in) if (!is_ws(uint8_t(ch))) stripped += ch;
    if (enc_str(a.out, o.url, true, 0, false) != stripped) {
      why = "strict mode accepted a non-canonical encoding";
      return false;
    }
  }
  return true;
}

std::string gen_input() {
  static const char kJunk[] = "ABCxyz019+/-_= \n\r\t!#\xff";
  auto bytes = [](size_t n) {
    std::string s(n, '\0');
    for (auto& c : s) c = char(rnd() & 0xFF);
    return s;
  };
  switch (rnd() % 5) {
    case 0: return bytes(rnd() % 200);
    case 1: {
      std::string s;
      size_t n = rnd() % 64;
      for (size_t i = 0; i < n; ++i) s += kJunk[rnd() % (sizeof(kJunk) - 1)];
      return s;
    }
    default: {
      std::string s = enc_str(bytes(rnd() % 100), rnd() & 1, rnd() & 1,
                              (rnd() & 1) ? 0 : 1 + rnd() % 20, false);
      if (rnd() % 5 == 0) return s;
      int muts = 1 + int(rnd() % 3);
      for (int m = 0; m < muts && !s.empty(); ++m) {
        size_t pos = rnd() % s.size();
        switch (rnd() % 4) {
          case 0: s[pos] = (rnd() & 1) ? kAlphaUrl[rnd() % 64] : (rnd() & 1) ? kAlphaStd[rnd() % 64] : char(rnd() & 0xFF); break;
          case 1: s.insert(s.begin() + long(pos), kJunk[rnd() % (sizeof(kJunk) - 1)]); break;
          case 2: s.erase(pos, 1); break;
          default: s.insert(s.begin() + long(pos), s[pos]); break;
        }
      }
      return s;
    }
  }
}

DecodeOptions random_options() {
  DecodeOptions o;
  o.url = rnd() & 1;
  o.require_padding = rnd() & 1;
  o.reject_trailing_bits = rnd() & 1;
  o.reject_whitespace = (rnd() % 4) == 0;
  o.ignore_garbage = (rnd() % 4) == 0;
  return o;
}

int fuzz(uint64_t iters, uint64_t seed) {
  g_rng = seed ? seed : 0x9E3779B97F4A7C15ull;
  const uint64_t start_seed = g_rng;
  for (uint64_t i = 0; i < iters; ++i) {
    std::string in = gen_input();
    DecodeOptions o = random_options();
    std::string why;
    if (!consistent(in, o, why)) {
      std::fprintf(stderr, "FUZZ FAILURE (seed %llu, iteration %llu): %s\n  input (hex):",
                   (unsigned long long)start_seed, (unsigned long long)i, why.c_str());
      for (char c : in) std::fprintf(stderr, " %02x", (unsigned)(uint8_t)c);
      std::fprintf(stderr, "\n  options: url=%d pad=%d bits=%d nows=%d ign=%d\n", o.url,
                   o.require_padding, o.reject_trailing_bits, o.reject_whitespace,
                   o.ignore_garbage);
      return 1;
    }
  }
  std::printf("fuzz: %llu iterations, 0 failures (seed %llu)\n", (unsigned long long)iters,
              (unsigned long long)start_seed);
  return 0;
}

int selftest() {
  int failures = 0, checks = 0;
  auto check = [&](bool ok, const char* what) {
    ++checks;
    if (!ok) { ++failures; std::fprintf(stderr, "FAIL: %s\n", what); }
  };
  auto D = [](bool url = false, bool strict = false, bool ign = false, bool nows = false) {
    DecodeOptions o;
    o.url = url;
    o.require_padding = o.reject_trailing_bits = strict;
    o.ignore_garbage = ign;
    o.reject_whitespace = nows;
    return o;
  };
  // Runs all three chunkings; true only if all agree with `expect_ok`.
  auto dec = [&](const std::string& in, const DecodeOptions& o, std::string& out, DecResult* first = nullptr) {
    DecResult a = dec_run(in, o, 0), b = dec_run(in, o, 1), c = dec_run(in, o, 2);
    bool agree = a.ok == b.ok && a.ok == c.ok && (!a.ok || (a.out == b.out && a.out == c.out)) &&
                 (a.ok || (a.off == b.off && a.off == c.off && a.err == b.err && a.err == c.err));
    check(agree, "result differs between chunkings");
    out = a.out;
    if (first) *first = a;
    return a.ok;
  };
  std::string r;
  DecResult fr;

  // RFC 4648 section 10 vectors
  const char* vec[][2] = {{"", ""},         {"f", "Zg=="},        {"fo", "Zm8="},
                          {"foo", "Zm9v"},  {"foob", "Zm9vYg=="}, {"fooba", "Zm9vYmE="},
                          {"foobar", "Zm9vYmFy"}};
  for (auto& v : vec) {
    check(enc_str(v[0], false, true, 0, false) == v[1], "rfc encode");
    check(enc_str(v[0], false, true, 0, true) == v[1], "rfc encode chunked");
    check(dec(v[1], D(false, true), r) && r == v[0], "rfc decode strict");
  }
  check(enc_str("f", false, false, 0, false) == "Zg", "no padding 1");
  check(enc_str("fo", false, false, 0, false) == "Zm8", "no padding 2");
  check(dec("Zg", D(), r) && r == "f", "decode unpadded");
  check(!dec("Zg", D(false, true), r), "strict requires padding");

  const std::string bin("\xfb\xff", 2);
  check(enc_str(bin, false, true, 0, false) == "+/8=", "std alphabet");
  check(enc_str(bin, true, true, 0, false) == "-_8=", "url alphabet");
  check(dec("-_8=", D(true), r) && r == bin, "url decode");
  check(!dec("-_8=", D(false), r), "std rejects url chars");
  check(!dec("+/8=", D(true), r), "url rejects std chars");

  // Malformed padding must always fail, however the input is chunked
  const char* bad_pad[] = {"=", "==", "Z=", "Z==", "Zg=", "Zg=Z", "Zm9v=", "Zm9v==", "Zg===",
                           "Zm8==", "Zg==Zg==", "Zg==A", "Zm8=A", "Zg=x", "====", "Zm9v====",
                           "Z", "ZZZZZ", "Zm=v"};
  for (const char* s : bad_pad) {
    check(!dec(s, D(), r), s);
    check(!dec(s, D(false, true), r), s);
  }

  // Exact error offsets (identical for every chunking)
  auto offset_is = [&](const std::string& in, const DecodeOptions& o, uint64_t off, const char* what) {
    dec(in, o, r, &fr);
    check(!fr.ok && fr.off == off, what);
  };
  offset_is("Zm9v!", D(), 4, "offset: invalid char");
  offset_is("Zm9vYmFy\n!", D(), 9, "offset after newline");
  offset_is("Zg=x", D(), 3, "offset: invalid padding");
  offset_is("Zm9v=", D(), 4, "offset: unexpected padding");
  offset_is("Zm8==", D(), 4, "offset: data after padding");
  offset_is("Zh==", D(false, true), 1, "offset: trailing bits");
  offset_is("Zm9v\nZh==", D(false, true), 6, "offset: trailing bits late");
  offset_is(std::string(5000, 'A') + "#", D(), 5000, "offset: long input");
  offset_is("-_8=", D(false), 0, "offset: wrong alphabet");

  // Whitespace policy is independent of padding / trailing-bit policy
  check(dec("Zm9v\nYmFy\r\n", D(false, true), r) && r == "foobar", "strict still allows whitespace");
  offset_is("Zm9v\nYmFy", D(false, true, false, true), 4, "no-whitespace rejects newline");
  check(dec("Zg", D(false, false, false, true), r) && r == "f", "no-whitespace allows missing padding");
  check(!dec("Zg", D(false, true), r), "strict (no ws rule) rejects missing padding");
  check(dec("Zh==", D(), r) && r == "f", "lenient accepts trailing bits");
  check(dec("Zg= =", D(), r) && r == "f", "whitespace inside padding is skipped");
  check(!dec("Zg= =", D(false, false, false, true), r), "...unless whitespace is rejected");
  check(dec("Zg==\n", D(), r) && r == "f", "trailing newline");

  // --ignore-garbage
  check(dec("Zm9v!", D(false, false, true), r, &fr) && r == "foo" && fr.skipped == 1, "ignore garbage");
  check(!dec("-_8=", D(false, false, true), r), "ignore never skips other-alphabet chars (std)");
  check(!dec("+/8=", D(true, false, true), r), "ignore never skips other-alphabet chars (url)");

  // Random round trips with random chunking, wrapping and alphabets
  for (int it = 0; it < 400; ++it) {
    size_t len = rnd() % 2500;
    std::string in(len, '\0');
    for (auto& c : in) c = char(rnd() & 0xFF);
    bool url = rnd() & 1, pad = rnd() & 1;
    size_t wrap = (rnd() & 1) ? 0 : 1 + rnd() % 100;
    std::string e = enc_str(in, url, pad, wrap, rnd() & 1);
    check(dec(e, D(url), r) && r == in, "random round trip");
    if (pad) check(dec(e, D(url, true), r) && r == in, "random round trip strict");
  }

  std::string why;
  check(consistent("", DecodeOptions(), why), "empty input consistent");
  std::printf("self-test: %d checks, %d failed\n", checks, failures);
  return failures ? 1 : 0;
}

int bench(size_t mib) {
  if (mib == 0 || mib > 4096) {
    std::fprintf(stderr, "b64: bench size must be 1..4096 MiB\n");
    return 2;
  }
  g_rng = 0x1234567890ABCDEFull;
  const size_t n = mib << 20;
  std::vector<uint8_t> data(n);
  for (size_t i = 0; i < n; i += 8) {
    uint64_t r = rnd();
    std::memcpy(&data[i], &r, std::min<size_t>(8, n - i));
  }
  std::string enc;
  {
    Output o(&enc);
    Encoder e(false, true, 0);
    e.feed(data.data(), data.size(), o);
    e.finish(o);
  }
  using clock = std::chrono::steady_clock;
  auto best = [](auto&& fn) {
    double b = 1e30;
    for (int r = 0; r < 3; ++r) {
      auto t0 = clock::now();
      fn();
      b = std::min(b, std::chrono::duration<double>(clock::now() - t0).count());
    }
    return b;
  };
  double te = best([&] {
    Output o;
    Encoder e(false, true, 0);
    for (size_t i = 0; i < n; i += kIoBuf) e.feed(data.data() + i, std::min(kIoBuf, n - i), o);
    e.finish(o);
  });
  double td = best([&] {
    Output o;
    Decoder d{DecodeOptions()};
    for (size_t i = 0; i < enc.size(); i += kIoBuf)
      d.feed(reinterpret_cast<const uint8_t*>(enc.data()) + i, std::min(kIoBuf, enc.size() - i), o);
    d.finish(o);
  });
  std::printf("benchmark (%zu MiB, in-memory, best of 3, no disk I/O)\n", mib);
  std::printf("  encode: %8.0f MB/s (raw input)\n", double(n) / te / 1e6);
  std::printf("  decode: %8.0f MB/s (Base64 input)\n", double(enc.size()) / td / 1e6);
#ifndef _WIN32
  struct rusage ru;
  if (getrusage(RUSAGE_SELF, &ru) == 0) {
#ifdef __APPLE__
    double kb = double(ru.ru_maxrss) / 1024.0;
#else
    double kb = double(ru.ru_maxrss);
#endif
    std::printf("  peak RSS of this benchmark process: %.0f MB (includes its own test buffers;\n"
                "  streaming memory of the real CLI is measured by test.sh)\n", kb / 1024.0);
  }
#endif
  return 0;
}

// ---------------------------------------------------------------------------
// File helpers: identity check, temp file + atomic replace
// ---------------------------------------------------------------------------
struct FileId {
  bool ok = false;
  uint64_t a = 0, b = 0;
  bool same_as(const FileId& o) const { return ok && o.ok && a == o.a && b == o.b; }
};

FileId file_id(FILE* f) {
  FileId id;
#ifdef _WIN32
  HANDLE h = reinterpret_cast<HANDLE>(_get_osfhandle(_fileno(f)));
  BY_HANDLE_FILE_INFORMATION i;
  if (h != INVALID_HANDLE_VALUE && GetFileInformationByHandle(h, &i)) {
    id.ok = true;
    id.a = i.dwVolumeSerialNumber;
    id.b = (uint64_t(i.nFileIndexHigh) << 32) | i.nFileIndexLow;
  }
#else
  struct stat st;
  if (fstat(fileno(f), &st) == 0) {
    id.ok = true;
    id.a = uint64_t(st.st_dev);
    id.b = uint64_t(st.st_ino);
  }
#endif
  return id;
}

struct PathInfo {
  bool exists = false, regular = false;
  FileId id;
  unsigned mode = 0;
};

PathInfo stat_path(const char* p) {
  PathInfo r;
#ifdef _WIN32
  struct _stat st;
  if (_stat(p, &st) != 0) return r;
  r.exists = true;
  r.regular = (st.st_mode & _S_IFMT) == _S_IFREG;
  r.mode = unsigned(st.st_mode);
  if (FILE* f = std::fopen(p, "rb")) {
    r.id = file_id(f);
    std::fclose(f);
  }
#else
  struct stat st;
  if (stat(p, &st) != 0) return r;
  r.exists = true;
  r.regular = S_ISREG(st.st_mode);
  r.mode = unsigned(st.st_mode & 07777);
  r.id.ok = true;
  r.id.a = uint64_t(st.st_dev);
  r.id.b = uint64_t(st.st_ino);
#endif
  return r;
}

char g_tmp_path[4096];  // temp file to delete if we are interrupted

extern "C" void on_signal(int sig) {
  if (g_tmp_path[0]) std::remove(g_tmp_path);
  std::signal(sig, SIG_DFL);
  std::raise(sig);
}

std::string make_temp_path(const std::string& dest) {
  uint64_t r = uint64_t(std::chrono::steady_clock::now().time_since_epoch().count());
  r = r * 6364136223846793005ull + 1442695040888963407ull;
#ifdef _WIN32
  unsigned long pid = (unsigned long)_getpid();
#else
  unsigned long pid = (unsigned long)getpid();
#endif
  char suffix[80];
  std::snprintf(suffix, sizeof suffix, ".b64tmp.%lu.%016llx", pid, (unsigned long long)r);
  return dest + suffix;
}

bool sync_file(FILE* f) {
  if (std::fflush(f) != 0) return false;
#ifdef _WIN32
  return _commit(_fileno(f)) == 0;
#else
  if (fsync(fileno(f)) != 0 && errno != EINVAL && errno != ENOTSUP) return false;
  return true;
#endif
}

bool replace_file(const std::string& tmp, const std::string& dst) {
#ifdef _WIN32
  return MoveFileExA(tmp.c_str(), dst.c_str(), MOVEFILE_REPLACE_EXISTING | MOVEFILE_WRITE_THROUGH) != 0;
#else
  return std::rename(tmp.c_str(), dst.c_str()) == 0;
#endif
}

// ---------------------------------------------------------------------------
// CLI
// ---------------------------------------------------------------------------
struct Options {
  bool have_mode = false, decode = false, url = false, pad = true;
  bool strict = false, no_ws = false, ignore = false;
  size_t wrap = 0;
  const char* in = nullptr;
  const char* outp = nullptr;
  const char* text = nullptr;
};

void usage(FILE* f) {
  std::fputs(
      "b64 - fast streaming Base64 encoder/decoder (RFC 4648)\n\n"
      "Usage:\n"
      "  b64 encode [options] [FILE|-]\n"
      "  b64 decode [options] [FILE|-]\n\n"
      "Common options:\n"
      "  -u, --url            URL-safe alphabet (- and _ instead of + and /)\n"
      "  -t, --text STRING    use STRING as input instead of a file/stdin\n"
      "  -o, --output FILE    write to FILE (atomically) instead of stdout\n"
      "  --                   end of options (lets a file be named 'encode', '-x', ...)\n"
      "Encode options:\n"
      "  -n, --no-pad         do not emit '=' padding\n"
      "  -w, --wrap N         wrap lines at N columns (0 = off, max 1073741824)\n"
      "Decode options:\n"
      "  -s, --strict         require padding and zero trailing bits (canonical form)\n"
      "      --no-whitespace  reject whitespace (independent of --strict)\n"
      "  -i, --ignore-garbage skip bytes outside the alphabet (warns; not with --strict)\n"
      "Other:\n"
      "      --selftest       run built-in tests\n"
      "      --fuzz N         fuzz the decoder N iterations (with optional --seed S)\n"
      "      --bench [MiB]    in-memory speed benchmark (default 128 MiB)\n"
      "  -V, --version        print version\n"
      "  -h, --help           show this help\n\n"
      "The output file is only replaced after the whole run succeeded, and the input\n"
      "file can never be used as the output.\n"
      "Exit codes: 0 ok, 1 invalid data, 2 usage error, 3 I/O error\n",
      f);
}

[[noreturn]] void die(const std::string& msg) {
  std::fprintf(stderr, "b64: %s (try --help)\n", msg.c_str());
  std::exit(2);
}

int run(const Options& o) {
  const bool use_stdin = !o.text && (!o.in || std::strcmp(o.in, "-") == 0);
  FILE* in = stdin;
  bool own_in = false;
  if (!o.text && !use_stdin) {
    in = std::fopen(o.in, "rb");
    if (!in) {
      std::fprintf(stderr, "b64: cannot open '%s' for reading: %s\n", o.in, std::strerror(errno));
      return 3;
    }
    own_in = true;
  }
#ifdef _WIN32
  _setmode(_fileno(stdin), _O_BINARY);
  _setmode(_fileno(stdout), _O_BINARY);
#endif
  auto bail = [&](int code) {
    if (own_in) std::fclose(in);
    return code;
  };

  const bool to_stdout = !o.outp || std::strcmp(o.outp, "-") == 0;
  FILE* outf = stdout;
  bool atomic = false;
  std::string tmp_path;
  PathInfo dest;
  if (!to_stdout) {
    dest = stat_path(o.outp);
    if (!o.text && dest.exists && dest.regular && file_id(in).same_as(dest.id)) {
      std::fprintf(stderr, "b64: refusing to write: input and output are the same file ('%s')\n", o.outp);
      return bail(2);
    }
    if (!dest.exists || dest.regular) {
      tmp_path = make_temp_path(o.outp);
      if (tmp_path.size() >= sizeof g_tmp_path) {
        std::fputs("b64: output path too long\n", stderr);
        return bail(3);
      }
#ifdef _WIN32
      outf = std::fopen(tmp_path.c_str(), "wb");
#else
      outf = std::fopen(tmp_path.c_str(), "wbx");  // 'x': never reuse an existing file
#endif
      if (!outf) {
        std::fprintf(stderr, "b64: cannot create temporary file next to '%s': %s\n", o.outp,
                     std::strerror(errno));
        return bail(3);
      }
      atomic = true;
      std::strcpy(g_tmp_path, tmp_path.c_str());
      std::signal(SIGINT, on_signal);
      std::signal(SIGTERM, on_signal);
#ifdef SIGHUP
      std::signal(SIGHUP, on_signal);
#endif
    } else {  // device, FIFO, ...: write straight through
      outf = std::fopen(o.outp, "wb");
      if (!outf) {
        std::fprintf(stderr, "b64: cannot open '%s' for writing: %s\n", o.outp, std::strerror(errno));
        return bail(3);
      }
    }
  }

  Output out(outf);
  Encoder enc(o.url, o.pad, o.wrap);
  DecodeOptions dopt;
  dopt.url = o.url;
  dopt.require_padding = dopt.reject_trailing_bits = o.strict;
  dopt.reject_whitespace = o.no_ws;
  dopt.ignore_garbage = o.ignore;
  Decoder dec(dopt);
  int rc = 0;
  bool read_err = false;

  auto process = [&](const uint8_t* p, size_t n) {
    return o.decode ? dec.feed(p, n, out) : enc.feed(p, n, out);
  };

  bool ok = true;
  if (o.text) {
    const uint8_t* p = reinterpret_cast<const uint8_t*>(o.text);
    size_t left = std::strlen(o.text);
    while (ok && left) {
      size_t n = std::min(left, kIoBuf);
      ok = process(p, n);
      p += n;
      left -= n;
    }
  } else {
    std::vector<uint8_t> buf(kIoBuf);
    for (;;) {
      size_t n = std::fread(buf.data(), 1, buf.size(), in);
      if (n && !(ok = process(buf.data(), n))) break;
      if (n < buf.size()) {
        if (std::ferror(in)) { read_err = true; ok = false; }
        break;
      }
    }
  }
  if (ok) ok = o.decode ? dec.finish(out) : enc.finish(out);

  const bool flushed = out.flush();
  if (!ok) {
    if (read_err) {
      std::fputs("b64: read error\n", stderr);
      rc = 3;
    } else if (o.decode && !dec.error().empty()) {
      std::fprintf(stderr, "b64: invalid input: %s (at byte %llu)\n", dec.error().c_str(),
                   (unsigned long long)dec.error_offset());
      rc = 1;
    } else {
      std::fprintf(stderr, "b64: write error: %s\n", std::strerror(errno));
      rc = 3;
    }
  } else if (!flushed) {
    std::fprintf(stderr, "b64: write error: %s\n", std::strerror(errno));
    rc = 3;
  }
  if (own_in && std::fclose(in) != 0 && rc == 0) {
    std::fputs("b64: read error on close\n", stderr);
    rc = 3;
  }
  own_in = false;

  if (atomic) {
    if (rc == 0 && !sync_file(outf)) {
      std::fprintf(stderr, "b64: cannot sync output: %s\n", std::strerror(errno));
      rc = 3;
    }
#ifndef _WIN32
    if (rc == 0 && dest.exists) (void)fchmod(fileno(outf), mode_t(dest.mode));  // keep permissions
#endif
    if (std::fclose(outf) != 0 && rc == 0) {
      std::fprintf(stderr, "b64: write error on close: %s\n", std::strerror(errno));
      rc = 3;
    }
    if (rc == 0 && !replace_file(tmp_path, o.outp)) {
      std::fprintf(stderr, "b64: cannot replace '%s': %s\n", o.outp, std::strerror(errno));
      rc = 3;
    }
    if (rc != 0) std::remove(tmp_path.c_str());  // the old destination stays untouched
    g_tmp_path[0] = '\0';
  } else if (!to_stdout) {
    if (std::fclose(outf) != 0 && rc == 0) {
      std::fprintf(stderr, "b64: write error on close: %s\n", std::strerror(errno));
      rc = 3;
    }
  } else if (rc == 0 && (std::ferror(stdout) || std::fclose(stdout) != 0)) {
    std::fprintf(stderr, "b64: write error: %s\n", std::strerror(errno));
    rc = 3;
  }

  if (rc == 0 && o.decode && dec.skipped())
    std::fprintf(stderr, "b64: warning: ignored %llu byte(s) outside the Base64 alphabet\n",
                 (unsigned long long)dec.skipped());
  return rc;
}

bool all_digits(const char* s) {
  if (!*s) return false;
  for (; *s; ++s)
    if (*s < '0' || *s > '9') return false;
  return true;
}

unsigned long long parse_uint(const char* what, const char* v, unsigned long long max) {
  errno = 0;
  char* e = nullptr;
  unsigned long long w = all_digits(v) ? std::strtoull(v, &e, 10) : 0;
  if (!all_digits(v) || *e || errno == ERANGE || w > max)
    die(std::string("invalid value '") + v + "' for " + what);
  return w;
}

}  // namespace

#ifdef B64_LIBFUZZER
extern "C" int LLVMFuzzerTestOneInput(const uint8_t* data, size_t size) {
  if (size == 0) return 0;
  DecodeOptions o;
  o.url = data[0] & 1;
  o.require_padding = data[0] & 2;
  o.reject_trailing_bits = data[0] & 4;
  o.reject_whitespace = data[0] & 8;
  o.ignore_garbage = data[0] & 16;
  std::string in(reinterpret_cast<const char*>(data) + 1, size - 1), why;
  if (!consistent(in, o, why)) {
    std::fprintf(stderr, "invariant violated: %s\n", why.c_str());
    std::abort();
  }
  return 0;
}
#else
int main(int argc, char** argv) {
  Options o;
  bool opts_done = false, seen_wrap = false, seen_out = false, seen_text = false;
  const char* enc_only = nullptr;  // first encode-only option seen
  const char* dec_only = nullptr;  // first decode-only option seen
  uint64_t fuzz_n = 0, seed = 0;
  bool do_bench = false;
  size_t bench_mib = 128;

  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    auto need = [&](const char* name) -> const char* {
      if (i + 1 >= argc) die(std::string("option ") + name + " needs an argument");
      return argv[++i];
    };
    auto set_mode = [&](bool decode) {
      if (o.have_mode) die("mode given more than once (use only one of encode/decode)");
      o.have_mode = true;
      o.decode = decode;
    };
    if (!opts_done && a == "--") {
      opts_done = true;
    } else if (!opts_done && a.size() > 1 && a[0] == '-') {
      if (a == "-h" || a == "--help") {
        usage(stdout);
        return 0;
      } else if (a == "-V" || a == "--version") {
        std::printf("b64 %s\n", kVersion);
        return 0;
      } else if (a == "--selftest") {
        return selftest();
      } else if (a == "--fuzz") {
        fuzz_n = parse_uint("--fuzz", need("--fuzz"), 1ull << 40);
      } else if (a == "--seed") {
        seed = parse_uint("--seed", need("--seed"), UINT64_MAX);
      } else if (a == "--bench") {
        do_bench = true;
        if (i + 1 < argc && all_digits(argv[i + 1])) bench_mib = size_t(parse_uint("--bench", argv[++i], 4096));
      } else if (a == "-e") {
        set_mode(false);
      } else if (a == "-d") {
        set_mode(true);
      } else if (a == "-u" || a == "--url") {
        o.url = true;
      } else if (a == "-n" || a == "--no-pad") {
        o.pad = false;
        if (!enc_only) enc_only = "--no-pad";
      } else if (a == "-w" || a == "--wrap") {
        if (seen_wrap) die("--wrap given more than once");
        seen_wrap = true;
        o.wrap = size_t(parse_uint("--wrap", need("--wrap"), kMaxWrap));
        if (!enc_only) enc_only = "--wrap";
      } else if (a == "-s" || a == "--strict") {
        o.strict = true;
        if (!dec_only) dec_only = "--strict";
      } else if (a == "--no-whitespace") {
        o.no_ws = true;
        if (!dec_only) dec_only = "--no-whitespace";
      } else if (a == "-i" || a == "--ignore-garbage") {
        o.ignore = true;
        if (!dec_only) dec_only = "--ignore-garbage";
      } else if (a == "-o" || a == "--output") {
        if (seen_out) die("--output given more than once");
        seen_out = true;
        o.outp = need("--output");
      } else if (a == "-t" || a == "--text") {
        if (seen_text) die("--text given more than once");
        seen_text = true;
        o.text = need("--text");
      } else {
        die("unknown option '" + a + "'");
      }
    } else if (!opts_done && (a == "encode" || a == "enc")) {
      set_mode(false);
    } else if (!opts_done && (a == "decode" || a == "dec")) {
      set_mode(true);
    } else {  // input file
      if (o.in) die("more than one input file given ('" + std::string(o.in) + "' and '" + a + "')");
      o.in = argv[i];
    }
  }

  if (fuzz_n) return fuzz(fuzz_n, seed);
  if (do_bench) return bench(bench_mib);
  if (!o.have_mode) {
    usage(stderr);
    return 2;
  }
  if (o.text && o.in) die("--text cannot be combined with an input file");
  if (o.decode && enc_only) die(std::string(enc_only) + " only applies when encoding");
  if (!o.decode && dec_only) die(std::string(dec_only) + " only applies when decoding");
  if (o.strict && o.ignore) die("--strict and --ignore-garbage cannot be combined");
  return run(o);
}
#endif
