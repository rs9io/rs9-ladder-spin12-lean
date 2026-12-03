// Exact __int128 host-CPU reference, preflight, and production (n <= 8) Chebyshev trace
// & insertion enclosure engine for the 2-leg spin-1/2 Heisenberg ladder (4 states/rung:
// 0=|s>, 1=|t+>, 2=|t0>, 3=|t->) covering ALL 4 S^z-conserving Octahedral (O-group) seams:
//   seam=0: I    (theta = 0,      real Z)
//   seam=1: Rz   (theta = pi,     real Z)
//   seam=2: R4   (theta = pi/2,   Gaussian integers Z[i], i^2 = -1)
//   seam=3: R3   (theta = 2*pi/3, Eisenstein integers Z[omega], omega = e^{2*pi*i/3})
//
// Unified integer Hamiltonian (exact for S_H in {32, 40, 80} or any even S_H):
//   H_int = S_leg * (2 * H_leg(n, g)) + c_v * V_trip
//   H_neg = c_int * I - H_int,   X = H_neg / (2 * r_half)  with |spec(X)| <= 1.
// Computes simultaneously at two temperatures (b1, b2) in ONE Chebyshev pass:
//   - W1,  W2  = sum mult * ||y||^2             (exact U256; halved for Z[omega] after parity check)
//   - WV1, WV2 = sum mult * ntrip(rep) * ||y||^2 (exact U256; 0% extra matvecs!)
//   - Optional (--compute-wleg): WL1, WL2 = sum mult * Re<y, (2*H_leg) y> (exact signed S256!)
//
// Compile:
//   clang++ -O3 -std=c++20 -Wall -Wextra -Werror -pthread scripts/chebyshev_ladder_cpu.cpp -o scripts/chebyshev_ladder_cpu
//
// Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)

#include <algorithm>
#include <atomic>
#include <cctype>
#include <cerrno>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <thread>
#include <vector>

using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr uint32_t COL_MASK = (1u << 29) - 1u;

static inline i128 floor_div(i128 a, int64_t d) {
    i128 q = a / d;
    i128 r = a % d;
    if (r < 0) --q;
    return q;
}

// Exact floor((c * v) / 2^63) for unsigned uint64_t c and signed i128 v.
static inline i128 mul_shr63(uint64_t c, i128 v) {
    uint64_t v_lo = (uint64_t)v;
    int64_t v_hi = (int64_t)(v >> 64);
    u128 prod_lo = (u128)c * (u128)v_lo;
    u128 hi_lo = prod_lo >> 63;  // full 65-bit carry (never truncated to uint64_t!)
    return (i128)2 * (i128)c * (i128)v_hi + (i128)hi_lo;
}

static inline u128 abs_i128(i128 x) {
    return x < 0 ? (u128)(-(x + 1)) + 1 : (u128)x;
}

struct U256 {
    uint64_t w[4] = {0, 0, 0, 0};

    void add_u128_prod(u128 a, u128 b) {
        if (a == 0 || b == 0) return;
        uint64_t a0 = (uint64_t)a, a1 = (uint64_t)(a >> 64);
        uint64_t b0 = (uint64_t)b, b1 = (uint64_t)(b >> 64);
        u128 p00 = (u128)a0 * b0;
        u128 p01 = (u128)a0 * b1;
        u128 p10 = (u128)a1 * b0;
        u128 p11 = (u128)a1 * b1;

        u128 c = (u128)w[0] + (uint64_t)p00;
        w[0] = (uint64_t)c;
        c = (c >> 64) + w[1] + (p00 >> 64) + (uint64_t)p01 + (uint64_t)p10;
        w[1] = (uint64_t)c;
        c = (c >> 64) + w[2] + (p01 >> 64) + (p10 >> 64) + (uint64_t)p11;
        w[2] = (uint64_t)c;
        c = (c >> 64) + w[3] + (p11 >> 64);
        w[3] = (uint64_t)c;
    }

    void add_i128_sq(i128 x) {
        u128 a = abs_i128(x);
        add_u128_prod(a, a);
    }

    void add_u256(const U256& o) {
        u128 c = 0;
        for (int i = 0; i < 4; ++i) {
            c += (u128)w[i] + o.w[i];
            w[i] = (uint64_t)c;
            c >>= 64;
        }
    }

    void add_scaled_u256(uint64_t mult, const U256& o) {
        if (mult == 0) return;
        u128 c = 0;
        for (int i = 0; i < 4; ++i) {
            u128 p = (u128)mult * o.w[i];
            u128 s = (u128)w[i] + (uint64_t)p + (uint64_t)c;
            w[i] = (uint64_t)s;
            c = (p >> 64) + (c >> 64) + (s >> 64);
        }
    }

    void shr1_exact(const char* tag) {
        if ((w[0] & 1ULL) != 0ULL) {
            std::fprintf(stderr, "FATAL: odd doubled Z[omega] %s before >> 1!\n", tag);
            std::exit(2);
        }
        w[0] = (w[0] >> 1) | (w[1] << 63);
        w[1] = (w[1] >> 1) | (w[2] << 63);
        w[2] = (w[2] >> 1) | (w[3] << 63);
        w[3] = (w[3] >> 1);
    }

    static int cmp(const U256& a, const U256& b) {
        for (int i = 3; i >= 0; --i) {
            if (a.w[i] < b.w[i]) return -1;
            if (a.w[i] > b.w[i]) return 1;
        }
        return 0;
    }

    static U256 sub_ge(const U256& a, const U256& b) {
        U256 r;
        u128 borrow = 0;
        for (int i = 0; i < 4; ++i) {
            u128 ai = a.w[i];
            u128 bi = (u128)b.w[i] + borrow;
            if (ai >= bi) {
                r.w[i] = (uint64_t)(ai - bi);
                borrow = 0;
            } else {
                r.w[i] = (uint64_t)((((u128)1) << 64) + ai - bi);
                borrow = 1;
            }
        }
        return r;
    }

    std::string to_dec() const {
        uint64_t tmp[4] = {w[0], w[1], w[2], w[3]};
        std::string out;
        while (tmp[0] || tmp[1] || tmp[2] || tmp[3]) {
            u128 rem = 0;
            for (int i = 3; i >= 0; --i) {
                u128 cur = (rem << 64) | tmp[i];
                tmp[i] = (uint64_t)(cur / 1000000000ULL);
                rem = cur % 1000000000ULL;
            }
            char buf[16];
            if (tmp[0] || tmp[1] || tmp[2] || tmp[3])
                std::snprintf(buf, sizeof(buf), "%09llu", (unsigned long long)rem);
            else
                std::snprintf(buf, sizeof(buf), "%llu", (unsigned long long)rem);
            out = std::string(buf) + out;
        }
        return out.empty() ? "0" : out;
    }
};

// Signed 256-bit accumulator stored as pos - neg (exact, zero overflow on subtraction).
struct S256 {
    U256 pos;
    U256 neg;

    void add_i128_prod(i128 a, i128 b) {
        if (a == 0 || b == 0) return;
        bool is_neg = (a < 0) ^ (b < 0);
        u128 ua = abs_i128(a), ub = abs_i128(b);
        if (is_neg) neg.add_u128_prod(ua, ub);
        else pos.add_u128_prod(ua, ub);
    }

    void add_s256(const S256& o) {
        pos.add_u256(o.pos);
        neg.add_u256(o.neg);
    }

    void add_scaled_s256(uint64_t mult, const S256& o) {
        pos.add_scaled_u256(mult, o.pos);
        neg.add_scaled_u256(mult, o.neg);
    }

    void shr1_exact(const char* tag) {
        // (pos - neg) must be even -> pos.w[0] and neg.w[0] must have same parity!
        if (((pos.w[0] ^ neg.w[0]) & 1ULL) != 0ULL) {
            std::fprintf(stderr, "FATAL: odd doubled Z[omega] signed %s before >> 1!\n", tag);
            std::exit(2);
        }
        int c = U256::cmp(pos, neg);
        if (c >= 0) {
            U256 d = U256::sub_ge(pos, neg);
            d.shr1_exact(tag);
            pos = d;
            neg = U256{};
        } else {
            U256 d = U256::sub_ge(neg, pos);
            d.shr1_exact(tag);
            neg = d;
            pos = U256{};
        }
    }

    std::string to_dec() const {
        int c = U256::cmp(pos, neg);
        if (c == 0) return "0";
        if (c > 0) return U256::sub_ge(pos, neg).to_dec();
        return "-" + U256::sub_ge(neg, pos).to_dec();
    }
};

// Exact 20 off-diagonal transitions of 2 * h_RP in {0:s, 1:t+, 2:t0, 3:t-}!
struct BondTrans {
    uint8_t ra, rb;
    int8_t val;   // +1 or -1 in (2 * h_RP)
    int8_t dmb;   // m(rb) - m(cb) in {-1, 0, +1}
};

static constexpr int8_t SZ_LUT[4] = {0, 1, 0, -1};
static constexpr int8_t TRIP_LUT[4] = {0, 1, 1, 1};
static constexpr uint8_t FLIP_LUT[4] = {0, 3, 2, 1};

struct TransList {
    uint8_t count;
    BondTrans items[3];
};

// Lookup table indexed by (ca * 4 + cb), exact match to scripts/02 & 13!
static constexpr TransList BOND_TRANS[16] = {
    // (0:s, 0:s) -> (1,3,+1,-1), (2,2,-1,0), (3,1,+1,+1)
    {3, {{1, 3,  1, -1}, {2, 2, -1,  0}, {3, 1,  1,  1}}},
    // (0:s, 1:t+) -> (1,0,-1,-1)
    {1, {{1, 0, -1, -1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (0:s, 2:t0) -> (2,0,-1,0)
    {1, {{2, 0, -1,  0}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (0:s, 3:t-) -> (3,0,-1,+1)
    {1, {{3, 0, -1,  1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (1:t+, 0:s) -> (0,1,-1,+1)
    {1, {{0, 1, -1,  1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (1:t+, 1:t+) -> none (diag +1)
    {0, {{0, 0,  0,  0}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (1:t+, 2:t0) -> (2,1,+1,+1)
    {1, {{2, 1,  1,  1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (1:t+, 3:t-) -> (0,0,+1,+1), (2,2,+1,+1) (diag -1)
    {2, {{0, 0,  1,  1}, {2, 2,  1,  1}, {0, 0,  0,  0}}},
    // (2:t0, 0:s) -> (0,2,-1,0)
    {1, {{0, 2, -1,  0}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (2:t0, 1:t+) -> (1,2,+1,-1)
    {1, {{1, 2,  1, -1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (2:t0, 2:t0) -> (0,0,-1,0), (1,3,+1,-1), (3,1,+1,+1)
    {3, {{0, 0, -1,  0}, {1, 3,  1, -1}, {3, 1,  1,  1}}},
    // (2:t0, 3:t-) -> (3,2,+1,+1)
    {1, {{3, 2,  1,  1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (3:t-, 0:s) -> (0,3,-1,-1)
    {1, {{0, 3, -1, -1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (3:t-, 1:t+) -> (0,0,+1,-1), (2,2,+1,-1) (diag -1)
    {2, {{0, 0,  1, -1}, {2, 2,  1, -1}, {0, 0,  0,  0}}},
    // (3:t-, 2:t0) -> (2,3,+1,-1)
    {1, {{2, 3,  1, -1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    // (3:t-, 3:t-) -> none (diag +1)
    {0, {{0, 0,  0,  0}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
};

struct OrbitRep {
    uint32_t local_idx;
    uint32_t mult;
    uint32_t ntrip;
};

struct BlockData {
    int M;
    int par;
    uint32_t dim;
    std::vector<uint32_t> states;
    std::vector<int32_t> diag;      // diagonal of H_neg = c_int - S_leg*zz - c_v*ntrip
    std::vector<int32_t> zz_diag;   // diagonal of (2 * H_leg) for optional W_leg
    std::vector<uint64_t> row_ptr;
    std::vector<uint32_t> col_packed; // col_idx | (ht << 29), storing (-2 * H_leg) hops!
    std::vector<OrbitRep> reps;
};

static inline uint32_t hop_type_for(int8_t val_2hleg, int8_t dmb, bool is_seam, int seam) {
    // Stored CSR holds (-2 * H_leg), so bulk sign is s = -val_2hleg!
    int s = -static_cast<int>(val_2hleg);
    if (!is_seam || seam == 0 || dmb == 0) {
        return (s > 0) ? 0u : 1u;
    }
    if (seam == 1) {
        // Rz: phase (-1)^|dmb| = -1 since |dmb| == 1
        s = -s;
        return (s > 0) ? 0u : 1u;
    }
    if (seam == 2) {
        // R4 (Z[i]): phase i^{dmb} = dmb * i
        return (s * static_cast<int>(dmb) > 0) ? 2u : 3u;
    }
    // seam == 3 (R3, Z[omega]): phase omega^{dmb}
    if (dmb > 0) return (s > 0) ? 2u : 3u;  // +omega, -omega
    return (s > 0) ? 4u : 5u;               // +omega^2, -omega^2
}

static BlockData build_block(int n, int M, int par, int seam,
                             int32_t S_leg, int32_t c_v, int32_t c_int,
                             bool compress, std::vector<int32_t>& g2l) {
    BlockData blk;
    blk.M = M;
    blk.par = par;
    uint32_t total = 1u << (2 * n);
    for (uint32_t code = 0; code < total; ++code) {
        uint32_t x = code;
        int m_sum = 0, ntrip = 0;
        for (int j = 0; j < n; ++j) {
            uint8_t d = x & 3u;
            m_sum += SZ_LUT[d];
            ntrip += TRIP_LUT[d];
            x >>= 2;
        }
        int p_cur = (n - ntrip) & 1;
        if (m_sum == M && p_cur == par) {
            g2l[code] = static_cast<int32_t>(blk.states.size());
            blk.states.push_back(code);
        }
    }
    blk.dim = static_cast<uint32_t>(blk.states.size());
    if (blk.dim == 0) return blk;
    if (blk.dim >= (1u << 29)) {
        std::fprintf(stderr, "FATAL: dim >= 2^29\n");
        std::exit(2);
    }
    blk.diag.resize(blk.dim);
    blk.zz_diag.resize(blk.dim);
    blk.row_ptr.resize((size_t)blk.dim + 1);
    blk.col_packed.reserve((size_t)blk.dim * (size_t)(2 * n + 2));

    uint8_t dig[16];
    for (uint32_t i = 0; i < blk.dim; ++i) {
        uint32_t code = blk.states[i];
        int ntrip = 0;
        for (int j = 0; j < n; ++j) {
            dig[j] = (code >> (2 * j)) & 3u;
            ntrip += TRIP_LUT[dig[j]];
        }
        int zz = 0;
        for (int j = 0; j < n; ++j) {
            int k = (j + 1 == n) ? 0 : (j + 1);
            zz += static_cast<int>(SZ_LUT[dig[j]]) * static_cast<int>(SZ_LUT[dig[k]]);
        }
        blk.zz_diag[i] = zz;
        blk.diag[i] = c_int - S_leg * zz - c_v * ntrip;
        blk.row_ptr[i] = static_cast<uint64_t>(blk.col_packed.size());

        for (int j = 0; j < n; ++j) {
            int k = (j + 1 == n) ? 0 : (j + 1);
            bool is_seam = (j == n - 1);
            uint8_t ca = dig[j], cb = dig[k];
            const TransList& tl = BOND_TRANS[(ca << 2) | cb];
            if (tl.count == 0) continue;
            uint32_t base = code ^ (static_cast<uint32_t>(ca) << (2 * j))
                                 ^ (static_cast<uint32_t>(cb) << (2 * k));
            for (uint8_t t = 0; t < tl.count; ++t) {
                const BondTrans& tr = tl.items[t];
                uint32_t dst_code = base | (static_cast<uint32_t>(tr.ra) << (2 * j))
                                         | (static_cast<uint32_t>(tr.rb) << (2 * k));
                int32_t dst = g2l[dst_code];
                if (dst < 0) {
                    std::fprintf(stderr, "FATAL: hop escaped (M=%d, par=%d) sector!\n", M, par);
                    std::exit(2);
                }
                // CSR row i gathers from column j using H_{i, j} = conj(H_{j, i})!
                // Wait: our transition list gave (ca, cb) -> (ra, rb) with matrix entry <ra, rb | H | ca, cb>!
                // Here `code` is the ROW state (ra, rb) and `dst_code` is the COL state (ca, cb)!
                // Wait: check Hermitian conjugation of dmb!
                // Since 2*h_RP is real symmetric, <code | 2*h_RP | dst_code> = <dst_code | 2*h_RP | code> = val!
                // For the closing seam: <r_a, r_b | (I x U(theta)) h_RP (I x U(theta)^+) | c_a, c_b>
                // = exp(+i theta (m(r_b) - m(c_b))) * val!
                // Since `code` has (ca, cb) = ROW (r_a, r_b) and `dst_code` has (ra, rb) = COL (c_a, c_b):
                // m(r_b) - m(c_b) = m(cb) - m(rb) = -tr.dmb!!
                // CRITICAL SIGN CHECK: pass -tr.dmb so H[row=code, col=dst_code] has exact phase exp(+i theta (m(row_b) - m(col_b)))!
                uint32_t ht = hop_type_for(tr.val, static_cast<int8_t>(-tr.dmb), is_seam, seam);
                blk.col_packed.push_back(static_cast<uint32_t>(dst) | (ht << 29));
            }
        }
    }
    blk.row_ptr[blk.dim] = static_cast<uint64_t>(blk.col_packed.size());

    if (!compress) {
        blk.reps.reserve(blk.dim);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            uint32_t x = blk.states[i];
            uint32_t nt = 0;
            for (int j = 0; j < n; ++j) { nt += TRIP_LUT[x & 3u]; x >>= 2; }
            blk.reps.push_back({i, 1u, nt});
        }
    } else {
        std::vector<uint8_t> vis(blk.dim, 0);
        std::vector<uint32_t> orb;
        orb.reserve(4 * n);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            if (vis[i]) continue;
            uint32_t code = blk.states[i];
            uint32_t nt = 0;
            for (int j = 0; j < n; ++j) {
                dig[j] = (code >> (2 * j)) & 3u;
                nt += TRIP_LUT[dig[j]];
            }
            orb.clear();
            int neg_max = (M == 0) ? 2 : 1;
            for (int neg = 0; neg < neg_max; ++neg) {
                for (int rev = 0; rev < 2; ++rev) {
                    for (int sh = 0; sh < n; ++sh) {
                        uint32_t ncode = 0;
                        for (int j = 0; j < n; ++j) {
                            int idx = rev ? ((n - 1 - j + sh) % n) : ((j + sh) % n);
                            uint8_t d = dig[idx];
                            if (neg) d = FLIP_LUT[d];
                            ncode |= (static_cast<uint32_t>(d) << (2 * j));
                        }
                        int32_t loc = g2l[ncode];
                        if (loc < 0) {
                            std::fprintf(stderr, "FATAL: orbit symmetry escaped sector!\n");
                            std::exit(2);
                        }
                        if (!vis[loc]) {
                            vis[loc] = 1;
                            orb.push_back(static_cast<uint32_t>(loc));
                        }
                    }
                }
            }
            blk.reps.push_back({i, static_cast<uint32_t>(orb.size()) * (M > 0 ? 2u : 1u), nt});
        }
    }
    for (uint32_t code : blk.states) g2l[code] = -1;
    return blk;
}

static bool parse_int_strict(const char* s, const char* name, int& out) {
    if (!s || s[0] == '\0' || std::isspace(static_cast<unsigned char>(s[0]))) {
        std::fprintf(stderr, "FATAL: invalid integer argument %s='%s'\n", name, s ? s : "(null)");
        return false;
    }
    errno = 0;
    char* end = nullptr;
    long long v = std::strtoll(s, &end, 10);
    if (errno == ERANGE || end == s || *end != '\0' || v < INT_MIN || v > INT_MAX) {
        std::fprintf(stderr, "FATAL: invalid/overflowing integer %s='%s'\n", name, s);
        return false;
    }
    out = static_cast<int>(v);
    return true;
}

static bool parse_u64_strict(const std::string& tok, uint64_t& out) {
    if (tok.empty()) return false;
    for (unsigned char ch : tok) if (!std::isdigit(ch)) return false;
    errno = 0;
    char* end = nullptr;
    unsigned long long v = std::strtoull(tok.c_str(), &end, 10);
    if (errno == ERANGE || end != tok.c_str() + tok.size()) return false;
    out = static_cast<uint64_t>(v);
    return true;
}

static bool load_coeffs_strict(const char* coeff_path, int K,
                               std::vector<uint64_t>& c1, std::vector<uint64_t>& c2) {
    std::ifstream ifs(coeff_path);
    if (!ifs.is_open()) { std::perror("fopen"); return false; }
    std::string line;
    for (int k = 0; k <= K; ++k) {
        if (!std::getline(ifs, line)) {
            std::fprintf(stderr, "FATAL: coeff file '%s' ended early at row %d\n", coeff_path, k);
            return false;
        }
        std::istringstream iss(line);
        std::vector<std::string> toks;
        std::string tok;
        while (iss >> tok) toks.push_back(tok);
        if (toks.size() != 2) {
            std::fprintf(stderr, "FATAL: coeff file row %d has %zu cols (expected 2)\n", k, toks.size());
            return false;
        }
        if (!parse_u64_strict(toks[0], c1[k]) || !parse_u64_strict(toks[1], c2[k])) {
            std::fprintf(stderr, "FATAL: invalid uint64 at row %d\n", k);
            return false;
        }
    }
    while (std::getline(ifs, line)) {
        std::istringstream iss(line);
        std::string extra;
        if (iss >> extra) {
            std::fprintf(stderr, "FATAL: trailing token '%s' after row %d\n", extra.c_str(), K);
            return false;
        }
    }
    return true;
}

static inline void apply_hop_zi(uint32_t ht, i128 vr, i128 vi, i128& hr, i128& hi) {
    switch (ht) {
        case 0: hr += vr; hi += vi; break;   // +1
        case 1: hr -= vr; hi -= vi; break;   // -1
        case 2: hr -= vi; hi += vr; break;   // +i
        case 3: hr += vi; hi -= vr; break;   // -i
        default: std::exit(2);
    }
}

static inline void apply_hop_zomega(uint32_t ht, i128 va, i128 vb, i128& ha, i128& hb) {
    switch (ht) {
        case 0: ha += va;       hb += vb;       break; // +1
        case 1: ha -= va;       hb -= vb;       break; // -1
        case 2: ha -= vb;       hb += va - vb;  break; // +omega
        case 3: ha += vb;       hb += vb - va;  break; // -omega
        case 4: ha += vb - va;  hb -= va;       break; // +omega^2
        case 5: ha += va - vb;  hb += va;       break; // -omega^2
        default: std::exit(2);
    }
}

static int run_selftest() {
    if (floor_div(-1, 3) != -1 || floor_div(-3, 3) != -1 || floor_div(-4, 3) != -2 || floor_div(4, 3) != 1) {
        std::fprintf(stderr, "SELFTEST FAIL: floor_div\n"); return 2;
    }
    i128 q88 = ((i128)1) << 88;
    if (mul_shr63(1ULL << 63, q88) != q88 || mul_shr63(1ULL << 62, -q88) != -(q88 >> 1)) {
        std::fprintf(stderr, "SELFTEST FAIL: mul_shr63 exact\n"); return 2;
    }
    if (mul_shr63(1ULL, (i128)(-1)) != (i128)(-1) ||
        mul_shr63(UINT64_MAX, (i128)(-1)) != (i128)(-2) ||
        mul_shr63(UINT64_MAX, (i128)1) != (i128)1) {
        std::fprintf(stderr, "SELFTEST FAIL: mul_shr63 edge cases\n"); return 2;
    }
    // Check Z[omega] unit phase: omega * omega = omega^2 = (-1, -1), omega^3 = (1, 0)
    i128 ha = 0, hb = 0;
    apply_hop_zomega(2, 1, 0, ha, hb); // +omega * 1 = (0, 1)
    if (ha != 0 || hb != 1) { std::fprintf(stderr, "SELFTEST FAIL: omega*1\n"); return 2; }
    i128 ha2 = 0, hb2 = 0;
    apply_hop_zomega(2, ha, hb, ha2, hb2); // omega^2 = (-1, -1)
    if (ha2 != -1 || hb2 != -1) { std::fprintf(stderr, "SELFTEST FAIL: omega^2\n"); return 2; }
    i128 ha3 = 0, hb3 = 0;
    apply_hop_zomega(2, ha2, hb2, ha3, hb3); // omega^3 = (1, 0)
    if (ha3 != 1 || hb3 != 0) { std::fprintf(stderr, "SELFTEST FAIL: omega^3\n"); return 2; }
    // Check S256 exact signed subtraction and shr1_exact
    S256 s;
    s.add_i128_prod(-7, 6);  // -42
    s.add_i128_prod(5, 4);   // +20 => -22
    s.shr1_exact("selftest");
    if (s.to_dec() != "-11") {
        std::fprintf(stderr, "SELFTEST FAIL: S256 got %s expected -11\n", s.to_dec().c_str()); return 2;
    }
    // Check BOND_TRANS Hermiticity (symmetric 2*h_RP) and M/par conservation
    int cnt = 0;
    for (int ca = 0; ca < 4; ++ca) {
        for (int cb = 0; cb < 4; ++cb) {
            const TransList& tl = BOND_TRANS[(ca << 2) | cb];
            cnt += tl.count;
            for (int t = 0; t < tl.count; ++t) {
                const BondTrans& tr = tl.items[t];
                if (SZ_LUT[tr.ra] + SZ_LUT[tr.rb] != SZ_LUT[ca] + SZ_LUT[cb]) {
                    std::fprintf(stderr, "SELFTEST FAIL: M non-conservation\n"); return 2;
                }
                if (((TRIP_LUT[tr.ra] + TRIP_LUT[tr.rb]) & 1) != ((TRIP_LUT[ca] + TRIP_LUT[cb]) & 1)) {
                    std::fprintf(stderr, "SELFTEST FAIL: par non-conservation\n"); return 2;
                }
                if (tr.dmb != SZ_LUT[tr.rb] - SZ_LUT[cb]) {
                    std::fprintf(stderr, "SELFTEST FAIL: dmb mismatch\n"); return 2;
                }
                // Check transpose entry exists with equal val!
                const TransList& back = BOND_TRANS[(tr.ra << 2) | tr.rb];
                bool found = false;
                for (int u = 0; u < back.count; ++u) {
                    if (back.items[u].ra == ca && back.items[u].rb == cb && back.items[u].val == tr.val) found = true;
                }
                if (!found) { std::fprintf(stderr, "SELFTEST FAIL: non-symmetric BOND_TRANS\n"); return 2; }
            }
        }
    }
    if (cnt != 20) { std::fprintf(stderr, "SELFTEST FAIL: expected 20 off-diag entries, got %d\n", cnt); return 2; }
    std::printf("SELFTEST PASS: floor_div, mul_shr63, Z[omega], S256, BOND_TRANS(20 exact symmetric).\n");
    return 0;
}

int main(int argc, char** argv) {
    if (argc >= 2 && std::strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    if (argc < 11) {
        std::fprintf(stderr,
            "Usage: %s n seam S_leg c_v c_int r_half Q_bits K coeff_file nthreads [--uncompressed] [--compute-wleg] [--verify-first-col]\n",
            argv[0]);
        return 1;
    }
    int n, seam, S_leg, c_v, c_int, r_half, Q_bits, K, nthreads;
    if (!parse_int_strict(argv[1], "n", n) ||
        !parse_int_strict(argv[2], "seam", seam) ||
        !parse_int_strict(argv[3], "S_leg", S_leg) ||
        !parse_int_strict(argv[4], "c_v", c_v) ||
        !parse_int_strict(argv[5], "c_int", c_int) ||
        !parse_int_strict(argv[6], "r_half", r_half) ||
        !parse_int_strict(argv[7], "Q_bits", Q_bits) ||
        !parse_int_strict(argv[8], "K", K) ||
        !parse_int_strict(argv[10], "nthreads", nthreads)) return 1;
    const char* coeff_path = argv[9];

    bool compress = true;
    bool compute_wleg = false;
    bool verify_first_col = false;
    for (int i = 11; i < argc; ++i) {
        if (std::strcmp(argv[i], "--uncompressed") == 0) compress = false;
        else if (std::strcmp(argv[i], "--compute-wleg") == 0) compute_wleg = true;
        else if (std::strcmp(argv[i], "--verify-first-col") == 0) verify_first_col = true;
        else { std::fprintf(stderr, "FATAL: unknown flag '%s'\n", argv[i]); return 1; }
    }
    if (n < 3 || n > 12 || seam < 0 || seam > 3 || r_half <= 0 || Q_bits < 40 || Q_bits > 96 || K < 1 || nthreads < 1) {
        std::fprintf(stderr, "FATAL: invalid parameter range\n");
        return 1;
    }

    std::vector<uint64_t> c1(K + 1), c2(K + 1);
    if (!load_coeffs_strict(coeff_path, K, c1, c2)) return 1;

    const i128 Q = ((i128)1) << Q_bits;
    const int64_t div1 = 2LL * static_cast<int64_t>(r_half);
    const int64_t div2 = static_cast<int64_t>(r_half);
    const uint32_t total_states = 1u << (2 * n);
    std::vector<int32_t> g2l(total_states, -1);

    int M_lo = compress ? 0 : -n;
    std::vector<BlockData> blocks;
    for (int M = M_lo; M <= n; ++M) {
        for (int par = 0; par <= 1; ++par) {
            BlockData b = build_block(n, M, par, seam, S_leg, c_v, c_int, compress, g2l);
            if (b.dim > 0) blocks.push_back(std::move(b));
        }
    }

    U256 W1_tot, W2_tot, WV1_tot, WV2_tot;
    S256 WL1_tot, WL2_tot;
    uint64_t total_reps = 0, total_mult_sum = 0;

    for (const BlockData& blk : blocks) {
        const uint32_t dim = blk.dim;
        const size_t nreps = blk.reps.size();
        total_reps += nreps;
        for (const auto& rep : blk.reps) total_mult_sum += rep.mult;

        int T = std::min<int>(nthreads, static_cast<int>(std::max<size_t>(1, nreps)));
        std::atomic<size_t> next_idx{0};
        std::vector<U256> tW1(T), tW2(T), tWV1(T), tWV2(T);
        std::vector<S256> tWL1(T), tWL2(T);

        auto worker = [&](int tid) {
            const bool is_cplx = (seam == 2 || seam == 3);
            std::vector<i128> v0r(dim), v1r(dim), y1r(dim), y2r(dim);
            std::vector<i128> v0i, v1i, y1i, y2i;
            if (is_cplx) {
                v0i.resize(dim); v1i.resize(dim); y1i.resize(dim); y2i.resize(dim);
            }
            while (true) {
                size_t idx = next_idx.fetch_add(1);
                if (idx >= nreps) break;
                const OrbitRep rep = blk.reps[idx];
                const uint32_t r = rep.local_idx;

                if (!is_cplx) {
                    std::fill(v0r.begin(), v0r.end(), (i128)0);
                    std::fill(v1r.begin(), v1r.end(), (i128)0);
                    std::fill(y1r.begin(), y1r.end(), (i128)0);
                    std::fill(y2r.begin(), y2r.end(), (i128)0);
                    v0r[r] = Q;
                    if (c1[0]) y1r[r] = mul_shr63(c1[0], Q);
                    if (c2[0]) y2r[r] = mul_shr63(c2[0], Q);

                    // v1 = floor(H_neg * v0 / div1) via exact row-gather on row r (symmetric real!)
                    i128 vd = floor_div(Q * (i128)blk.diag[r], div1);
                    v1r[r] = vd;
                    if (c1[1]) y1r[r] += mul_shr63(c1[1], vd);
                    if (c2[1]) y2r[r] += mul_shr63(c2[1], vd);
                    i128 qS = Q * (i128)S_leg;
                    for (uint64_t e = blk.row_ptr[r]; e < blk.row_ptr[r + 1]; ++e) {
                        uint32_t packed = blk.col_packed[e];
                        uint32_t j = packed & COL_MASK;
                        uint32_t ht = packed >> 29;
                        i128 vj = floor_div((ht == 0u) ? qS : -qS, div1);
                        v1r[j] = vj;
                        if (c1[1]) y1r[j] += mul_shr63(c1[1], vj);
                        if (c2[1]) y2r[j] += mul_shr63(c2[1], vj);
                    }
                    if (verify_first_col) {
                        for (uint32_t i = 0; i < dim; ++i) {
                            i128 hop = 0;
                            for (uint64_t e = blk.row_ptr[i]; e < blk.row_ptr[i + 1]; ++e) {
                                uint32_t p = blk.col_packed[e];
                                uint32_t j = p & COL_MASK;
                                uint32_t ht = p >> 29;
                                hop += (ht == 0u) ? v0r[j] : -v0r[j];
                            }
                            i128 ref = floor_div(v0r[i] * (i128)blk.diag[i] + hop * (i128)S_leg, div1);
                            if (ref != v1r[i]) {
                                std::fprintf(stderr, "FATAL: verify-first-col real mismatch at row %u!\n", i);
                                std::exit(2);
                            }
                        }
                    }
                    for (int k = 2; k <= K; ++k) {
                        uint64_t ck1 = c1[k], ck2 = c2[k];
                        for (uint32_t i = 0; i < dim; ++i) {
                            i128 hop = 0;
                            for (uint64_t e = blk.row_ptr[i]; e < blk.row_ptr[i + 1]; ++e) {
                                uint32_t p = blk.col_packed[e];
                                uint32_t j = p & COL_MASK;
                                uint32_t ht = p >> 29;
                                hop += (ht == 0u) ? v1r[j] : -v1r[j];
                            }
                            i128 acc = v1r[i] * (i128)blk.diag[i] + hop * (i128)S_leg;
                            i128 nv = floor_div(acc, div2) - v0r[i];
                            v0r[i] = nv;
                            if (ck1) y1r[i] += mul_shr63(ck1, nv);
                            if (ck2) y2r[i] += mul_shr63(ck2, nv);
                        }
                        std::swap(v0r, v1r);
                    }
                    U256 n1, n2;
                    for (uint32_t i = 0; i < dim; ++i) {
                        n1.add_i128_sq(y1r[i]);
                        n2.add_i128_sq(y2r[i]);
                    }
                    tW1[tid].add_scaled_u256(rep.mult, n1);
                    tW2[tid].add_scaled_u256(rep.mult, n2);
                    tWV1[tid].add_scaled_u256((uint64_t)rep.mult * rep.ntrip, n1);
                    tWV2[tid].add_scaled_u256((uint64_t)rep.mult * rep.ntrip, n2);
                    if (compute_wleg) {
                        // Exact <y, (2*H_leg) y> = sum_i y_i * (zz[i]*y_i - sum_{j in row i} (-2H_leg)_{ij} y_j)!
                        // Recall CSR stores (-2 * H_leg), so (+2 * H_leg) off-diag is NEGATED CSR hop!
                        S256 wl1, wl2;
                        for (uint32_t i = 0; i < dim; ++i) {
                            i128 h1 = 0, h2 = 0;
                            for (uint64_t e = blk.row_ptr[i]; e < blk.row_ptr[i + 1]; ++e) {
                                uint32_t p = blk.col_packed[e];
                                uint32_t j = p & COL_MASK;
                                uint32_t ht = p >> 29;
                                h1 += (ht == 0u) ? y1r[j] : -y1r[j];
                                h2 += (ht == 0u) ? y2r[j] : -y2r[j];
                            }
                            i128 ay1 = y1r[i] * (i128)blk.zz_diag[i] - h1;
                            i128 ay2 = y2r[i] * (i128)blk.zz_diag[i] - h2;
                            wl1.add_i128_prod(y1r[i], ay1);
                            wl2.add_i128_prod(y2r[i], ay2);
                        }
                        tWL1[tid].add_scaled_s256(rep.mult, wl1);
                        tWL2[tid].add_scaled_s256(rep.mult, wl2);
                    }
                } else {
                    std::fill(v0r.begin(), v0r.end(), (i128)0);
                    std::fill(v0i.begin(), v0i.end(), (i128)0);
                    std::fill(v1r.begin(), v1r.end(), (i128)0);
                    std::fill(v1i.begin(), v1i.end(), (i128)0);
                    std::fill(y1r.begin(), y1r.end(), (i128)0);
                    std::fill(y1i.begin(), y1i.end(), (i128)0);
                    std::fill(y2r.begin(), y2r.end(), (i128)0);
                    std::fill(y2i.begin(), y2i.end(), (i128)0);
                    v0r[r] = Q;
                    if (c1[0]) y1r[r] = mul_shr63(c1[0], Q);
                    if (c2[0]) y2r[r] = mul_shr63(c2[0], Q);

                    // Full exact first column v1 = floor(H_neg * (Q e_r) / div1) using Hermitian conj of row r!
                    i128 vd = floor_div(Q * (i128)blk.diag[r], div1);
                    v1r[r] = vd;
                    if (c1[1]) y1r[r] += mul_shr63(c1[1], vd);
                    if (c2[1]) y2r[r] += mul_shr63(c2[1], vd);
                    i128 qS = Q * (i128)S_leg;
                    for (uint64_t e = blk.row_ptr[r]; e < blk.row_ptr[r + 1]; ++e) {
                        uint32_t packed = blk.col_packed[e];
                        uint32_t j = packed & COL_MASK;
                        uint32_t ht = packed >> 29;
                        // Entry H[j, r] = conj(H[r, j])!
                        // For Z[i]: conj(+1)=+1(0), conj(-1)=-1(1), conj(+i)=-i(3), conj(-i)=+i(2)
                        // For Z[omega]: conj(+1)=+1(0), conj(-1)=-1(1), conj(+w)=+w^2(4), conj(-w)=-w^2(5), conj(+w^2)=+w(2), conj(-w^2)=-w(3)
                        i128 ar = 0, ai = 0;
                        if (seam == 2) {
                            uint32_t cht = (ht == 2u) ? 3u : ((ht == 3u) ? 2u : ht);
                            apply_hop_zi(cht, qS, 0, ar, ai);
                        } else {
                            static constexpr uint32_t CONJ_W[6] = {0u, 1u, 4u, 5u, 2u, 3u};
                            apply_hop_zomega(CONJ_W[ht], qS, 0, ar, ai);
                        }
                        i128 vr = floor_div(ar, div1), vi = floor_div(ai, div1);
                        v1r[j] = vr; v1i[j] = vi;
                        if (c1[1]) { y1r[j] += mul_shr63(c1[1], vr); y1i[j] += mul_shr63(c1[1], vi); }
                        if (c2[1]) { y2r[j] += mul_shr63(c2[1], vr); y2i[j] += mul_shr63(c2[1], vi); }
                    }
                    if (verify_first_col) {
                        for (uint32_t i = 0; i < dim; ++i) {
                            i128 hr = 0, hi = 0;
                            for (uint64_t e = blk.row_ptr[i]; e < blk.row_ptr[i + 1]; ++e) {
                                uint32_t p = blk.col_packed[e];
                                uint32_t j = p & COL_MASK;
                                uint32_t ht = p >> 29;
                                if (seam == 2) apply_hop_zi(ht, v0r[j], v0i[j], hr, hi);
                                else apply_hop_zomega(ht, v0r[j], v0i[j], hr, hi);
                            }
                            i128 rr = floor_div(v0r[i] * (i128)blk.diag[i] + hr * (i128)S_leg, div1);
                            i128 ri = floor_div(v0i[i] * (i128)blk.diag[i] + hi * (i128)S_leg, div1);
                            if (rr != v1r[i] || ri != v1i[i]) {
                                std::fprintf(stderr, "FATAL: verify-first-col cplx mismatch at row %u!\n", i);
                                std::exit(2);
                            }
                        }
                    }
                    for (int k = 2; k <= K; ++k) {
                        uint64_t ck1 = c1[k], ck2 = c2[k];
                        for (uint32_t i = 0; i < dim; ++i) {
                            i128 hr = 0, hi = 0;
                            for (uint64_t e = blk.row_ptr[i]; e < blk.row_ptr[i + 1]; ++e) {
                                uint32_t p = blk.col_packed[e];
                                uint32_t j = p & COL_MASK;
                                uint32_t ht = p >> 29;
                                if (seam == 2) apply_hop_zi(ht, v1r[j], v1i[j], hr, hi);
                                else apply_hop_zomega(ht, v1r[j], v1i[j], hr, hi);
                            }
                            i128 accr = v1r[i] * (i128)blk.diag[i] + hr * (i128)S_leg;
                            i128 acci = v1i[i] * (i128)blk.diag[i] + hi * (i128)S_leg;
                            i128 nvr = floor_div(accr, div2) - v0r[i];
                            i128 nvi = floor_div(acci, div2) - v0i[i];
                            v0r[i] = nvr; v0i[i] = nvi;
                            if (ck1) { y1r[i] += mul_shr63(ck1, nvr); y1i[i] += mul_shr63(ck1, nvi); }
                            if (ck2) { y2r[i] += mul_shr63(ck2, nvr); y2i[i] += mul_shr63(ck2, nvi); }
                        }
                        std::swap(v0r, v1r);
                        std::swap(v0i, v1i);
                    }
                    U256 n1, n2;
                    if (seam == 2) {
                        for (uint32_t i = 0; i < dim; ++i) {
                            n1.add_i128_sq(y1r[i]); n1.add_i128_sq(y1i[i]);
                            n2.add_i128_sq(y2r[i]); n2.add_i128_sq(y2i[i]);
                        }
                    } else {
                        // Z[omega] doubled norm: a^2 + b^2 + (a - b)^2 = 2 * (a^2 - ab + b^2)!
                        for (uint32_t i = 0; i < dim; ++i) {
                            n1.add_i128_sq(y1r[i]); n1.add_i128_sq(y1i[i]); n1.add_i128_sq(y1r[i] - y1i[i]);
                            n2.add_i128_sq(y2r[i]); n2.add_i128_sq(y2i[i]); n2.add_i128_sq(y2r[i] - y2i[i]);
                        }
                        n1.shr1_exact("Z[omega] norm1");
                        n2.shr1_exact("Z[omega] norm2");
                    }
                    tW1[tid].add_scaled_u256(rep.mult, n1);
                    tW2[tid].add_scaled_u256(rep.mult, n2);
                    tWV1[tid].add_scaled_u256((uint64_t)rep.mult * rep.ntrip, n1);
                    tWV2[tid].add_scaled_u256((uint64_t)rep.mult * rep.ntrip, n2);
                    if (compute_wleg) {
                        S256 wl1, wl2;
                        for (uint32_t i = 0; i < dim; ++i) {
                            i128 h1r = 0, h1i = 0, h2r = 0, h2i = 0;
                            for (uint64_t e = blk.row_ptr[i]; e < blk.row_ptr[i + 1]; ++e) {
                                uint32_t p = blk.col_packed[e];
                                uint32_t j = p & COL_MASK;
                                uint32_t ht = p >> 29;
                                if (seam == 2) {
                                    apply_hop_zi(ht, y1r[j], y1i[j], h1r, h1i);
                                    apply_hop_zi(ht, y2r[j], y2i[j], h2r, h2i);
                                } else {
                                    apply_hop_zomega(ht, y1r[j], y1i[j], h1r, h1i);
                                    apply_hop_zomega(ht, y2r[j], y2i[j], h2r, h2i);
                                }
                            }
                            i128 ay1r = y1r[i] * (i128)blk.zz_diag[i] - h1r;
                            i128 ay1i = y1i[i] * (i128)blk.zz_diag[i] - h1i;
                            i128 ay2r = y2r[i] * (i128)blk.zz_diag[i] - h2r;
                            i128 ay2i = y2i[i] * (i128)blk.zz_diag[i] - h2i;
                            if (seam == 2) {
                                wl1.add_i128_prod(y1r[i], ay1r); wl1.add_i128_prod(y1i[i], ay1i);
                                wl2.add_i128_prod(y2r[i], ay2r); wl2.add_i128_prod(y2i[i], ay2i);
                            } else {
                                // Doubled Z[omega] Re<y, ay> = y_a*(2*ay_a - ay_b) + y_b*(2*ay_b - ay_a)!
                                wl1.add_i128_prod(y1r[i], (i128)2 * ay1r - ay1i);
                                wl1.add_i128_prod(y1i[i], (i128)2 * ay1i - ay1r);
                                wl2.add_i128_prod(y2r[i], (i128)2 * ay2r - ay2i);
                                wl2.add_i128_prod(y2i[i], (i128)2 * ay2i - ay2r);
                            }
                        }
                        if (seam == 3) {
                            wl1.shr1_exact("Z[omega] wleg1");
                            wl2.shr1_exact("Z[omega] wleg2");
                        }
                        tWL1[tid].add_scaled_s256(rep.mult, wl1);
                        tWL2[tid].add_scaled_s256(rep.mult, wl2);
                    }
                }
            }
        };

        std::vector<std::thread> threads;
        for (int t = 0; t < T; ++t) threads.emplace_back(worker, t);
        for (auto& th : threads) th.join();
        for (int t = 0; t < T; ++t) {
            W1_tot.add_u256(tW1[t]);
            W2_tot.add_u256(tW2[t]);
            WV1_tot.add_u256(tWV1[t]);
            WV2_tot.add_u256(tWV2[t]);
            if (compute_wleg) {
                WL1_tot.add_s256(tWL1[t]);
                WL2_tot.add_s256(tWL2[t]);
            }
        }
    }

    if (total_mult_sum != total_states) {
        std::fprintf(stderr, "FATAL: total_mult_sum=%llu != 4^n=%u!\n",
                     (unsigned long long)total_mult_sum, total_states);
        return 2;
    }

    std::printf("{\"n\":%d,\"seam\":%d,\"S_leg\":%d,\"c_v\":%d,\"c_int\":%d,\"r_half\":%d,\"Q_bits\":%d,\"K\":%d,"
                "\"compressed\":%s,\"reps\":%llu,\"dim\":%u,"
                "\"W1\":\"%s\",\"W2\":\"%s\",\"WV1\":\"%s\",\"WV2\":\"%s\"",
                n, seam, S_leg, c_v, c_int, r_half, Q_bits, K,
                compress ? "true" : "false",
                (unsigned long long)total_reps, total_states,
                W1_tot.to_dec().c_str(), W2_tot.to_dec().c_str(),
                WV1_tot.to_dec().c_str(), WV2_tot.to_dec().c_str());
    if (compute_wleg) {
        std::printf(",\"WL1\":\"%s\",\"WL2\":\"%s\"",
                    WL1_tot.to_dec().c_str(), WL2_tot.to_dec().c_str());
    }
    std::printf("}\n");
    return 0;
}
