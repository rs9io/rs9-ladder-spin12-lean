// Exact 128-bit integer (I128) multi-GPU CUDA Chebyshev trace & diagonal V_trip
// weighted-trace enclosure engine for the 2-leg spin-1/2 Heisenberg ladder
// (4 states/rung: 0=|s>, 1=|t+>, 2=|t0>, 3=|t->), covering ALL 4 S^z-conserving
// Octahedral (O-group) seams:
//   seam=0: I    (theta = 0,      real Z)
//   seam=1: Rz   (theta = pi,     real Z)
//   seam=2: R4   (theta = pi/2,   Gaussian integers Z[i], i^2 = -1)
//   seam=3: R3   (theta = 2*pi/3, Eisenstein integers Z[omega], omega = e^{2*pi*i/3})
//
// Scope: Sub-band B2 GPU production (n = 4..10; outputs W1, W2, WV1, WV2 only).
// Signed W_leg (--compute-wleg for Sub-band A, n <= 6) is strictly CPU-only in chebyshev_ladder_cpu.cpp.
// Bit-for-bit algorithmic mirror of `scripts/chebyshev_ladder_cpu.cpp` for identical execution modes:
//   - Unified integer Hamiltonian H_int = S_leg*(2*H_leg) + c_v*V_trip,
//     H_neg = c_int*I - H_int, X = H_neg / (2*r_half) with |spec(X)| <= 1.
//   - Simultaneous 2-temperature (b1, b2) Chebyshev pass computing BOTH
//     W1, W2 = sum mult * ||y||^2 AND WV1, WV2 = sum mult * ntrip * ||y||^2 at 0% extra matvecs!
//   - Exact 2^63 split-limb `i128_mul_shr63` (handling full 65-bit `hi_lo` carry for all uint64_t c),
//     exact `i128_floor_div`, in-place v0 overwrite, packed 32-bit CSR, and exact per-rep Z[omega]
//     doubled-norm parity check before halving.
//
// Compile (RTX 4090 / RTX 5090):
//   nvcc -O3 -std=c++17 -arch=native -DBATCH_SIZE=32 scripts/chebyshev_ladder_cuda.cu -o scripts/chebyshev_ladder_cuda
//
// Author: Dale Richards-Smith, RS9 Systems (lab@rs9.com.au)

#include <cuda_runtime.h>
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

#ifndef BATCH_SIZE
#define BATCH_SIZE 32
#endif

static_assert(BATCH_SIZE == 16 || BATCH_SIZE == 32, "BATCH_SIZE must be 16 or 32");

#define CUDA_CHECK(call) do { \
    cudaError_t err__ = (call); \
    if (err__ != cudaSuccess) { \
        std::fprintf(stderr, "CUDA error %s at %s:%d\n", cudaGetErrorString(err__), __FILE__, __LINE__); \
        std::exit(1); \
    } \
} while (0)

static constexpr uint32_t COL_MASK = (1u << 29) - 1u;

struct alignas(16) I128 {
    uint64_t lo;
    int64_t hi;
};

__host__ __device__ static inline I128 i128_zero() { return {0ULL, 0LL}; }

__host__ __device__ static inline I128 i128_shl_bits(int bits) {
    if (bits < 64) return {1ULL << bits, 0LL};
    return {0ULL, 1LL << (bits - 64)};
}

__device__ static inline I128 i128_add(I128 a, I128 b) {
    I128 r;
    asm("add.cc.u64 %0, %2, %3;\n\t"
        "addc.s64 %1, %4, %5;"
        : "=l"(r.lo), "=l"(r.hi)
        : "l"(a.lo), "l"(b.lo), "l"(a.hi), "l"(b.hi));
    return r;
}

__device__ static inline I128 i128_sub(I128 a, I128 b) {
    I128 r;
    asm("sub.cc.u64 %0, %2, %3;\n\t"
        "subc.s64 %1, %4, %5;"
        : "=l"(r.lo), "=l"(r.hi)
        : "l"(a.lo), "l"(b.lo), "l"(a.hi), "l"(b.hi));
    return r;
}

__device__ static inline I128 i128_neg(I128 a) {
    return i128_sub({0ULL, 0LL}, a);
}

__device__ static inline I128 i128_mul_i32(I128 a, int32_t d) {
    bool neg = false;
    I128 ua = a;
    if (ua.hi < 0) { ua = i128_neg(ua); neg = !neg; }
    uint64_t ud = (d < 0) ? (uint64_t)(-(int64_t)d) : (uint64_t)d;
    if (d < 0) neg = !neg;
    uint64_t p_lo = ua.lo * ud;
    uint64_t p_hi = __umul64hi(ua.lo, ud) + (uint64_t)ua.hi * ud;
    I128 r = {p_lo, (int64_t)p_hi};
    return neg ? i128_neg(r) : r;
}

__device__ static inline I128 i128_floor_div(I128 a, uint32_t d) {
    bool neg = (a.hi < 0);
    I128 ua = neg ? i128_neg(a) : a;
    uint64_t uhi = (uint64_t)ua.hi;
    uint64_t ulo = ua.lo;
    uint64_t q_hi = uhi / d;
    uint64_t r_hi = uhi % d;
    uint64_t t1 = (r_hi << 32) | (ulo >> 32);
    uint64_t q1 = t1 / d;
    uint64_t r1 = t1 % d;
    uint64_t t0 = (r1 << 32) | (ulo & 0xFFFFFFFFULL);
    uint64_t q0 = t0 / d;
    uint64_t rem = t0 % d;
    uint64_t q_lo = (q1 << 32) | q0;
    I128 q = {q_lo, (int64_t)q_hi};
    if (!neg) return q;
    q = i128_neg(q);
    if (rem != 0ULL) q = i128_sub(q, {1ULL, 0LL});
    return q;
}

// Exact floor((c * v) / 2^63) for unsigned uint64_t c and signed I128 v.
// Bit-for-bit identical to C++ mul_shr63!
__device__ static inline I128 i128_mul_shr63(uint64_t c, I128 v) {
    bool neg = (v.hi < 0);
    uint64_t uvh = neg ? (uint64_t)(-(v.hi + 1LL)) + 1ULL : (uint64_t)v.hi;
    I128 t1 = {c * uvh, (int64_t)__umul64hi(c, uvh)};
    if (neg) t1 = i128_neg(t1);
    I128 t1_2 = i128_add(t1, t1);
    uint64_t p_lo = c * v.lo;
    uint64_t p_hi = __umul64hi(c, v.lo);
    I128 hi_lo = {(p_hi << 1) | (p_lo >> 63), (int64_t)(p_hi >> 63)};
    return i128_add(t1_2, hi_lo);
}

using u128 = __uint128_t;
struct U256 {
    uint64_t w[4] = {0, 0, 0, 0};

    void add_u256(const U256& o) {
        u128 c = 0;
        for (int i = 0; i < 4; ++i) { c += (u128)w[i] + o.w[i]; w[i] = (uint64_t)c; c >>= 64; }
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
    void shr1_exact() {
        if ((w[0] & 1ULL) != 0ULL) {
            std::fprintf(stderr, "FATAL: odd doubled Z[omega] norm before >> 1!\n");
            std::exit(2);
        }
        w[0] = (w[0] >> 1) | (w[1] << 63);
        w[1] = (w[1] >> 1) | (w[2] << 63);
        w[2] = (w[2] >> 1) | (w[3] << 63);
        w[3] = (w[3] >> 1);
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

struct alignas(32) DevU256 {
    uint64_t w[4];
};

__device__ static inline void dev_u256_add_sq(DevU256& dst, I128 x) {
    if (x.hi < 0) x = i128_neg(x);
    uint64_t a0 = x.lo, a1 = (uint64_t)x.hi;
    if ((a0 | a1) == 0ULL) return;
    uint64_t p00_lo = a0 * a0, p00_hi = __umul64hi(a0, a0);
    uint64_t p01_lo = a0 * a1, p01_hi = __umul64hi(a0, a1);
    uint64_t p11_lo = a1 * a1, p11_hi = __umul64hi(a1, a1);
    asm("add.cc.u64  %0, %0, %4;\n\t"
        "addc.cc.u64 %1, %1, %5;\n\t"
        "addc.cc.u64 %2, %2, %6;\n\t"
        "addc.u64    %3, %3, %7;"
        : "+l"(dst.w[0]), "+l"(dst.w[1]), "+l"(dst.w[2]), "+l"(dst.w[3])
        : "l"(p00_lo), "l"(p00_hi), "l"(p11_lo), "l"(p11_hi));
    asm("add.cc.u64  %0, %0, %3;\n\t"
        "addc.cc.u64 %1, %1, %4;\n\t"
        "addc.u64    %2, %2, 0;"
        : "+l"(dst.w[1]), "+l"(dst.w[2]), "+l"(dst.w[3])
        : "l"(p01_lo), "l"(p01_hi));
    asm("add.cc.u64  %0, %0, %3;\n\t"
        "addc.cc.u64 %1, %1, %4;\n\t"
        "addc.u64    %2, %2, 0;"
        : "+l"(dst.w[1]), "+l"(dst.w[2]), "+l"(dst.w[3])
        : "l"(p01_lo), "l"(p01_hi));
}

__device__ static inline void dev_u256_add(DevU256& dst, const DevU256& src) {
    asm("add.cc.u64  %0, %0, %4;\n\t"
        "addc.cc.u64 %1, %1, %5;\n\t"
        "addc.cc.u64 %2, %2, %6;\n\t"
        "addc.u64    %3, %3, %7;"
        : "+l"(dst.w[0]), "+l"(dst.w[1]), "+l"(dst.w[2]), "+l"(dst.w[3])
        : "l"(src.w[0]), "l"(src.w[1]), "l"(src.w[2]), "l"(src.w[3]));
}

__device__ static inline void dev_apply_hop_zi(uint32_t ht, I128 vr, I128 vi, I128& hr, I128& hi) {
    if (ht == 0u)      { hr = i128_add(hr, vr); hi = i128_add(hi, vi); }
    else if (ht == 1u) { hr = i128_sub(hr, vr); hi = i128_sub(hi, vi); }
    else if (ht == 2u) { hr = i128_sub(hr, vi); hi = i128_add(hi, vr); }
    else               { hr = i128_add(hr, vi); hi = i128_sub(hi, vr); }
}

__device__ static inline void dev_apply_hop_zomega(uint32_t ht, I128 va, I128 vb, I128& ha, I128& hb) {
    if (ht == 0u)      { ha = i128_add(ha, va);              hb = i128_add(hb, vb); }
    else if (ht == 1u) { ha = i128_sub(ha, va);              hb = i128_sub(hb, vb); }
    else if (ht == 2u) { ha = i128_sub(ha, vb);              hb = i128_add(hb, i128_sub(va, vb)); }
    else if (ht == 3u) { ha = i128_add(ha, vb);              hb = i128_add(hb, i128_sub(vb, va)); }
    else if (ht == 4u) { ha = i128_add(ha, i128_sub(vb, va)); hb = i128_sub(hb, va); }
    else               { ha = i128_add(ha, i128_sub(va, vb)); hb = i128_add(hb, va); }
}

// Exact check |x| > (lim_hi * 2^64) for lim_hi > 0 (two's-complement exact, zero overflow!).
__device__ __host__ __forceinline__ bool i128_abs_gt_pow2(I128 x, int64_t lim_hi) {
    return (x.hi > lim_hi) || (x.hi < -lim_hi) || (x.hi == lim_hi && x.lo != 0ULL);
}

__global__ void init_real_kernel(
    int B_act, const uint32_t* __restrict__ rep_rows,
    const int32_t* __restrict__ diag, const uint32_t* __restrict__ row_ptr,
    const uint32_t* __restrict__ col_packed,
    I128 Q, int32_t S_leg, uint32_t div1, int64_t lim_hi,
    uint64_t c1_0, uint64_t c2_0, uint64_t c1_1, uint64_t c2_1,
    I128* __restrict__ v0, I128* __restrict__ v1,
    I128* __restrict__ y1, I128* __restrict__ y2,
    int* __restrict__ d_overflow)
{
    int b = threadIdx.x;
    if (b >= B_act) return;
    uint32_t r = rep_rows[b];
    size_t ridx = (size_t)r * BATCH_SIZE + (size_t)b;
    v0[ridx] = Q;
    if (c1_0) y1[ridx] = i128_mul_shr63(c1_0, Q);
    if (c2_0) y2[ridx] = i128_mul_shr63(c2_0, Q);

    I128 vd = i128_floor_div(i128_mul_i32(Q, diag[r]), div1);
    if (i128_abs_gt_pow2(vd, lim_hi)) { atomicOr(d_overflow, 1); vd = i128_zero(); }
    v1[ridx] = vd;
    if (c1_1) y1[ridx] = i128_add(y1[ridx], i128_mul_shr63(c1_1, vd));
    if (c2_1) y2[ridx] = i128_add(y2[ridx], i128_mul_shr63(c2_1, vd));

    I128 qS = i128_mul_i32(Q, S_leg);
    I128 nqS = i128_neg(qS);
    for (uint32_t e = row_ptr[r]; e < row_ptr[r + 1]; ++e) {
        uint32_t packed = col_packed[e];
        uint32_t j = packed & COL_MASK;
        uint32_t ht = packed >> 29;
        I128 vj = i128_floor_div((ht == 0u) ? qS : nqS, div1);
        if (i128_abs_gt_pow2(vj, lim_hi)) { atomicOr(d_overflow, 1); vj = i128_zero(); }
        size_t jidx = (size_t)j * BATCH_SIZE + (size_t)b;
        v1[jidx] = vj;
        if (c1_1) y1[jidx] = i128_add(y1[jidx], i128_mul_shr63(c1_1, vj));
        if (c2_1) y2[jidx] = i128_add(y2[jidx], i128_mul_shr63(c2_1, vj));
    }
}

__global__ void step_real_kernel(
    uint32_t dim, int B_act, const int32_t* __restrict__ diag,
    const uint32_t* __restrict__ row_ptr, const uint32_t* __restrict__ col_packed,
    int32_t S_leg, uint32_t div2, int64_t lim_hi, uint64_t ck1, uint64_t ck2,
    I128* __restrict__ v0, const I128* __restrict__ v1,
    I128* __restrict__ y1, I128* __restrict__ y2,
    int* __restrict__ d_overflow)
{
    size_t tid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t i = (uint32_t)(tid / BATCH_SIZE);
    int lane = (int)(tid & (BATCH_SIZE - 1));
    if (i >= dim || lane >= B_act) return;
    size_t idx = (size_t)i * BATCH_SIZE + (size_t)lane;

    I128 hop = i128_zero();
    uint32_t start = row_ptr[i], end = row_ptr[i + 1];
    for (uint32_t e = start; e < end; ++e) {
        uint32_t packed = col_packed[e];
        uint32_t j = packed & COL_MASK;
        uint32_t ht = packed >> 29;
        I128 vj = v1[(size_t)j * BATCH_SIZE + (size_t)lane];
        hop = (ht == 0u) ? i128_add(hop, vj) : i128_sub(hop, vj);
    }
    I128 acc = i128_add(i128_mul_i32(v1[idx], diag[i]), i128_mul_i32(hop, S_leg));
    I128 nv = i128_sub(i128_floor_div(acc, div2), v0[idx]);
    // Inductive I128 overflow barrier: host ensures peak_mult * 2^(Q_bits+2) <= 2^125, so clamping
    // any entry > 2^(Q_bits+2) and flagging d_overflow makes signed I128 overflow impossible!
    if (i128_abs_gt_pow2(nv, lim_hi)) { atomicOr(d_overflow, 1); nv = i128_zero(); }
    v0[idx] = nv;
    if (ck1) y1[idx] = i128_add(y1[idx], i128_mul_shr63(ck1, nv));
    if (ck2) y2[idx] = i128_add(y2[idx], i128_mul_shr63(ck2, nv));
}

__global__ void init_cplx_kernel(
    int seam, int B_act, const uint32_t* __restrict__ rep_rows,
    const int32_t* __restrict__ diag, const uint32_t* __restrict__ row_ptr,
    const uint32_t* __restrict__ col_packed,
    I128 Q, int32_t S_leg, uint32_t div1, int64_t lim_hi,
    uint64_t c1_0, uint64_t c2_0, uint64_t c1_1, uint64_t c2_1,
    I128* __restrict__ v0r, I128* __restrict__ v1r, I128* __restrict__ v1i,
    I128* __restrict__ y1r, I128* __restrict__ y1i,
    I128* __restrict__ y2r, I128* __restrict__ y2i,
    int* __restrict__ d_overflow)
{
    int b = threadIdx.x;
    if (b >= B_act) return;
    uint32_t r = rep_rows[b];
    size_t ridx = (size_t)r * BATCH_SIZE + (size_t)b;
    v0r[ridx] = Q;
    if (c1_0) y1r[ridx] = i128_mul_shr63(c1_0, Q);
    if (c2_0) y2r[ridx] = i128_mul_shr63(c2_0, Q);

    I128 vd = i128_floor_div(i128_mul_i32(Q, diag[r]), div1);
    if (i128_abs_gt_pow2(vd, lim_hi)) { atomicOr(d_overflow, 1); vd = i128_zero(); }
    v1r[ridx] = vd;
    if (c1_1) y1r[ridx] = i128_add(y1r[ridx], i128_mul_shr63(c1_1, vd));
    if (c2_1) y2r[ridx] = i128_add(y2r[ridx], i128_mul_shr63(c2_1, vd));

    I128 qS = i128_mul_i32(Q, S_leg);
    const uint32_t CONJ_W[6] = {0u, 1u, 4u, 5u, 2u, 3u};
    for (uint32_t e = row_ptr[r]; e < row_ptr[r + 1]; ++e) {
        uint32_t packed = col_packed[e];
        uint32_t j = packed & COL_MASK;
        uint32_t ht = packed >> 29;
        I128 ar = i128_zero(), ai = i128_zero();
        if (seam == 2) {
            uint32_t cht = (ht == 2u) ? 3u : ((ht == 3u) ? 2u : ht);
            dev_apply_hop_zi(cht, qS, i128_zero(), ar, ai);
        } else {
            dev_apply_hop_zomega(CONJ_W[ht], qS, i128_zero(), ar, ai);
        }
        I128 vr = i128_floor_div(ar, div1);
        I128 vi = i128_floor_div(ai, div1);
        if (i128_abs_gt_pow2(vr, lim_hi) || i128_abs_gt_pow2(vi, lim_hi)) {
            atomicOr(d_overflow, 1); vr = i128_zero(); vi = i128_zero();
        }
        size_t jidx = (size_t)j * BATCH_SIZE + (size_t)b;
        v1r[jidx] = vr;
        v1i[jidx] = vi;
        if (c1_1) {
            y1r[jidx] = i128_add(y1r[jidx], i128_mul_shr63(c1_1, vr));
            y1i[jidx] = i128_add(y1i[jidx], i128_mul_shr63(c1_1, vi));
        }
        if (c2_1) {
            y2r[jidx] = i128_add(y2r[jidx], i128_mul_shr63(c2_1, vr));
            y2i[jidx] = i128_add(y2i[jidx], i128_mul_shr63(c2_1, vi));
        }
    }
}

__global__ void step_cplx_kernel(
    int seam, uint32_t dim, int B_act, const int32_t* __restrict__ diag,
    const uint32_t* __restrict__ row_ptr, const uint32_t* __restrict__ col_packed,
    int32_t S_leg, uint32_t div2, int64_t lim_hi, uint64_t ck1, uint64_t ck2,
    I128* __restrict__ v0r, I128* __restrict__ v0i,
    const I128* __restrict__ v1r, const I128* __restrict__ v1i,
    I128* __restrict__ y1r, I128* __restrict__ y1i,
    I128* __restrict__ y2r, I128* __restrict__ y2i,
    int* __restrict__ d_overflow)
{
    size_t tid = (size_t)blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t i = (uint32_t)(tid / BATCH_SIZE);
    int lane = (int)(tid & (BATCH_SIZE - 1));
    if (i >= dim || lane >= B_act) return;
    size_t idx = (size_t)i * BATCH_SIZE + (size_t)lane;

    I128 hr = i128_zero(), hi = i128_zero();
    uint32_t start = row_ptr[i], end = row_ptr[i + 1];
    for (uint32_t e = start; e < end; ++e) {
        uint32_t packed = col_packed[e];
        uint32_t j = packed & COL_MASK;
        uint32_t ht = packed >> 29;
        size_t jidx = (size_t)j * BATCH_SIZE + (size_t)lane;
        I128 vr = v1r[jidx], vi = v1i[jidx];
        if (seam == 2) dev_apply_hop_zi(ht, vr, vi, hr, hi);
        else dev_apply_hop_zomega(ht, vr, vi, hr, hi);
    }
    I128 accr = i128_add(i128_mul_i32(v1r[idx], diag[i]), i128_mul_i32(hr, S_leg));
    I128 acci = i128_add(i128_mul_i32(v1i[idx], diag[i]), i128_mul_i32(hi, S_leg));
    I128 nvr = i128_sub(i128_floor_div(accr, div2), v0r[idx]);
    I128 nvi = i128_sub(i128_floor_div(acci, div2), v0i[idx]);
    if (i128_abs_gt_pow2(nvr, lim_hi) || i128_abs_gt_pow2(nvi, lim_hi)) {
        atomicOr(d_overflow, 1); nvr = i128_zero(); nvi = i128_zero();
    }
    v0r[idx] = nvr;
    v0i[idx] = nvi;
    if (ck1) {
        y1r[idx] = i128_add(y1r[idx], i128_mul_shr63(ck1, nvr));
        y1i[idx] = i128_add(y1i[idx], i128_mul_shr63(ck1, nvi));
    }
    if (ck2) {
        y2r[idx] = i128_add(y2r[idx], i128_mul_shr63(ck2, nvr));
        y2i[idx] = i128_add(y2i[idx], i128_mul_shr63(ck2, nvi));
    }
}

__global__ void reduce_norms_kernel(
    int seam, uint32_t dim, int B_act,
    const I128* __restrict__ y1r, const I128* __restrict__ y1i,
    const I128* __restrict__ y2r, const I128* __restrict__ y2i,
    DevU256* __restrict__ out1, DevU256* __restrict__ out2)
{
    // One block per lane b in 0..B_act-1!
    int b = blockIdx.x;
    if (b >= B_act) return;
    __shared__ DevU256 sh1[256];
    __shared__ DevU256 sh2[256];
    int tid = threadIdx.x;
    DevU256 acc1 = {{0, 0, 0, 0}};
    DevU256 acc2 = {{0, 0, 0, 0}};
    for (uint32_t i = (uint32_t)tid; i < dim; i += (uint32_t)blockDim.x) {
        size_t idx = (size_t)i * BATCH_SIZE + (size_t)b;
        I128 a1 = y1r[idx], a2 = y2r[idx];
        dev_u256_add_sq(acc1, a1);
        dev_u256_add_sq(acc2, a2);
        if (seam == 2) {
            dev_u256_add_sq(acc1, y1i[idx]);
            dev_u256_add_sq(acc2, y2i[idx]);
        } else if (seam == 3) {
            I128 b1 = y1i[idx], b2 = y2i[idx];
            dev_u256_add_sq(acc1, b1);
            dev_u256_add_sq(acc1, i128_sub(a1, b1));
            dev_u256_add_sq(acc2, b2);
            dev_u256_add_sq(acc2, i128_sub(a2, b2));
        }
    }
    sh1[tid] = acc1;
    sh2[tid] = acc2;
    __syncthreads();
    for (int s = blockDim.x >> 1; s > 0; s >>= 1) {
        if (tid < s) {
            dev_u256_add(sh1[tid], sh1[tid + s]);
            dev_u256_add(sh2[tid], sh2[tid + s]);
        }
        __syncthreads();
    }
    if (tid == 0) {
        out1[b] = sh1[0];
        out2[b] = sh2[0];
    }
}

// =========================================================================
// Host CSR Builder (exact mirror of scripts/chebyshev_ladder_cpu.cpp!)
// =========================================================================
struct BondTrans { uint8_t ra, rb; int8_t val, dmb; };
struct TransList { uint8_t count; BondTrans items[3]; };
static constexpr int8_t SZ_LUT[4] = {0, 1, 0, -1};
static constexpr int8_t TRIP_LUT[4] = {0, 1, 1, 1};
static constexpr uint8_t FLIP_LUT[4] = {0, 3, 2, 1};

static constexpr TransList BOND_TRANS[16] = {
    {3, {{1, 3,  1, -1}, {2, 2, -1,  0}, {3, 1,  1,  1}}},
    {1, {{1, 0, -1, -1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {1, {{2, 0, -1,  0}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {1, {{3, 0, -1,  1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {1, {{0, 1, -1,  1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {0, {{0, 0,  0,  0}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {1, {{2, 1,  1,  1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {2, {{0, 0,  1,  1}, {2, 2,  1,  1}, {0, 0,  0,  0}}},
    {1, {{0, 2, -1,  0}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {1, {{1, 2,  1, -1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {3, {{0, 0, -1,  0}, {1, 3,  1, -1}, {3, 1,  1,  1}}},
    {1, {{3, 2,  1,  1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {1, {{0, 3, -1, -1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {2, {{0, 0,  1, -1}, {2, 2,  1, -1}, {0, 0,  0,  0}}},
    {1, {{2, 3,  1, -1}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
    {0, {{0, 0,  0,  0}, {0, 0,  0,  0}, {0, 0,  0,  0}}},
};

struct OrbitRep { uint32_t local_idx, mult, ntrip; };
struct BlockData {
    int M, par;
    uint32_t dim;
    std::vector<uint32_t> states;
    std::vector<int32_t> diag;
    std::vector<uint32_t> row_ptr;
    std::vector<uint32_t> col_packed;
    std::vector<OrbitRep> reps;
};

static inline uint32_t hop_type_for(int8_t val_2hleg, int8_t dmb, bool is_seam, int seam) {
    int s = -static_cast<int>(val_2hleg);
    if (!is_seam || seam == 0 || dmb == 0) return (s > 0) ? 0u : 1u;
    if (seam == 1) { s = -s; return (s > 0) ? 0u : 1u; }
    if (seam == 2) return (s * static_cast<int>(dmb) > 0) ? 2u : 3u;
    if (dmb > 0) return (s > 0) ? 2u : 3u;
    return (s > 0) ? 4u : 5u;
}

static BlockData build_block(int n, int M, int par, int seam,
                             int32_t S_leg, int32_t c_v, int32_t c_int, int32_t r_half,
                             bool compress, std::vector<int32_t>& g2l) {
    BlockData blk; blk.M = M; blk.par = par;
    uint32_t total = 1u << (2 * n);
    for (uint32_t code = 0; code < total; ++code) {
        uint32_t x = code; int m_sum = 0, ntrip = 0;
        for (int j = 0; j < n; ++j) {
            uint8_t d = x & 3u; m_sum += SZ_LUT[d]; ntrip += TRIP_LUT[d]; x >>= 2;
        }
        if (m_sum == M && ((n - ntrip) & 1) == par) {
            g2l[code] = static_cast<int32_t>(blk.states.size());
            blk.states.push_back(code);
        }
    }
    blk.dim = static_cast<uint32_t>(blk.states.size());
    if (blk.dim == 0) return blk;
    blk.diag.resize(blk.dim);
    blk.row_ptr.resize((size_t)blk.dim + 1);
    blk.col_packed.reserve((size_t)blk.dim * (size_t)(2 * n + 2));
    uint8_t dig[16];
    for (uint32_t i = 0; i < blk.dim; ++i) {
        uint32_t code = blk.states[i]; int ntrip = 0;
        for (int j = 0; j < n; ++j) { dig[j] = (code >> (2 * j)) & 3u; ntrip += TRIP_LUT[dig[j]]; }
        int zz = 0;
        for (int j = 0; j < n; ++j) {
            int k = (j + 1 == n) ? 0 : (j + 1);
            zz += static_cast<int>(SZ_LUT[dig[j]]) * static_cast<int>(SZ_LUT[dig[k]]);
        }
        int64_t d_r = (int64_t)c_int - (int64_t)S_leg * zz - (int64_t)c_v * ntrip;
        if (std::abs(d_r) > 2LL * (int64_t)r_half) {
            std::fprintf(stderr, "FATAL: basis diagonal offset %lld exceeds window half-width 2*r_half=%lld\n",
                         (long long)d_r, (long long)(2LL * (int64_t)r_half));
            std::exit(2);
        }
        blk.diag[i] = static_cast<int32_t>(d_r);
        blk.row_ptr[i] = static_cast<uint32_t>(blk.col_packed.size());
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
                if (dst < 0) std::exit(2);
                uint32_t ht = hop_type_for(tr.val, static_cast<int8_t>(-tr.dmb), is_seam, seam);
                blk.col_packed.push_back(static_cast<uint32_t>(dst) | (ht << 29));
            }
        }
    }
    blk.row_ptr[blk.dim] = static_cast<uint32_t>(blk.col_packed.size());
    if (!compress) {
        blk.reps.reserve(blk.dim);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            uint32_t x = blk.states[i], nt = 0;
            for (int j = 0; j < n; ++j) { nt += TRIP_LUT[x & 3u]; x >>= 2; }
            blk.reps.push_back({i, 1u, nt});
        }
    } else {
        std::vector<uint8_t> vis(blk.dim, 0);
        std::vector<uint32_t> orb; orb.reserve(4 * n);
        for (uint32_t i = 0; i < blk.dim; ++i) {
            if (vis[i]) continue;
            uint32_t code = blk.states[i], nt = 0;
            for (int j = 0; j < n; ++j) { dig[j] = (code >> (2 * j)) & 3u; nt += TRIP_LUT[dig[j]]; }
            orb.clear();
            int neg_max = (M == 0) ? 2 : 1;
            for (int neg = 0; neg < neg_max; ++neg)
                for (int rev = 0; rev < 2; ++rev)
                    for (int sh = 0; sh < n; ++sh) {
                        uint32_t ncode = 0;
                        for (int j = 0; j < n; ++j) {
                            int idx = rev ? ((n - 1 - j + sh) % n) : ((j + sh) % n);
                            uint8_t d = dig[idx]; if (neg) d = FLIP_LUT[d];
                            ncode |= (static_cast<uint32_t>(d) << (2 * j));
                        }
                        int32_t loc = g2l[ncode]; if (loc < 0) std::exit(2);
                        if (!vis[loc]) { vis[loc] = 1; orb.push_back(static_cast<uint32_t>(loc)); }
                    }
            blk.reps.push_back({i, static_cast<uint32_t>(orb.size()) * (M > 0 ? 2u : 1u), nt});
        }
    }
    for (uint32_t code : blk.states) g2l[code] = -1;
    return blk;
}

static bool parse_int_strict(const char* s, const char* name, int& out) {
    if (!s || s[0] == '\0' || std::isspace(static_cast<unsigned char>(s[0]))) return false;
    errno = 0; char* end = nullptr;
    long long v = std::strtoll(s, &end, 10);
    if (errno == ERANGE || end == s || *end != '\0' || v < INT_MIN || v > INT_MAX) return false;
    out = static_cast<int>(v); return true;
}

static bool parse_u64_strict(const std::string& tok, uint64_t& out) {
    if (tok.empty()) return false;
    for (unsigned char ch : tok) if (!std::isdigit(ch)) return false;
    errno = 0; char* end = nullptr;
    unsigned long long v = std::strtoull(tok.c_str(), &end, 10);
    if (errno == ERANGE || end != tok.c_str() + tok.size()) return false;
    out = static_cast<uint64_t>(v); return true;
}

static bool load_coeffs_strict(const char* path, int K, std::vector<uint64_t>& c1, std::vector<uint64_t>& c2) {
    std::ifstream ifs(path); if (!ifs.is_open()) return false;
    std::string line;
    for (int k = 0; k <= K; ++k) {
        if (!std::getline(ifs, line)) return false;
        std::istringstream iss(line); std::vector<std::string> toks; std::string t;
        while (iss >> t) toks.push_back(t);
        if (toks.size() != 2 || !parse_u64_strict(toks[0], c1[k]) || !parse_u64_strict(toks[1], c2[k])) return false;
    }
    while (std::getline(ifs, line)) { std::istringstream iss(line); std::string e; if (iss >> e) return false; }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 11) {
        std::fprintf(stderr, "Usage: %s n seam S_leg c_v c_int r_half Q_bits K coeff_file ngpus [--uncompressed] [--gpu-id ID]\n", argv[0]);
        return 1;
    }
    int n, seam, S_leg, c_v, c_int, r_half, Q_bits, K, ngpus_req;
    if (!parse_int_strict(argv[1], "n", n) || !parse_int_strict(argv[2], "seam", seam) ||
        !parse_int_strict(argv[3], "S_leg", S_leg) || !parse_int_strict(argv[4], "c_v", c_v) ||
        !parse_int_strict(argv[5], "c_int", c_int) || !parse_int_strict(argv[6], "r_half", r_half) ||
        !parse_int_strict(argv[7], "Q_bits", Q_bits) || !parse_int_strict(argv[8], "K", K) ||
        !parse_int_strict(argv[10], "ngpus", ngpus_req)) return 1;
    bool compress = true;
    bool has_gpu_id = false;
    int forced_gpu_id = 0;
    for (int i = 11; i < argc; ++i) {
        if (std::strcmp(argv[i], "--uncompressed") == 0) compress = false;
        else if (std::strcmp(argv[i], "--gpu-id") == 0 && i + 1 < argc) {
            if (!parse_int_strict(argv[++i], "gpu-id", forced_gpu_id)) return 1;
            has_gpu_id = true;
        } else { std::fprintf(stderr, "FATAL: unknown flag %s\n", argv[i]); return 1; }
    }
    // Strict parameter range, spectral-window, & exact I128 overflow guards!
    if (n < 3 || n > 12 || seam < 0 || seam > 3 || S_leg <= 0 || S_leg > 100000 ||
        c_v < 0 || c_v > 100000 || r_half <= 0 || r_half > (INT32_MAX / 4) ||
        Q_bits < 64 || Q_bits > 92 || K < 1 || K > 4096 || ngpus_req < 1) {
        std::fprintf(stderr, "FATAL: CLI parameter out of safe range (n=%d seam=%d S_leg=%d c_v=%d r_half=%d Q_bits=%d K=%d ngpus=%d)\n",
                     n, seam, S_leg, c_v, r_half, Q_bits, K, ngpus_req);
        return 1;
    }
    // Every valid spectral window [c_int - 2*r_half, c_int + 2*r_half] MUST enclose both the
    // all-singlet diagonal (H_int = 0) and the fully-polarized diagonal (H_int = n*(c_v + S_leg)),
    // AND every basis diagonal (verified per-state inside build_block)!
    int64_t E_lo_w = (int64_t)c_int - 2LL * (int64_t)r_half;
    int64_t E_hi_w = (int64_t)c_int + 2LL * (int64_t)r_half;
    int64_t diag_lo_min = (c_v >= S_leg) ? 0LL : ((int64_t)n * ((int64_t)c_v - (int64_t)S_leg));
    int64_t diag_hi_max = (int64_t)n * ((int64_t)c_v + (int64_t)S_leg);
    if (E_lo_w > diag_lo_min || E_hi_w < diag_hi_max) {
        std::fprintf(stderr, "FATAL: spectral window [%lld, %lld] fails to enclose diagonal range [%lld, %lld]\n",
                     (long long)E_lo_w, (long long)E_hi_w, (long long)diag_lo_min, (long long)diag_hi_max);
        return 1;
    }
    int64_t diag_int32_lim = std::abs((int64_t)c_int) + (int64_t)n * ((int64_t)c_v + (int64_t)S_leg);
    if (diag_int32_lim > (int64_t)(INT32_MAX / 2)) {
        std::fprintf(stderr, "FATAL: diagonal magnitude %lld exceeds safe int32 range\n", (long long)diag_int32_lim);
        return 1;
    }
    // Reject pathological uncertified windows far outside algebraic [-3*n*S_leg, n*(c_v+S_leg)]!
    int64_t alg_span_cap = 4LL * (int64_t)n * ((int64_t)S_leg + (int64_t)c_v) + 64LL;
    if (std::abs((int64_t)c_int) + 2LL * (int64_t)r_half > alg_span_cap) {
        std::fprintf(stderr, "FATAL: window |c_int|+2*r_half exceeds algebraic spectrum bound %lld\n", (long long)alg_span_cap);
        return 1;
    }
    uint64_t peak_mult = 2ULL * (uint64_t)r_half + 6ULL * (uint64_t)n * (uint64_t)S_leg;
    // Inductive I128 safety: every v0,v1 entry stays <= 2^(Q_bits+2), so peak_mult <= 2^(123-Q_bits)
    // proves |acc| <= 2^125 < 2^127-1 unconditionally (even on uncertified windows, before d_overflow trips!).
    if (peak_mult > (1ULL << (123 - Q_bits))) {
        std::fprintf(stderr, "FATAL: I128 matvec peak_mult=%llu exceeds safe limit 2^(123-%d)\n",
                     (unsigned long long)peak_mult, Q_bits);
        return 1;
    }
    std::vector<uint64_t> c1(K + 1), c2(K + 1);
    if (!load_coeffs_strict(argv[9], K, c1, c2)) { std::fprintf(stderr, "FATAL: bad coeff file\n"); return 1; }
    // Verify Chebyshev coefficient sums are bounded (sum c_k <= 1 at scale 2^63, preventing scaled-sum overflow!)
    unsigned __int128 s1 = 0, s2 = 0;
    for (int k = 0; k <= K; ++k) { s1 += c1[k]; s2 += c2[k]; }
    unsigned __int128 c_sum_cap = ((unsigned __int128)1 << 63) + (unsigned __int128)(K + 16);
    if (s1 > c_sum_cap || s2 > c_sum_cap) {
        std::fprintf(stderr, "FATAL: Chebyshev coefficient sum exceeds 2^63 + K + 16\n");
        return 1;
    }

    int dev_cnt = 0;
    CUDA_CHECK(cudaGetDeviceCount(&dev_cnt));
    if (dev_cnt < 1) { std::fprintf(stderr, "FATAL: no CUDA devices\n"); return 1; }
    if (has_gpu_id && (forced_gpu_id < 0 || forced_gpu_id >= dev_cnt)) {
        std::fprintf(stderr, "FATAL: --gpu-id %d out of range [0, %d)\n", forced_gpu_id, dev_cnt);
        return 1;
    }
    int ngpus = has_gpu_id ? 1 : std::min(dev_cnt, std::max(1, ngpus_req));

    const I128 Q = i128_shl_bits(Q_bits);
    const uint32_t div1 = 2u * static_cast<uint32_t>(r_half);
    const uint32_t div2 = static_cast<uint32_t>(r_half);
    const uint32_t total_states = 1u << (2 * n);
    std::vector<int32_t> g2l(total_states, -1);

    int M_lo = compress ? 0 : -n;
    std::vector<BlockData> blocks;
    for (int M = M_lo; M <= n; ++M)
        for (int par = 0; par <= 1; ++par) {
            BlockData b = build_block(n, M, par, seam, S_leg, c_v, c_int, r_half, compress, g2l);
            if (b.dim > 0) blocks.push_back(std::move(b));
        }

    U256 W1_tot, W2_tot, WV1_tot, WV2_tot;
    uint64_t total_reps = 0, total_mult_sum = 0;
    const bool is_cplx = (seam == 2 || seam == 3);

    for (const BlockData& blk : blocks) {
        const uint32_t dim = blk.dim;
        const size_t nreps = blk.reps.size();
        total_reps += nreps;
        for (const auto& rep : blk.reps) total_mult_sum += rep.mult;
        const size_t nbatches = (nreps + BATCH_SIZE - 1) / BATCH_SIZE;
        int G = std::min<int>(ngpus, static_cast<int>(std::max<size_t>(1, nbatches)));

        std::atomic<size_t> next_batch{0};
        std::vector<U256> gW1(G), gW2(G), gWV1(G), gWV2(G);

        auto gpu_worker = [&](int gid) {
            int dev_id = has_gpu_id ? forced_gpu_id : gid;
            CUDA_CHECK(cudaSetDevice(dev_id));
            int32_t* d_diag = nullptr;
            uint32_t *d_row_ptr = nullptr, *d_col = nullptr, *d_rep_rows = nullptr;
            I128 *d_v0r = nullptr, *d_v1r = nullptr, *d_y1r = nullptr, *d_y2r = nullptr;
            I128 *d_v0i = nullptr, *d_v1i = nullptr, *d_y1i = nullptr, *d_y2i = nullptr;
            DevU256 *d_out1 = nullptr, *d_out2 = nullptr;
            int* d_overflow = nullptr;
            const int64_t lim_hi = 1LL << (Q_bits + 2 - 64);

            size_t vec_bytes = (size_t)dim * BATCH_SIZE * sizeof(I128);
            CUDA_CHECK(cudaMalloc(&d_diag, (size_t)dim * sizeof(int32_t)));
            CUDA_CHECK(cudaMalloc(&d_row_ptr, ((size_t)dim + 1) * sizeof(uint32_t)));
            CUDA_CHECK(cudaMalloc(&d_col, std::max<size_t>(1, blk.col_packed.size()) * sizeof(uint32_t)));
            CUDA_CHECK(cudaMalloc(&d_rep_rows, BATCH_SIZE * sizeof(uint32_t)));
            CUDA_CHECK(cudaMalloc(&d_v0r, vec_bytes));
            CUDA_CHECK(cudaMalloc(&d_v1r, vec_bytes));
            CUDA_CHECK(cudaMalloc(&d_y1r, vec_bytes));
            CUDA_CHECK(cudaMalloc(&d_y2r, vec_bytes));
            if (is_cplx) {
                CUDA_CHECK(cudaMalloc(&d_v0i, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_v1i, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_y1i, vec_bytes));
                CUDA_CHECK(cudaMalloc(&d_y2i, vec_bytes));
            }
            CUDA_CHECK(cudaMalloc(&d_out1, BATCH_SIZE * sizeof(DevU256)));
            CUDA_CHECK(cudaMalloc(&d_out2, BATCH_SIZE * sizeof(DevU256)));
            CUDA_CHECK(cudaMalloc(&d_overflow, sizeof(int)));
            CUDA_CHECK(cudaMemset(d_overflow, 0, sizeof(int)));

            CUDA_CHECK(cudaMemcpy(d_diag, blk.diag.data(), (size_t)dim * sizeof(int32_t), cudaMemcpyHostToDevice));
            CUDA_CHECK(cudaMemcpy(d_row_ptr, blk.row_ptr.data(), ((size_t)dim + 1) * sizeof(uint32_t), cudaMemcpyHostToDevice));
            if (!blk.col_packed.empty())
                CUDA_CHECK(cudaMemcpy(d_col, blk.col_packed.data(), blk.col_packed.size() * sizeof(uint32_t), cudaMemcpyHostToDevice));

            uint32_t h_rep_rows[BATCH_SIZE];
            DevU256 h_out1[BATCH_SIZE], h_out2[BATCH_SIZE];
            const int threads = 256;
            const int grid = static_cast<int>(((size_t)dim * BATCH_SIZE + threads - 1) / threads);

            while (true) {
                size_t bi = next_batch.fetch_add(1);
                if (bi >= nbatches) break;
                size_t start = bi * BATCH_SIZE;
                int B_act = static_cast<int>(std::min<size_t>(BATCH_SIZE, nreps - start));
                for (int b = 0; b < B_act; ++b) h_rep_rows[b] = blk.reps[start + b].local_idx;
                CUDA_CHECK(cudaMemcpy(d_rep_rows, h_rep_rows, B_act * sizeof(uint32_t), cudaMemcpyHostToDevice));

                CUDA_CHECK(cudaMemset(d_v0r, 0, vec_bytes));
                CUDA_CHECK(cudaMemset(d_v1r, 0, vec_bytes));
                CUDA_CHECK(cudaMemset(d_y1r, 0, vec_bytes));
                CUDA_CHECK(cudaMemset(d_y2r, 0, vec_bytes));
                if (is_cplx) {
                    CUDA_CHECK(cudaMemset(d_v0i, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_v1i, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_y1i, 0, vec_bytes));
                    CUDA_CHECK(cudaMemset(d_y2i, 0, vec_bytes));
                }

                if (!is_cplx) {
                    init_real_kernel<<<1, BATCH_SIZE>>>(B_act, d_rep_rows, d_diag, d_row_ptr, d_col,
                                                        Q, S_leg, div1, lim_hi, c1[0], c2[0], c1[1], c2[1],
                                                        d_v0r, d_v1r, d_y1r, d_y2r, d_overflow);
                    for (int k = 2; k <= K; ++k) {
                        step_real_kernel<<<grid, threads>>>(dim, B_act, d_diag, d_row_ptr, d_col,
                                                            S_leg, div2, lim_hi, c1[k], c2[k],
                                                            d_v0r, d_v1r, d_y1r, d_y2r, d_overflow);
                        std::swap(d_v0r, d_v1r);
                    }
                } else {
                    init_cplx_kernel<<<1, BATCH_SIZE>>>(seam, B_act, d_rep_rows, d_diag, d_row_ptr, d_col,
                                                        Q, S_leg, div1, lim_hi, c1[0], c2[0], c1[1], c2[1],
                                                        d_v0r, d_v1r, d_v1i, d_y1r, d_y1i, d_y2r, d_y2i, d_overflow);
                    for (int k = 2; k <= K; ++k) {
                        step_cplx_kernel<<<grid, threads>>>(seam, dim, B_act, d_diag, d_row_ptr, d_col,
                                                            S_leg, div2, lim_hi, c1[k], c2[k],
                                                            d_v0r, d_v0i, d_v1r, d_v1i,
                                                            d_y1r, d_y1i, d_y2r, d_y2i, d_overflow);
                        std::swap(d_v0r, d_v1r);
                        std::swap(d_v0i, d_v1i);
                    }
                }

                int h_overflow = 0;
                CUDA_CHECK(cudaMemcpy(&h_overflow, d_overflow, sizeof(int), cudaMemcpyDeviceToHost));
                if (h_overflow != 0) {
                    std::fprintf(stderr, "FATAL: Chebyshev state exceeded 2^(Q_bits+2) — spectral window does not enclose H_int!\n");
                    std::exit(2);
                }

                reduce_norms_kernel<<<B_act, 256>>>(seam, dim, B_act, d_y1r, d_y1i, d_y2r, d_y2i, d_out1, d_out2);
                CUDA_CHECK(cudaMemcpy(h_out1, d_out1, B_act * sizeof(DevU256), cudaMemcpyDeviceToHost));
                CUDA_CHECK(cudaMemcpy(h_out2, d_out2, B_act * sizeof(DevU256), cudaMemcpyDeviceToHost));

                for (int b = 0; b < B_act; ++b) {
                    U256 n1, n2;
                    for (int w = 0; w < 4; ++w) { n1.w[w] = h_out1[b].w[w]; n2.w[w] = h_out2[b].w[w]; }
                    if (seam == 3) { n1.shr1_exact(); n2.shr1_exact(); }
                    const OrbitRep& rep = blk.reps[start + b];
                    gW1[gid].add_scaled_u256(rep.mult, n1);
                    gW2[gid].add_scaled_u256(rep.mult, n2);
                    gWV1[gid].add_scaled_u256((uint64_t)rep.mult * rep.ntrip, n1);
                    gWV2[gid].add_scaled_u256((uint64_t)rep.mult * rep.ntrip, n2);
                }
            }

            CUDA_CHECK(cudaFree(d_diag)); CUDA_CHECK(cudaFree(d_row_ptr)); CUDA_CHECK(cudaFree(d_col));
            CUDA_CHECK(cudaFree(d_rep_rows));
            CUDA_CHECK(cudaFree(d_v0r)); CUDA_CHECK(cudaFree(d_v1r));
            CUDA_CHECK(cudaFree(d_y1r)); CUDA_CHECK(cudaFree(d_y2r));
            if (is_cplx) {
                CUDA_CHECK(cudaFree(d_v0i)); CUDA_CHECK(cudaFree(d_v1i));
                CUDA_CHECK(cudaFree(d_y1i)); CUDA_CHECK(cudaFree(d_y2i));
            }
            CUDA_CHECK(cudaFree(d_out1)); CUDA_CHECK(cudaFree(d_out2));
            CUDA_CHECK(cudaFree(d_overflow));
        };

        std::vector<std::thread> threads;
        for (int g = 0; g < G; ++g) threads.emplace_back(gpu_worker, g);
        for (auto& th : threads) th.join();
        for (int g = 0; g < G; ++g) {
            W1_tot.add_u256(gW1[g]); W2_tot.add_u256(gW2[g]);
            WV1_tot.add_u256(gWV1[g]); WV2_tot.add_u256(gWV2[g]);
        }
    }

    if (total_mult_sum != total_states) {
        std::fprintf(stderr, "FATAL: total_mult_sum=%llu != 4^n=%u!\n", (unsigned long long)total_mult_sum, total_states);
        return 2;
    }
    std::printf("{\"n\":%d,\"seam\":%d,\"S_leg\":%d,\"c_v\":%d,\"c_int\":%d,\"r_half\":%d,\"Q_bits\":%d,\"K\":%d,"
                "\"compressed\":%s,\"reps\":%llu,\"dim\":%u,"
                "\"W1\":\"%s\",\"W2\":\"%s\",\"WV1\":\"%s\",\"WV2\":\"%s\"}\n",
                n, seam, S_leg, c_v, c_int, r_half, Q_bits, K,
                compress ? "true" : "false",
                (unsigned long long)total_reps, total_states,
                W1_tot.to_dec().c_str(), W2_tot.to_dec().c_str(),
                WV1_tot.to_dec().c_str(), WV2_tot.to_dec().c_str());
    return 0;
}
