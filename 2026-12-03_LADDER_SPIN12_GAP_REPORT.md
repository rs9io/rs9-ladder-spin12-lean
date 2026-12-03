# Machine-Checked Uniform Spectral Gap Certification for the 2-Leg Spin-1/2 Heisenberg Ladder across $J_\perp / J_\parallel \in [0.75, +\infty)$ and the Isotropic Dagotto–Rice Point

**Author:** Dale Richards-Smith, RS9 Systems (`rs9.com.au`, `lab@rs9.com.au`)  
**Date:** 3 December 2026  

> *Generative AI tools assisted with developing the Lean formalization, reviewing the implementation, and drafting and revising this report.*

---

## Executive Summary

We formally prove inside the pure kernel of **Lean 4.36.0** (`0 sorry`, `0 admit`, `0 native_decide`, zero custom axioms; all 14 audited exported declarations depend strictly on `[propext, Classical.choice, Quot.sound]`) that, **assuming the explicit finite-ring thermal enclosure hypothesis `(enc : LadderRayEnclosures)`** (94 positive-coupling anchor tables certified externally by our 128-bit integer C++/CUDA engines and independently cross-checked against native 60-digit Arb, dense $n=8$ Bloch diagonalization, and CPU=GPU bit-exact parity), the concrete textbook $2^{2L} \times 2^{2L}$ complex Pauli **2-leg antiferromagnetic spin-1/2 Heisenberg ladder**
$$H_{\mathrm{phys}}(L; J_\perp, J_\parallel) = J_\parallel \sum_{j=0}^{L-1}\left(\mathbf{S}_{j,1}\cdot\mathbf{S}_{j+1,1} + \mathbf{S}_{j,2}\cdot\mathbf{S}_{j+1,2}\right) + J_\perp \sum_{j=0}^{L-1} \mathbf{S}_{j,1}\cdot\mathbf{S}_{j,2}$$
has a simple lowest eigenvalue (unique finite-volume ground state) and a uniform strict finite-volume spectral gap lower bound across every periodic ring of even length $L$ in the stated domains (yielding a positive lower bound on the even-ring thermodynamic $\liminf_{L\to\infty}\Delta_L$; the exported signatures do not construct an infinite-volume GNS ground state or prove convergence of $\Delta_L$):

1. **Isotropic Dagotto–Rice Point ($J_\perp = J_\parallel = 1$, open-ladder DMRG extrapolation $\Delta \approx 0.5037$):**
   Assuming `(enc : LadderRayEnclosures)`, `isotropic_ladder_phys_spectral_gap` (and RP-gauged `isotropic_ladder_spectral_gap`) certifies that for every even $L \ge 80$, $H_{\mathrm{phys}}(L; 1, 1)$ has a unique finite-volume ground state and strict spectral gap
   $$\Delta_L(1, 1) > \frac{\log 20}{60} > 0.04992 \qquad \left(\frac{\log 20}{60} \approx 0.0499289\right).$$
2. **Unbroken Semi-Infinite Ray ($J_\parallel > 0$, $J_\perp \ge \frac{3}{4} J_\parallel$):**
   Assuming `(enc : LadderRayEnclosures)`, `ladder_semi_infinite_ray_phys_spectral_gap` (and `ladder_semi_infinite_ray_spectral_gap`) certifies that for **all** real couplings $J_\parallel > 0$, $J_\perp \ge \frac{3}{4} J_\parallel$ and every even $L \ge 480$, $H_{\mathrm{phys}}(L; J_\perp, J_\parallel)$ has a unique finite-volume ground state and strict spectral gap
   $$\Delta_L(J_\perp, J_\parallel) > \frac{\log 20}{336}\, J_\parallel > 0.00891\, J_\parallel \qquad \left(\frac{\log 20}{336} \approx 0.0089159\right).$$
   This covers the entire unbroken semi-infinite ray $J_\perp / J_\parallel \in [0.75, +\infty)$ via 24 closed chords (48 half-chords across Sub-bands A, B1, and B2) stitched continuously across $J_\perp / J_\parallel = 1$ and across the exact positive-homogeneity join $J_\perp / J_\parallel = 2 \iff J_\parallel / J_\perp = 1/2$ (no leg–rung exchange symmetry is assumed).
3. **Unconditional Decoupled Rung-Singlet Limit ($J_\parallel = 0$, $J_\perp > 0$):**
   `decoupled_ladder_phys_exact_gap` (and `decoupled_ladder_exact_gap`) proves **unconditionally** (with **zero** thermal-enclosure hypothesis) that for all $J_\perp > 0$ and every even $L \ge 4$, $H_{\mathrm{phys}}(L; J_\perp, 0)$ has a unique finite-volume ground state and satisfies the sharp lower bound $\Delta_L(J_\perp, 0) \ge J_\perp$ (physically attained by any one-triplet state in the explicit diagonal rung spectrum proved inside `LadderHamiltonian.lean`; the exported theorem statement exposes ground-state uniqueness and the lower bound $\ge J_\perp$).

---

## Why It Matters & Prior Art

In the early 1990s, antiferromagnetic spin-1/2 ladders emerged as a paradigmatic quantum many-body phenomenon: unlike a single gapless spin-1/2 Heisenberg chain, two coupled antiferromagnetic chains open a robust spin gap smoothly connected to the decoupled rung-dimer phase. Specifically, **Dagotto, Riera, and Scalapino (1992)** (*Phys. Rev. B* **45**, 5744) provided early finite-cluster evidence for the two-leg spin gap; **White, Noack, and Scalapino (1994)** ([cond-mat/9403042](https://arxiv.org/abs/cond-mat/9403042)) obtained the open-ladder DMRG extrapolation $\Delta \approx 0.5037 J$ at the isotropic point $J_\perp = J_\parallel = J$; and **Dagotto and Rice (1996)** ([cond-mat/9509181](https://arxiv.org/abs/cond-mat/9509181)) synthesized the even–odd ladder physics and experimental realizations in cuprate materials such as $\mathrm{SrCu_2O_3}$.

On the rigorous mathematical side, **Yarotsky (2006)** ([math-ph/0412040](https://arxiv.org/abs/math-ph/0412040)) established perturbative ground-state gap stability for weak perturbations of gapped product systems (covering the strong-rung regime $J_\perp / J_\parallel \gg 1$), and **Lu (November 2026)** ([arXiv:2611.11049](https://arxiv.org/abs/2611.11049), Table I) gave a nonperturbative reflection-positive purity-bootstrap certificate for the same 2-leg spin-1/2 ladder at $J_\perp / J_\parallel = 4$ (with $J_\parallel = 1$), certifying $\Delta_L \ge 1.1024$ for every even $L \ge 4$; Lu's companion [CertifiedGaps leaderboard](https://sirui-lu.com/CertifiedGaps/leaderboard.html#two-leg-spin-12-heisenberg-ladder) additionally lists four further strong-rung points and narrow intervals around three points.

The novelty of the present work is a **machine-checked continuous certified ray** in Lean 4 covering the unbroken semi-infinite interval $J_\perp / J_\parallel \in [0.75, +\infty)$ — bridging continuously from $+\infty$ past the strong-rung regime, reaching and crossing the **isotropic Dagotto–Rice point ($J_\perp / J_\parallel = 1$)**, and descending to $J_\perp / J_\parallel = 0.75$ — while verifying all variational MPS trial-state bounds, symmetry reductions, polynomial filters, log-convexity envelopes, and chord stitching strictly inside Lean 4's trusted kernel.

---

## Explicit Honest Trust Boundary

We separate what is proved **unconditionally inside Lean 4's trusted kernel** from the **explicit finite-ring numerical enclosure hypothesis** with zero hidden axioms:

### 1. Proved Unconditionally Inside the Lean 4.36.0 Kernel (`[propext, Classical.choice, Quot.sound]`)
- **Concrete textbook Pauli ladder & global unitary equivalence (`LadderHamiltonian.lean`):**
  Constructs $H_{\mathrm{phys}}(L; J_\perp, J_\parallel)$ directly on `LadderPhysCfg L := Fin L → Fin 2 × Fin 2` ($2^{2L}$-dimensional Hilbert space) from explicit $2\times 2$ Pauli spin-1/2 operators $\sigma_x/2, \sigma_y/2, \sigma_z/2$, proves Hermiticity on even rings (`H_ladder_phys_isHermitian_even`), proves the exact global tensor-product unitary equivalence `H_ladder_phys_even_unitary_RP` to the real symmetric reflection-positive 4-state ladder `H_RP_ladder L _ Jp Jl rotI` via local singlet–triplet Cartesian basis rotation + odd-rung leg-exchange gauging (including explicit periodic wraparound check), proves exact characteristic-polynomial equality `H_ladder_phys_charpoly_eq_RP`, and transports unique ground state + spectral gap directly onto the eigenvalues of $H_{\mathrm{phys}}$ (`phys_eigenvalues_multiset_eq`, `transport_gap_lt`, `transport_gap_le`).
- **Decoupled limit ($J_\parallel = 0$) sharp lower bound & exact $\lambda = 0$ thermal boxes (`LadderHamiltonian.lean`, `LadderAnchorData.lean`):**
  Proves `decoupled_ladder_exact_gap`, `decoupled_ladder_phys_exact_gap`, closed-form thermal trace `Z_ladder_Jl_zero`, zero-insertion identity `Z_H_leg_Jl_zero`, and unconditional in-kernel rational Taylor containment (`lam0_A1_b7_enclosed`, `lam0_A1_b11_enclosed`) for the 2 decoupled ($\lambda = 0$) anchor tables using `Real.exp_bound` and `Real.exp_nat_mul`.
- **Direct log-convexity envelopes & positive scale covariance (`LadderConvexEnv.lean`):**
  Proves exact upper secant chord and lower tangent envelopes for $\log Z$ and $Z$ in both Sub-band A (varying $J_\parallel = \lambda$, $J_\perp = 1$, signed leg insertion) and Sub-band B (varying $J_\perp$, $J_\parallel = 1$, rung shift correction $a_1 - 3/4$), plus `hermitian_gap_smul_pos` for positive coupling rescaling $(J_\perp, J_\parallel) \mapsto (c J_\perp, c J_\parallel)$.
- **Chiral octahedral $O \subset SO(3)$ 4-sector reflection-positive transfer representation (`LadderOctahedralTransfer.lean`):**
  Proves `ladder_O_four_sector_moments`, representing the 4 octahedral-seam thermal traces (`rotI, rotZ, rotF, rot6_2`) as exact $\ell^4$-summable transfer-operator moment sums across 4 symmetry sectors with recombined multiplicities $(1, 4, 5, 3)$.
- **Pure-kernel affine interval polynomial filter & purity bootstrap (`LadderIntervalFilter.lean`):**
  Zero-transcendental Boolean checker `checkLadderSubChord` (degree-6, 8, and 10 sum-of-squares polynomial filters across 16 rays per half-chord + coprime two-temperature transfer + inductive upward-rounded bootstrap chain) and soundness theorem `ladder_subchord_gap_of_var`.
- **Pure-kernel PSD 2-site reflection-positive integer MPS verifier & RP downward variational transfer (`LadderPSDMPS.lean`, `LadderPSDMPSCheck.lean`, `MPSCerts/Chord_00..23.lean`):**
  Proves `RP_downward_var` (reflection-positivity subadditivity $Z(2kn) \le Z(2n)^k$ transfers any tail variational Rayleigh bound $\forall m \ge m_0$ down to **every** even ring length $2n \ge 4$ without inflating $L_{\min}$ or $k_{\mathrm{mult}}$) and proves soundness (`psd_mps_chord_var`) of the pure-kernel checker `checkPSDMPSChordCert` verifying $U(1) \rtimes \mathbb{Z}_2$ tensor symmetry (charge conservation and signed $M \mapsto -M$ involution), exact $(\Delta M, \Sigma)$ orbit partitions, $O(\chi^3)$ Frobenius operator bounds, integer Cholesky + Gershgorin PSD spectral caps on `0+`, `0-`, and all $\Delta M > 0$ blocks, and endpoint Davis–Kahan + trace-tail Rayleigh inequalities across all 24 chords (`decide +kernel`, zero external variational oracles).
- **Complete 24-chord closed stitching (`Chords/Chord_00..23.lean`, `LadderRayCertificate.lean`):**
  All 48 half-chord `checkLadderSubChord` certificates checked via `decide +kernel` and stitched continuously across $[0, 1/2]$ (Sub-band A, $J_\perp = 1$), $[1, 2]$ (Sub-band B1, $J_\parallel = 1$), and $[3/4, 1]$ (Sub-band B2, $J_\parallel = 1$) via positive coupling homogeneity across the exact join $1 / (1/2) = 2$.

### 2. Explicit Conditional Premise (`structure LadderRayEnclosures : Prop`)
The positive-coupling theorems take `(enc : LadderRayEnclosures)` explicitly in their signatures. `LadderRayEnclosures` bundles **94** finite-ring ($n \in \{4\dots n_{\max}\}$, $n_{\max} \in \{6, 8, 10\}$) positive-coupling `AnchorEnclosed` propositions enclosing the thermal trace $Z$ and first-order derivative insertion $W$ ($Z_{H_{\mathrm{leg}}}$ on Sub-band A; $Z_{V_{\mathrm{trip}}}$ on Sub-band B) across the 4 octahedral seams at each anchor and two inverse temperatures $(b_1, b_2)$. (The 2 $\lambda = 0$ anchor tables are **excluded** from `LadderRayEnclosures` and proved unconditionally in-kernel.)

These 94 positive-coupling tables (backed by **752** raw JSON enclosures across all 24 chords: `96` CPU Sub-band A, `320` CPU Sub-band B1, `336` GPU Sub-band B2) are externally certified by our exact 128-bit integer Chebyshev trace engines (`scripts/chebyshev_ladder_cpu.cpp` and `scripts/chebyshev_ladder_cuda.cu`) and audited by `scripts/22_verify_production_enclosures_and_manifest.py` (saved in `data/phase2c_enclosure_verification.json`) and `scripts/25_verify_provenance_and_bindings.py`:
- **752 / 752 SHA-256 digest & arithmetic-guard integrity:** Every raw JSON file matches its recorded SHA-256 inventory (`results/raw_cpu/sha256_manifest.json` and `results/raw_gpu/sha256_manifest.json`) with `Q_bits <= 92`, `dim = 4^n`, and `compressed = true`. (Raw JSON files do not emit an `overflow` key; the CUDA engine enforces a runtime recurrence-overflow abort guard at `scripts/chebyshev_ladder_cuda.cu:831`, while the CPU engine uses fixed-width 128-bit integer arithmetic backed by exact bit-budget bounds in `scripts/15_phase1_bitbudget_and_cost.py`.)
- **20 / 20 bit-exact CPU vs. CUDA parity at $J_\perp = 1$ ($n = 4\dots 8$, all 4 seams):** `0` diffs across all 128-bit integer accumulators (`W1, W2, WV1, WV2`) and window/coefficient parameters (`S_leg, c_v, c_int, r_half, Q_bits, K`).
- **128 / 128 native 60-digit Arb (`python-flint`) ball containments (256 reference balls):** Every sampled $n \in \{4, 5\}$ production enclosure across Sub-bands A, B1, and B2 strictly satisfies native `flint.arb.contains(...)` (zero binary64 truncation) for both $Z$ and its derivative insertion $W$ (`sampled max_rad_Z = 4.170e-12`, `sampled max_rad_W = 1.668e-11`; full 24-chord production max radii across all $n \le 10$ are `max_rad_Z = 2.483e-9` and `max_rad_W = 2.483e-8`).
- **40 / 40 dense Bloch exact-diagonalization checks at $n = 8$ (65,536 levels):** Independent dense diagonalization across 5 anchors spanning B1 and B2 (`max |Z_diff| = 5.480e-13`, `max |WV_diff| = 1.670e-12`). For the larger $n \in \{9, 10\}$ GPU accumulations in Sub-band B2, external verification covers SHA-256 inventories, coefficient recomputation, spectral-window verification, exact box reconstruction, and the $n = 4\dots 8$ CPU=GPU bit-exact parity check.
- **End-to-end provenance, shift binding, and zero-drift Lean emission:** `scripts/25_verify_provenance_and_bindings.py` and `scripts/24_emit_lean_ray_certificate.py --check` independently verify `752/752` SHA-256 hashes, `20/20` CPU=GPU parity, `1,920/1,920` raw-to-manifest box reconstructions (binding exact `a0` and `a1` shift intercepts with 2/2 negative `a0`-tamper rejections), `24/24` MPS certificate alignments, and `51/51` byte-exact emitted Lean files.

---

## Headline Exported Lean 4 Theorems

All 5 headline theorems are exported from `LadderSpin12.LadderRayCertificate` (and re-exported by root `LadderSpin12`) and signature-checked against their imported definitions in `lean/scripts/replay_root.lean`:

| Theorem | Operator | Coupling Domain | Even Ring Lengths | Certified Gap Lower Bound | Premises |
|---|---|---|---|---|---|
| `isotropic_ladder_spectral_gap` | `H_RP_ladder` | $J_\perp = 1, J_\parallel = 1$ | $L \ge 80$ | $> \frac{\log 20}{60} > 0.04992$ | `LadderRayEnclosures` |
| `isotropic_ladder_phys_spectral_gap` | `H_ladder_phys` ($2^{2L}\times 2^{2L}$) | $J_\perp = 1, J_\parallel = 1$ | $L \ge 80$ | $> \frac{\log 20}{60} > 0.04992$ | `LadderRayEnclosures` |
| `ladder_semi_infinite_ray_spectral_gap` | `H_RP_ladder` | $J_\parallel > 0, J_\perp \ge \frac{3}{4} J_\parallel$ | $L \ge 480$ | $> \frac{\log 20}{336} J_\parallel > 0.00891 J_\parallel$ | `LadderRayEnclosures` |
| `ladder_semi_infinite_ray_phys_spectral_gap` | `H_ladder_phys` ($2^{2L}\times 2^{2L}$) | $J_\parallel > 0, J_\perp \ge \frac{3}{4} J_\parallel$ | $L \ge 480$ | $> \frac{\log 20}{336} J_\parallel > 0.00891 J_\parallel$ | `LadderRayEnclosures` |
| `decoupled_ladder_phys_exact_gap` | `H_ladder_phys` ($2^{2L}\times 2^{2L}$) | $J_\parallel = 0, J_\perp > 0$ | $L \ge 4$ | $\ge J_\perp$ (sharp lower bound) | **Unconditional (none)** |

---

## Complete 24-Chord Certificate Coverage Table

All decimal gap-floor entries below are **truncated downward** to 5 decimal places so every printed decimal is a strict lower bound on $\frac{\log 20}{b_{\mathrm{fin}}}$ (in units of $J_\perp = 1$ on Sub-band A and $J_\parallel = 1$ on Sub-bands B1/B2):

| # | Chord | Subband | Interval | $n_{\max}$ | $(b_1, b_2)$ | MPS $\chi$ | $L_{\min}$ | $b_{\mathrm{fin}}$ | Decimal lower bound (rounded down) |
|---:|:---|:---:|:---|---:|:---:|---:|---:|---:|---:|
| 00 | `A1` | A | $\lambda \in [0, 1/16]$ | 6 | `(7, 11)` | 4 | 48 | 44 | `0.06808` |
| 01 | `A2` | A | $\lambda \in [1/16, 1/8]$ | 6 | `(7, 11)` | 4 | 48 | 44 | `0.06808` |
| 02 | `A3` | A | $\lambda \in [1/8, 3/16]$ | 6 | `(7, 11)` | 4 | 48 | 44 | `0.06808` |
| 03 | `A4` | A | $\lambda \in [3/16, 1/4]$ | 6 | `(7, 11)` | 4 | 48 | 44 | `0.06808` |
| 04 | `A5` | A | $\lambda \in [1/4, 5/16]$ | 6 | `(7, 11)` | 4 | 96 | 88 | `0.03404` |
| 05 | `A6` | A | $\lambda \in [5/16, 3/8]$ | 6 | `(7, 11)` | 4 | 96 | 88 | `0.03404` |
| 06 | `A7` | A | $\lambda \in [3/8, 7/16]$ | 6 | `(7, 11)` | 8 | 96 | 88 | `0.03404` |
| 07 | `A8` | A | $\lambda \in [7/16, 1/2]$ | 6 | `(7, 11)` | 12 | 96 | 88 | `0.03404` |
| 08 | `B1_1` | B1 | $J_\perp \in [1, 21/20]$ | 8 | `(9, 15)` | 16 | 256 | 240 | `0.01248` |
| 09 | `B1_2` | B1 | $J_\perp \in [21/20, 11/10]$ | 8 | `(8, 14)` | 16 | 128 | 112 | `0.02674` |
| 10 | `B1_3` | B1 | $J_\perp \in [11/10, 6/5]$ | 8 | `(8, 13)` | 16 | 256 | 208 | `0.01440` |
| 11 | `B1_4` | B1 | $J_\perp \in [6/5, 13/10]$ | 8 | `(7, 12)` | 16 | 64 | 48 | `0.06241` |
| 12 | `B1_5` | B1 | $J_\perp \in [13/10, 29/20]$ | 8 | `(7, 11)` | 16 | 256 | 176 | `0.01702` |
| 13 | `B1_6` | B1 | $J_\perp \in [29/20, 8/5]$ | 8 | `(6, 10)` | 16 | 64 | 40 | `0.07489` |
| 14 | `B1_7` | B1 | $J_\perp \in [8/5, 9/5]$ | 8 | `(5, 9)` | 16 | 128 | 72 | `0.04160` |
| 15 | `B1_8` | B1 | $J_\perp \in [9/5, 2]$ | 8 | `(5, 8)` | 16 | 64 | 32 | `0.09361` |
| 16 | `B2_1` | B2 | $J_\perp \in [3/4, 31/40]$ | 10 | `(13, 21)` | 16 | 480 | 336 | `0.00891` |
| 17 | `B2_2` | B2 | $J_\perp \in [31/40, 4/5]$ | 10 | `(12, 19)` | 16 | 240 | 152 | `0.01970` |
| 18 | `B2_3` | B2 | $J_\perp \in [4/5, 33/40]$ | 10 | `(12, 19)` | 16 | 240 | 152 | `0.01970` |
| 19 | `B2_4` | B2 | $J_\perp \in [33/40, 17/20]$ | 10 | `(11, 18)` | 16 | 160 | 144 | `0.02080` |
| 20 | `B2_5` | B2 | $J_\perp \in [17/20, 7/8]$ | 10 | `(11, 18)` | 16 | 160 | 144 | `0.02080` |
| 21 | `B2_6` | B2 | $J_\perp \in [7/8, 9/10]$ | 10 | `(11, 18)` | 16 | 80 | 72 | `0.04160` |
| 22 | `B2_7` | B2 | $J_\perp \in [9/10, 19/20]$ | 10 | `(9, 15)` | 16 | 320 | 240 | `0.01248` |
| 23 | `B2_8` | B2 | $J_\perp \in [19/20, 1]$ | 10 | `(9, 15)` | 16 | 80 | 60 | `0.04992` |

---

## Compute Budget & GPU Billing Accounting

- **Sub-bands A (`96` enclosures, $n = 4\dots 6$) & B1 (`320` enclosures, $n = 4\dots 8$):** Computed locally on Apple Silicon CPU (`$0.00 USD`).
- **Sub-band B2 (`336` enclosures, $n = 4\dots 10$):** Computed on Vast.ai `4× RTX 4090` (instance `63736294`, `$1.66/hr`, `1,392.64 s` wall time, `4/4` GPU bit-exact parity gate passed, `336/336` raw JSONs synced locally, instance immediately destroyed and verified absent; full billing receipt in [results/vast_billing_receipt.json](results/vast_billing_receipt.json)):
  - Estimated production instance cost (runtime $\times$ hourly rate): **`$0.6422 USD`**
  - Estimated prior aborted boot cost: **`$0.0541 USD`**
  - **Estimated cumulative task GPU spend: `$0.6963 USD`** (`4.64%` of the `$15.00` cap; total Vast account balance moved by `$3.5782 USD` over the same window due to concurrent pre-existing instances on the shared account).

---

## Mechanical Verification & Reproducibility

All 8 verification gates are scripted end-to-end in [verify_all.sh](verify_all.sh) and run under read-only temporary directory isolation (`TMPDIR=/nonexistent_ro_dir bash verify_all.sh`):

1. **Pure-stdlib exact-$\mathbb{Q}$ production manifest replay:** `python3 scripts/19_replay_manifest_exact_q.py data/production_24chord_manifest.json` (`24/24` chords, `48/48` sub-chords, `768/768` rays, closed coverage $[3/4, +\infty)$, exact $1/(1/2)=2$ join, plus negative mutation tests).
2. **Pure-stdlib provenance, SHA-256, shift-binding, and MPS-alignment verifier:** `python3 scripts/25_verify_provenance_and_bindings.py` (`752/752` raw SHA-256 digests, `20/20` live CPU=GPU bit-exact parity, `1,920/1,920` raw-to-manifest box reconstructions binding exact `a0`/`a1` shift intercepts with `2/2` negative `a0`-tamper rejections, and `24/24` MPS certificate alignments).
3. **Zero-transcription-drift Lean emitter check:** `python3 scripts/24_emit_lean_ray_certificate.py --check` (`51/51` emitted Lean files verified byte-for-byte against `data/production_24chord_manifest.json` and `data/production_24_mps_certs.json`).
4. **Lean 4.36.0 build cache check:** `lake build --no-build` (`6962/6962` jobs up-to-date, `0` errors across `12,557` lines of core proof modules + `48` parallel MPS/chord certificate modules).
5. **Axiom footprint audit (14 named declarations):** `lake env lean scripts/audit_axioms.lean` (`14/14` audited declarations strictly $\subseteq \{\texttt{propext}, \texttt{Classical.choice}, \texttt{Quot.sound}\}$).
6. **Root signature replay:** `lake env lean scripts/replay_root.lean` (`5/5` headline theorems checked verbatim against fresh explicit type signatures over the imported Hamiltonian and enclosure definitions).
7. **Independent fresh kernel check:** `lake env leanchecker --fresh LadderSpin12` (observed `exit 0` in `2,271 s` [`37m 51s`] at `nice -n 15`; full 8-gate `verify_all.sh` observed `exit 0` in `2,279.54 s` real / `1,943.24 s` user / `37.76 s` sys under `TMPDIR=/nonexistent_ro_dir`, verifying the complete transitive kernel environment independently of the Lean elaborator).
8. **Zero forbidden proof-bypass constructs:** `0` occurrences of `sorry`, `admit`, `native_decide`, or `axiom` declarations across all 56 `.lean` files in `lean/LadderSpin12/`.

---

## Endgame & Cross-Pollination

- **Concrete Endgame:** Publishable formal-verification and mathematical-physics paper + reproducible Zenodo/GitHub artifact establishing the first machine-checked uniform spectral gap proof for the 2-leg spin-1/2 Heisenberg ladder across the unbroken semi-infinite ray $J_\perp / J_\parallel \in [0.75, +\infty)$ including the isotropic Dagotto–Rice point ($J_\perp = J_\parallel = 1$).
- **Cross-Pollination & Downstream Reuse:**
  1. **`RP_downward_var` (`LadderPSDMPSCheck.lean`):** Reflection-positivity subadditivity ($Z(2kn) \le Z(2n)^k$) eliminates the coupling between MPS convergence length $m_0$ and purity-bootstrap seed size $2n_0 = 2 k_{\mathrm{mult}} n_{\max}$. This directly upgrades future spin-1 Haldane formalizations (`haldane-purity-lean`, `rs9-haldane-crescendo-c2-macro`) by decoupling variational trial length from bootstrap length without inflating $L_{\min}$.
  2. **Pure-kernel exact-integer PSD 2-site RP MPS verifier (`LadderPSDMPS.lean` / `LadderPSDMPSCheck.lean`):** Generalizes the 1-site MPS checker to staggered/reflection-positive 2-site MPS states with $U(1) \rtimes \mathbb{Z}_2$ symmetry and exact integer block-Cholesky + Gershgorin certificates — reusable directly on spin-1/2 ladders, dimerized chains, and multi-leg spin strips.
  3. **Exact Pauli-to-RP unitary spectral bridge (`LadderHamiltonian.lean` + `LadderRayCertificate.lean`):** Template for transporting real symmetric RP-gauged gap proofs directly onto concrete textbook $2^{2L}\times 2^{2L}$ complex Pauli Hamiltonians with exact eigenvalue multiplicity preservation.
