# Phase 1 Technical Design (v3): Conditional Pure-Kernel Lean 4.36.0 Spectral Gap Certification (from Finite-Ring Thermal Enclosures) for the 2-Leg Spin-1/2 Heisenberg Ladder on $J_\perp / J_\parallel \in [0.75, +\infty)$

**Author:** Dale Richards-Smith, RS9 Systems (`rs9.com.au`, `lab@rs9.com.au`)  
**Date:** 3 December 2026  
**Tracking:** `RS9-1487` (`P-RS9-15`)  
**Phase 1 GPU Spend:** `$0.00` (all Phase 1 preflight verification executed locally on CPU prior to Phase 2 production)

---

## 1. Primary-Source Prior Art, Novelty Target, & Explicit Trust Boundary

Primary sources verified directly before any GPU expenditure:
1. **Sirui Lu (Nov 2026), *Bridging Gaps with Tensor Networks: From the Haldane Gap and Beyond*, `arXiv:2611.11049`:**
   - Establishes bond reflection positivity for the 2-leg spin-1/2 Heisenberg ladder (Table S4: checkerboard $u_y$ spin rotations on the 2-spin rung cell, $F = I$).
   - Tables I and S4–S6 explicitly certify the single strong-rung coupling ratio $J_\perp / J_\parallel = 4$ (seed $(n_0, \beta_0) = (4, 2)$, numerical gap $\approx 3.138$, certified uniform gap $\Delta_L \ge 1.1024$ for all even $L \ge 4$). (By continuity of strict finite-seed inequalities, that seed also implies an unquantified neighborhood around $4$.)
   - The finite ladder seed comes from floating-point ED **certified a posteriori** by residual, orthogonality, and interval bounds; Lean accepts the resulting scalar purity bounds `(p0, q0)` as hypotheses, with no Lean-kernel MPS check for the ladder (whereas the same paper does kernel-check MPS contractions for the spin-1 chain).
2. **Tarun Grover (Nov 2026), `arXiv:2611.07400`:**
   - Extends purity-bootstrap methods across dimensions, fermions, and PEPS (with concrete finite examples for Ising, toric code, fermionic SMG, and Jian–Zaletel spin-1 PEPS).
   - **Closest methodological precedent for continuous-band chords:** Section III.1 certifies a continuous strong-rung band $0 \le J / J_\perp \le 1/10$ for the **2D square-lattice bilayer**, and Appendix E (§§E.1–E.2) uses a real rung transfer operator, log-convexity of the partition function, and **a single fixed trial state evaluated at both chord endpoints**. Contains neither a 1D 2-leg ladder theorem nor a Lean 4 formalization.
3. **Hal Tasaki (Oct/Nov 2026), `arXiv:2610.34330v2`:**
   - For the spin-1 Heisenberg and $J$–$D$ chains (Theorems 2.1–2.4 & Appendix A), proves translation-invariant ground-state uniqueness, a local gap, and a uniform periodic spectral gap on an explicit continuous interval $|D| \le 5 \times 10^{-9}$, along with boundary results. Relevant continuous-parameter prior art; does not treat 2-leg spin-1/2 ladders.
4. **Classical literature:**
   - White, Noack, and Scalapino (`cond-mat/9403042`, *PRL* 73, 886 (1994)): DMRG extrapolation gives open-ladder singlet–triplet gap $\Delta = 0.5037 J$ and correlation length $\xi = 3.19(1)$ rungs at $J_\perp = J_\parallel = J$.
   - Dagotto and Rice (`cond-mat/9509181`, *Science* 271, 618 (1996)): review quoting $\Delta \approx 0.504 J$.
   - Yarotsky (`math-ph/0412040`): rigorous perturbation/stability near the decoupled rung-singlet product ($J_\parallel / J_\perp \ll 1$); strong-coupling series (`cond-mat/9408023`) and weak-coupling continuum analyses (`cond-mat/9508047`) also predate this work.

### Explicit Theorem Signature & Honest Trust Boundary (Matching `HaldaneN14Oct` & `HaldaneMacroBand`)
We target a **conditional pure-kernel Lean 4.36.0** (`zero sorry`, `zero native_decide`, strictly `[propext, Classical.choice, Quot.sound]`, `leanchecker --fresh` exit `0`) spectral-gap theorem for the concrete periodic 2-leg spin-1/2 Heisenberg ladder (`Fin L → Fin 2 × Fin 2`), certifying **both** the famous isotropic Dagotto–Rice point $J_\perp = J_\parallel = 1$ **and** the unbroken semi-infinite ray $J_\perp / J_\parallel \in [0.75, +\infty)$ (plus the exact decoupled limit $J_\parallel = 0, J_\perp > 0$). No matching theorem appears in the reviewed literature.

> **Honest Trust Boundary (Explicitly Conditional on Finite-Ring `AnchorEnclosed`):**
> - **Phase 2 Lean 4.36.0 theorem signature:** `(enc : LadderRayEnclosures) → (uniform spectral gap on [0.75, +∞) and isotropic point 1)` — matching `HaldaneN14Oct.N14OctCertificate` and `HaldaneMacroBand.D4IntervalFilter` exactly.
> - **To be proved 100% inside Lean's kernel in Phase 2 (`lean/` is currently empty in Phase 1; zero external variational MPS, symmetry, convexity, filter, or scale-stitching oracles):**
>   1. Concrete $2^{2L} \times 2^{2L}$ Pauli spin-1/2 ladder Hamiltonian, exact spherical/Cartesian basis & even-ring RP unitary equivalences (`LadderHamiltonian.lean`),
>   2. Unconditional in-kernel proof of the decoupled $\lambda = 0$ product trace $Z(n, g; 0) = e^{-bn(a-3/4)}(1 + 3 e^{-b})^n$ and zero-insertion identity $W_{H_{\mathrm{leg}}}(n, g; 0) = 0$,
>   3. Exact 4-state octahedral `O`-group 4-sector simultaneous transfer compactness (`LadderOctahedralTransfer.lean`),
>   4. Exact Direct-Convexity chord & lower-tangent inequalities (`LadderConvexEnv.lean`),
>   5. Exact rational degree-$n_{\max}$ affine polynomial filters, two-temperature transfer, and purity-bootstrap recurrences (`LadderIntervalFilter.lean`),
>   6. Exact **100% PSD 2-site reflection-positive integer variational MPS witnesses** for all 24 chords and all even $L \ge L_0$ (`LadderPSDMPS.lean` + `LadderMPSCerts/`), and
>   7. Exact scale-covariance stitching at $J_\perp / J_\parallel = 2 \iff \lambda = 1/2$ (`LadderRayCertificate.lean`).
> - **Explicit External Premise (`AnchorEnclosed` for positive coupling $\lambda > 0$, $n \in \{4\dots 10\}$):** Because $4^{10}$-dimensional matrix exponentials cannot execute inside Lean's kernel, the positive-coupling finite-ring signed trace & insertion boxes `(zLo ≤ Z ≤ zHi, wLo ≤ W ≤ wHi)` are explicit arguments to the Lean theorem (NOT derived inside Lean's kernel). They are produced externally by our deterministic 128-bit integer C++/CUDA Chebyshev engines (`scripts/chebyshev_ladder_{cpu.cpp, cuda.cu}`) and independently verified via:
>   1. exact fraction-free Bareiss/$LDL^T$ integer open-chain Anderson-tiling spectral bounds,
>   2. 100% outward-rounded `flint.arb` Cauchy–Schwarz reconstruction and strict interval containment on $n = 4, 5$ across all 4 seams, both insertions, and both compressed & uncompressed modes,
>   3. independent zero-shared-code full-spectrum dense Bloch diagonalization on $n = 8$ (`65,536` exact levels across all 4 seams), and
>   4. mandatory bounded remote bit-for-bit CPU vs CUDA parity on **every individual GPU** (`--gpu-id 0..3`) for identical execution modes before any production GPU run.

---

## 2. Exact Physical Hamiltonian, Reflection Positivity, and Octahedral Reduction

### 2.1 Concrete Textbook Physical Hilbert Space (`Fin L → Fin 2 × Fin 2`)
For any periodic ring length $L \ge 3$ and real couplings $J_\perp, J_\parallel$, the concrete $2^{2L} \times 2^{2L}$ physical 2-leg spin-1/2 Heisenberg ladder Hamiltonian is
$$H_{\mathrm{ladder}}(L, J_\perp, J_\parallel) = J_\parallel \sum_{j=0}^{L-1} \big(\mathbf{S}_{j,1}\cdot\mathbf{S}_{j+1,1} + \mathbf{S}_{j,2}\cdot\mathbf{S}_{j+1,2}\big) + J_\perp \sum_{j=0}^{L-1} \mathbf{S}_{j,1}\cdot\mathbf{S}_{j,2},$$
with $\mathbf{S}_{j,\ell} = \frac{1}{2}\boldsymbol{\sigma}_{j,\ell}$ ($\ell \in \{1, 2\}$) and $j + 1 \pmod L$.

### 2.2 Basis Maps, Odd-Rung RP Gauging, & Exact Integer $S^z$ Bond Operator
- **Spherical singlet–triplet basis (`Fin 4`: `{0: |s>, 1: |t+>, 2: |t0>, 3: |t->}`):** The change-of-basis matrix $U_{\mathrm{st}} : \mathbb{R}^{2\times 2} \to \mathbb{R}^4$ is **100% real orthogonal**:
  $$|s\rangle = \frac{|\uparrow\downarrow\rangle - |\downarrow\uparrow\rangle}{\sqrt{2}}, \quad |t_+\rangle = |\uparrow\uparrow\rangle, \quad |t_0\rangle = \frac{|\uparrow\downarrow\rangle + |\downarrow\uparrow\rangle}{\sqrt{2}}, \quad |t_-\rangle = |\downarrow\downarrow\rangle.$$
- **Cartesian singlet–triplet basis (`{|s>, |t_x>, |t_y>, |t_z>}`):** Obtained from $\{|\uparrow\uparrow\rangle, \dots\}$ by a **complex unitary** ($|t_y\rangle = i(|\uparrow\uparrow\rangle + |\downarrow\downarrow\rangle)/\sqrt{2}$, $|t_x\rangle = (-|\uparrow\uparrow\rangle + |\downarrow\downarrow\rangle)/\sqrt{2}$, $|t_z\rangle = |t_0\rangle$).
- **Physical bond vs RP-gauged bond:** With $\mathbf{S} = \mathbf{S}_1 + \mathbf{S}_2$ and $\mathbf{D} = \mathbf{S}_1 - \mathbf{S}_2$,
  $$h_{\mathrm{phys}} = \frac{1}{2}\big(\mathbf{S}\otimes\mathbf{S} + \mathbf{D}\otimes\mathbf{D}\big), \qquad V_{\mathrm{rung}} = \mathbf{S}_1\cdot\mathbf{S}_2 = P_{\mathrm{trip}} - \frac{3}{4} I = \operatorname{diag}\!\Big(-\frac{3}{4}, \frac{1}{4}, \frac{1}{4}, \frac{1}{4}\Big).$$
  Leg swap $P_{\mathrm{leg}} = \operatorname{diag}(-1, +1, +1, +1)$ fixes $\mathbf{S}$ and $V_{\mathrm{rung}}$ and negates $\mathbf{D}$. Conjugating every odd rung by $P_{\mathrm{leg}}$ ($U_{\mathrm{alt}} = \bigotimes_{j \text{ odd}} P_{\mathrm{leg}, j}$) yields the **uniform RP-gauged bond** on **every even ring $L = 2m \ge 4$** (where every bond, including the closing bond, meets exactly one odd rung):
  $$-h_{\mathrm{RP}} = \frac{1}{2}\sum_{\alpha=1}^{3} G^\alpha \otimes G^\alpha + \frac{1}{2}\sum_{\alpha=1}^{3} D^\alpha \otimes D^\alpha, \qquad G^\alpha = i S^\alpha, \quad F = I \quad (J_\parallel \ge 0).$$
  On odd rings $n$, the thermal traces $Z(n, g)$ use this uniform RP Hamiltonian $H_{\mathrm{RP}}(n, g)$ directly as required by the transfer-operator representation.
- **Exact integer $S^z$-basis bond matrix (`2 * h_RP` entries strictly in `{-1, 0, +1}`):**
  With normalized $0/\pm 1$ ladder operators $\tilde{S}^\pm = S^\pm / \sqrt{2}$ and $\tilde{D}^\pm = D^\pm / \sqrt{2}$,
  $$h_{\mathrm{RP}}^{S^z} = \frac{1}{2}\big(S^z \otimes S^z + \tilde{S}^+ \otimes \tilde{S}^- + \tilde{S}^- \otimes \tilde{S}^+\big) - \frac{1}{2}\big(D^z \otimes D^z + \tilde{D}^+ \otimes \tilde{D}^- + \tilde{D}^- \otimes \tilde{D}^+\big),$$
  with eigenvalues strictly $\{-3/2\;(\times 1), -1/2\;(\times 6), +1/2\;(\times 9)\}$, exact max off-diagonal hops `= 3` per bond (`3*n` on the all-singlet row!) and exact max row $L_1$ norm `= 3` per bond (`3*n` total, verified directly in `scripts/15_phase1_bitbudget_and_cost.py`), giving exact algebraic bounds $-\frac{3}{2} n I \le H_{\mathrm{leg}}(n, g) \le +\frac{1}{2} n I$ for every $n$ and every $g \in SO(3)$.

### 2.3 Chiral Octahedral `O ⊂ SO(3)` 4-Seam Simultaneous Transfer Compactness
- Both $G^\alpha$ and $D^\alpha$ transform as $SO(3)$ vectors under $1 \oplus R$ ($R \in SO(3)$), and $V_{\mathrm{rung}}$ is $SO(3)$-invariant at **every** $(J_\perp, J_\parallel)$.
- Global $SO(3)$ conjugation maps $C_2 \leftrightarrow C_2'$ (merging classes of sizes `3` and `6` into `9`) and body-diagonal $C_3$ to axial $R_3(2\pi/3)_z$, reducing all 5 conjugacy classes of $O$ ($|O| = 24$) to the **4 purely $S^z$-conserving seams** $\{I, R_z(\pi), R_4(\pi/2), R_3(2\pi/3)\}$ with **seam conjugacy-class sizes `(1, 9, 6, 8)`** (sum `= 24`).
- The identity $Z(C_2) = Z(C_2') \implies M_{T_2} = M_{A_2} + M_E$ eliminates $T_2$ and leaves **4 independent irreps `[A1, A2, E, T1]` with recombined sector weights `(1, 4, 5, 3)`**:
  - $Z_I = m_{A_1} + 4 m_{A_2} + 5 m_E + 3 m_{T_1}$, $Z_{R_z} = m_{A_1} + m_E - m_{T_1}$, $Z_{R_4} = m_{A_1} - 2 m_{A_2} - m_E + m_{T_1}$, $Z_{R_3} = m_{A_1} + m_{A_2} - m_E$,
  - Exact inverse character matrix `W4_Q` (`oct4SectorProj`, verified `M4_Q @ W4_Q == I_4` in `scripts/19_replay_manifest_exact_q.py`) with $L_1$ error factors $(1, 3/4, 2/3, 3/4)$.
- **Phase 2 Lean 4 4-state transfer compactness (`LadderOctahedralTransfer.lean`):** Generalizes the spin-1 Lie–Trotter/Hilbert–Schmidt transfer construction from one scalar + one vector per time slice to **one scalar ($V_{\mathrm{rung}}$) + two vectors ($G^\alpha, D^\alpha$)** per time slice on `Fin L → Fin 4`.
- **Closing-bond gauge orbit compression:** Uses twisted translation $U_0(\theta) T_{\mathrm{shift}}$ (plus spatial reversal + complex conjugation and spin-flip + complex conjugation), where $U_0(\theta) = U(\theta) \otimes I^{\otimes(n-1)}$ is diagonal in the $S^z$ basis so all phases cancel identically in $\|e^{-(b/2) H} e_i\|^2$, $W_{\mathrm{trip}}$, and $W_{\mathrm{leg}}$.

---

## 3. Direct-Convexity Envelopes, Insertions, and Scale Stitching

- **Sub-band A ($\lambda = J_\parallel / J_\perp \in [0, 1/2] \iff J_\perp / J_\parallel \in [2, +\infty)$):**
  - $H(\lambda, g) = V_{\mathrm{rung}} + \lambda H_{\mathrm{leg}}(n, g)$ with shifted PSD perturbation $V^+ = H_{\mathrm{leg}}(n, g) + \frac{3}{2} n I \in [0, 2n]$, satisfying `MatrixCalculus.log_matZ_tangent_and_quad_bounds` directly in real Cartesian coordinates.
  - **At $\lambda = 0$ (to be proved unconditionally inside Lean's kernel in Phase 2, `LadderHamiltonian.lean`):** The Gibbs state factorizes across rungs, $Z(n, g; 0) = e^{-bn(a(0)-3/4)}(1 + 3 e^{-b})^n$, and $W_{H_{\mathrm{leg}}}(n, g; 0) = 0$ because single-rung spin and dipole expectations vanish in the $SO(3)$-invariant rung Gibbs state ($\langle S_j^\alpha \rangle = \langle D_j^\alpha \rangle = 0$); the full derivative at $\lambda = 0$ is $Z'(0) = -b n a_1 Z(0)$.
  - **At $\lambda = p/16 > 0$ ($S_H = 32$, CPU-only `n <= 6`):** `chebyshev_ladder_cpu` accumulates the exact signed 256-bit quadratic form $\operatorname{Re}\langle y_i, (2 H_{\mathrm{leg}}) y_i\rangle$ directly in integers (`S256`, with exact `shr1_exact` parity check for $\mathbb{Z}[\omega]$).
- **Sub-band B ($J_\perp / J_\parallel \in [0.75, 2.00]$, $J_\parallel = 1$):**
  - $H(J_\perp, g) = H_{\mathrm{leg}}(n, g) + J_\perp (V_{\mathrm{trip}} - \frac{3}{4} n I)$ with purely diagonal $0 \le V_{\mathrm{trip}} \le n I$.
  - Storing non-negative $W_{\mathrm{trip}} = \operatorname{Tr}(V_{\mathrm{trip}} e^{-b(H + na)}) \ge 0$ (`0%` extra matvecs!) uses effective derivative shift coefficient $a_{1,\mathrm{eff}} = a_1 - \frac{3}{4}$ inside `affineEntryBounds`, matching `D4IntervalFilter.lean:77-108` identically.
- **Exact Scale Stitching at $J_\perp / J_\parallel = 2 \iff \lambda = 1/2$:**
  - $H_{\mathrm{ladder}}(L, c J_\perp, c J_\parallel) = c\, H_{\mathrm{ladder}}(L, J_\perp, J_\parallel)$ ($c > 0$) preserves eigenvalue order/multiplicities and scales the gap by $c$.
  - At the join, $H_{\mathrm{ladder}}(L, 2, 1) = 2 H_{\mathrm{ladder}}(L, 1, 1/2)$. Combining the Phase 2 Sub-band A target ($\Delta_L \ge \frac{\log 20}{88} J_\perp \ge \frac{\log 20}{44} J_\parallel$ for $J_\perp \ge 2 J_\parallel$, even $L \ge 96$) and Sub-band B target ($\Delta_L \ge \frac{\log 20}{336} J_\parallel > 0.0089\, J_\parallel$ for $\frac{3}{4} J_\parallel \le J_\perp \le 2 J_\parallel$, even $L \ge 480$) targets a uniform normalized spectral gap for **all $J_\parallel > 0, J_\perp \ge \frac{3}{4} J_\parallel$** and all even $L \ge 480$ (plus exact gap $J_\perp$ at $J_\parallel = 0, J_\perp > 0$).

---

## 4. Phase 1 Planning Manifest — Fully Replayable in Pure-Stdlib Exact $\mathbb{Q}$ (`data/phase1_24chord_manifest.json`)

> **Phase 1 Planning Status:** All 24 chords below (48 affine half-chords, 768 exact integer rays) are **Phase 1 planning targets**, completely serialized with every anchor box, integer ray polynomial `q`, cap power, dominant bracket, coprime temperature exponent, and `fQ` bootstrap chain in `data/phase1_24chord_manifest.json`, and independently replayed in **100% pure-stdlib `Fraction`/`int`** by `scripts/19_replay_manifest_exact_q.py [manifest_path]`. The replay verifier enforces the exact Lean degree guard `4 + 2*(len(q) - 1) <= n_max`, re-derives `a1_eff` directly from `(param, a1)`, verifies every advertised half-chord and top-level `gap_floor <= (299573227/100000000)/b_fin < log(20)/b_fin`, and passes negative unit tests rejecting overlong `q = [1, -3, -3]` at `n_max = 6`, tampered `gap_floor = 999`, and mismatched `a1/a1_eff`. For Phase 1 planning only, $n = 4\dots 8$ boxes use dense ED and $n = 9, 10$ planning boxes use Lanczos (`|M| <= 3, k = 24`); Phase 2 replaces **every** thermal box with full-Hilbert-space 128-bit integer Chebyshev enclosures and constructs all 24 PSD 2-site integer MPS witnesses.

| Sub-Band | Exact Parameter Range | $n_{\max}$ | Chords | $(b_1, b_2)$ | $m_{\mathrm{MPS}}$ | $L_{\mathrm{trial}}$ | Rounds | $L_{\min}$ | Planning Gap Floor (lower-rounded) | Compute Tier |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- | :--- |
| **A1–A4** | $\lambda \in [0, 1/4]$ ($J_\perp/J_\parallel \in [4, \infty)$) | 6 | 4 ($\Delta\lambda = \frac{1}{16}$) | $(7, 11)$ | $3\times 10^{-5}$ | 24 | 2 | 48 | $\log(20)/44 \ge 0.0680\, J_\perp$ | `$0` Local CPU (`W_leg`) |
| **A5–A8** | $\lambda \in [1/4, 1/2]$ ($J_\perp/J_\parallel \in [2, 4]$) | 6 | 4 ($\Delta\lambda = \frac{1}{16}$) | $(7, 11)$ | $3\times 10^{-5}$ | 24 | 3 | 96 | $\log(20)/88 \ge 0.0340\, J_\perp$ | `$0` Local CPU (`W_leg`) |
| **B1_1–B1_8** | $J_\perp/J_\parallel \in [1, 2]$ | 8 | 8 | $(5,8)\text{–}(9,15)$ | $3\times 10^{-5}$ | 32 | 2–4 | $\le 256$ | $\log(20)/240 \ge 0.0124\, J_\parallel$ | `$0` Local CPU (`W_trip`) |
| **B2_8** | $J_\perp/J_\parallel \in [19/20, 1]$ (**isotropic end!**) | 10 | 1 | $(9, 15)$ | $3\times 10^{-5}$ | 40 | 2 | 80 | $\log(20)/60 \ge 0.0499\, J_\parallel$ | Vast.ai `4× 4090` |
| **B2_7** | $J_\perp/J_\parallel \in [9/10, 19/20]$ | 10 | 1 | $(9, 15)$ | $3\times 10^{-5}$ | 40 | 4 | 320 | $\log(20)/240 \ge 0.0124\, J_\parallel$ | Vast.ai `4× 4090` |
| **B2_6** | $J_\perp/J_\parallel \in [7/8, 9/10]$ | 10 | 1 | $(11, 18)$ | $4\times 10^{-5}$ | 40 | 2 | 80 | $\log(20)/72 \ge 0.0416\, J_\parallel$ | Vast.ai `4× 4090` |
| **B2_4–B2_5** | $J_\perp/J_\parallel \in [33/40, 7/8]$ | 10 | 2 | $(11, 18)$ | $4\text{–}5\times 10^{-5}$ | 40 | 3 | 160 | $\log(20)/144 \ge 0.0208\, J_\parallel$ | Vast.ai `4× 4090` |
| **B2_2–B2_3** | $J_\perp/J_\parallel \in [31/40, 33/40]$ | 10 | 2 | $(12, 19)$ | $5\times 10^{-5}$ | 60 | 3 | 240 | $\log(20)/152 \ge 0.0197\, J_\parallel$ | Vast.ai `4× 4090` |
| **B2_1** | $J_\perp/J_\parallel \in [3/4, 31/40]$ (**weak end!**) | 10 | 1 | $(13, 21)$ | $5\times 10^{-5}$ | 60 | 4 | 480 | $\log(20)/336 \ge 0.0089\, J_\parallel$ | Vast.ai `4× 4090` |

---

## 5. 100% Real-Symmetric PSD 2-Site Reflection-Positive Variational MPS (`scripts/13b`, `scripts/18`, `data/phase1_weak_end_mps_pilot.json`)

To eliminate **all** indefinite-metric / complex-eigenvalue issues, we contract a **2-site reflection-positive $U(1) \rtimes \mathbb{Z}_2$ integer MPS** directly on $H_{\mathrm{RP}}(2m, I)$ (unitarily conjugate to $H_{\mathrm{ladder}}(2m)$ on every even ring $L = 2m$):
$$A_{\mathrm{even}}[i] = A[i], \qquad A_{\mathrm{odd}}[i] = \epsilon_i\, A[\tau(i)]^T, \qquad \tau = [0, 3, 2, 1], \quad \epsilon = [+1, -1, +1, -1].$$
This construction yields five exact algebraic guarantees for **any** real $U(1) \rtimes \mathbb{Z}_2$-symmetric tensor $A$:
1. Exact $U(1)$ charge conservation on both even and odd rungs: $\Delta M(A_{\mathrm{odd}}[i]) = -\Delta M(A[\tau(i)]) = m_{\mathrm{phys}}[i]$.
2. Exact transpose transfer identity $E_{A_{\mathrm{odd}}} = (E_A)^T$, hence **both** 2-site transfer matrices $T_2 = E_A E_A^T \ge 0$ and $T_2' = E_A^T E_A \ge 0$ are **100% real symmetric positive semidefinite** with identical spectra (`ZERO` complex eigenvalues, `ZERO` indefinite metric, `r_neg = 0` identically, and $\operatorname{Tr}(T_2^m) \ge \lambda_1^m > 0$ trivially for every $m \ge 1$!).
3. Exact bond symmetry $B_{\mathrm{even}} = B_{\mathrm{even}}^T$, $B_{\mathrm{odd}} = B_{\mathrm{odd}}^T$, and identity normalization $B_{\mathrm{even}}(I_{16}) = T_2$, $B_{\mathrm{odd}}(I_{16}) = T_2'$.
4. Exact $U(1) \rtimes \mathbb{Z}_2$ block-diagonalization into small real symmetric PSD blocks: for $\chi = 16$, the ten $(\Delta M, \sigma)$ blocks have sizes `(0,+1): 35`, `(0,-1): 35`, `(±1,0): 56`, `(±2,0): 28`, `(±3,0): 8`, `(±4,0): 1` (with `-ΔM` identical to `+ΔM` by $\Sigma$ conjugation, so only 6 unique blocks!).
5. **Exact-$\mathbb{Z}/\mathbb{Q}$ Bareiss/$LDL^T$ + Davis–Kahan + PSD Tail Certificate verified on the single hardest chord in the entire ray (`B2_1`: $J_\perp \in [3/4, 31/40]$, $\chi = 16$, $L_0 = 60$, $m_0 = 30$, saved in `data/phase1_weak_end_mps_pilot.json`):**
   - Zero cross-block leakage across all 10 $(\Delta M, \sigma)$ blocks verified in exact integer arithmetic.
   - All 10 blocks certified strictly positive definite (`lam2_hi*I + (C/n0)*v0*v0^T - T_2 > 0` on `(0,+1)` and `lam2_hi*I - T_2 > 0` on the remaining 9 blocks) by exact fraction-free integer Bareiss elimination in `1.14s` (`max_sub = 0.5191 < q_cap = 261/500 = 0.5220`), asserting strict separation `lam2_hi < min(mu_v, mu_u)` before forming the Davis–Kahan residual bounds.
   - Strict negative upper bounds on the normalized numerator $(\operatorname{Tr}(B_e T_2^{m-1}) + \operatorname{Tr}(B_o (T_2')^{m-1})) / (2 \lambda_1^{m-1} \mu_v) < 0$ (which strictly imply $\langle \Psi_{2m} | H_{\mathrm{shift}}(2m, p) | \Psi_{2m} \rangle < 0$ for **all even $L = 2m \ge 60$** at **both** endpoints, and hence for every real $p \in [3/4, 31/40]$ by affine interpolation):
     - At pilot shift: `p0 = 3/4`: `-8.184e-7 < 0`; `p1 = 31/40`: `-8.081e-7 < 0` (`scripts/18_phase1_weak_end_mps_pilot.py`).
     - At the **actual `B2_1` manifest shift**: `-4.318e-6 < 0` and `-1.316e-5 < 0`!
   - Five additional chord regimes (`[3/16, 1/4]`, `[7/16, 1/2]`, `[1.00, 1.05]`, `[0.95, 1.00]`, `[0.80, 0.825]`) also pass quantized PSD 2-site endpoint checks (`scripts/13b_phase1_psd_2site_mps.py`); the remaining 23 exact-$\mathbb{Q}$ chord witnesses will be generated and certified in Phase 2.

---

## 6. Completed `$0` Arithmetic Preflight (`chebyshev_ladder_{cpu.cpp, cuda.cu}`) & Calibrated GPU Budget

Both production engines are written (`scripts/chebyshev_ladder_cpu.cpp` compiled `-O3 -Wall -Wextra -Werror`, `--selftest` PASS; `scripts/chebyshev_ladder_cuda.cu` with strict CLI range & int32/int64 overflow guards, `--gpu-id` per-GPU isolation flag, full 65-bit `hi_lo` carry in `mul_shr63`, `Z[i]`, and `Z[ω]` doubled norm + exact parity check).
- **Explicit CPU vs CUDA scope:** `chebyshev_ladder_cuda.cu` computes `(W1, W2, WV1, WV2)` for Sub-band B2 (`n = 4..10`, where only diagonal $V_{\mathrm{trip}}$ insertion is needed). Signed `W_leg` (`--compute-wleg` for Sub-band A, `n <= 6`) is **strictly CPU-only** in `chebyshev_ladder_cpu.cpp` (`< 15s` local CPU).

1. **Exact Integer Open-Chain Bareiss/$LDL^T$ Spectral Bounds (`scripts/17_phase1_preflight_arb_and_bloch.py`):**
   - Certifies strict integer bounds $L_{\mathrm{open}} I < H_{\mathrm{open, int}}(m) < U_{\mathrm{open}} I$ ($m = 4$ for $n = 4$, $m = 5$ for $n \ge 5$) via exact fraction-free Bareiss elimination across all $(M \ge 0, P_{\mathrm{leg}})$ blocks, tiled to any ring $n \ge m$ and any $SO(3)$ seam $g$ by exact Anderson tiling.
   - Guarantees $H_{\mathrm{int}} - E_{\mathrm{lo, int}} I \ge 0$ and $\|e^{-(b/2)(H_{\mathrm{int}} - E_{\mathrm{lo, int}})/S_H}\|_2 \le 1$ on every ring, keeping all Chebyshev coefficients $c_k \in (0, 2)$ at scale $2^{63}$.
2. **Exhaustive All-183-Window Production Overflow & Outward-Arb Error Audit (`scripts/15_phase1_bitbudget_and_cost.py`):**
   - Directly verifies exact max off-diagonal hops `= 3` per bond (`3*n` on the all-singlet row!) and max row $L_1$ norm `= 3` per bond (`3*n` total) from the $16 \times 16$ integer `2 * h_RP` matrix.
   - Sweeps **ALL 183 unique scheduled `(anchor, (b1, b2), n)` production windows** across Sub-bands A (`24` windows), B1+`Jp=1` (`82` windows), and B2 (`77` windows) with exact Bareiss open-chain `[E_lo_int, E_hi_int]` bounds, proving `I128`, `U256`, separate positive/negative `S256` (`pos`, `neg`) bounds (using the exact elementary Eisenstein inequalities $5a^2 - 8ab + 5b^2 \le 6(a^2 - ab + b^2)$ and $a^2 + b^2 \le 2(a^2 - ab + b^2) \implies \sum_r (|2y_a-y_b||h_a| + |2y_b-y_a||h_b|) \le 6\sqrt{3}\,n\|y\|_2^2 < 12\,n\|y\|_2^2$), and 100% outward-rounded `flint.arb` Cauchy–Schwarz radii at every chord's actual manifest shift and `Z_hi`:
     - `S_H = 32 (A, 24 windows)`: `max_K = 91`, `I128 <= 96.9/127 (30.1b free)`, `U256(Z/V) <= (189.0/191.6)/255`, `S256_pos <= 194.2/255`, worst `rad_Z = 9.03e-15`, `rad_W = 8.13e-14`.
     - `S_H = 40 (B1, 82 windows)`: `max_K = 173`, `I128 <= 98.9/127 (28.1b free)`, `U256(Z/V) <= (197.0/200.3)/255`, `S256_pos <= 202.9/255`, worst `rad_Z = 7.06e-11`, `rad_W = 7.06e-10`.
     - `S_H = 80 (B2, 77 windows)`: `max_K = 205`, `I128 <= 99.9/127 (27.1b free)`, `U256(Z/V) <= (197.0/200.3)/255`, `S256_pos <= 202.9/255`, worst `rad_Z = 2.48e-09`, `rad_W = 2.48e-08` (**`> 40×` inside our `1e-7 / 1e-6` box padding across ALL 183 windows!**).
   - Host-side & inductive device-side CUDA guards (`chebyshev_ladder_cuda.cu`) enforce `Q_bits <= 92`, exact global + per-row diagonal window enclosure, algebraic span cap `|c_int| + 2*r_half <= 4*n*(S_leg + c_v) + 64`, `peak_mult <= 2^(123 - Q_bits)`, bounded Chebyshev coefficient sums `<= 2^63 + K + 16`, rejection of negative `--gpu-id` values, and a device-side inductive `|v| <= 2^(Q_bits + 2)` overflow barrier (`d_overflow` + clamp-on-trip + fatal host exit) proving signed `I128` overflow is impossible on ANY input passing host validation (even an uncertified window!).
3. **Live `$0` Outward-Arb & Dense Bloch Preflight (`scripts/17_phase1_preflight_arb_and_bloch.py` — 192 strict outward-Arb + 16 `n=8` Bloch checks, 100% PASS):**
   - **Strict outward-rounded 60-digit Arb interval containment** (`enc.lower() <= ref.lower() and ref.upper() <= enc.upper()`, ALL 3 regimes `S_H = 32, 40, 80`, `n = 4, 5`, ALL 4 seams `{I, Rz, R4, R3}`, BOTH compressed & uncompressed, `--verify-first-col`, BOTH `W_trip` & signed `W_leg`): 100% PASS (`cert rad_Z` from `6.64e-16` to `3.45e-12`).
   - **Independent zero-shared-code full-spectrum dense Bloch cross-check (`n = 8`, `65,536` exact levels across ALL 4 seams):**
     - `Jp = 1.00 (S_H=40, K=151, b=9,15)`: `max|dZ| = 2.75e-13 (cert rad = 4.22e-12)`, `max|dWV| = 6.62e-13 (cert rad = 3.37e-11)`.
     - `Jp = 0.75 (S_H=80, K=176, b=13,21)`: `max|dZ| = 6.10e-13 (cert rad = 9.73e-11)`, `max|dWV| = 1.86e-12 (cert rad = 7.78e-10)`.
4. **Calibrated Exact Vast.ai GPU Budget & Hard Pre-Rental Stop-Deadline Cutoff:**
   - Exact Sub-band B2 schedule in `data/phase1_24chord_manifest.json`: **24 distinct `(anchor, temp)` pairs = EXACT 12 unique two-temperature GPU jobs** (zero repacking ambiguity!).
   - Exact work ratio (`sum_{n=4}^{10} orbits * sec_dim = 4,647,759,898`, `K = 205` vs archived `1,242.38s` Spin-1 `n = 14`, `K = 360`): **`42.3×` less work** $\implies$ `~29.4s/job` (conservative `2×` safety: `~58.7s/job`).
   - **Total projected `4× RTX 4090` time** (`12` jobs + `6 min` compile + mandatory remote **4/4 individual-GPU** bit-for-bit CPU vs CUDA parity & timing gate + download): **`~17.7 min`** at `~$1.60/hr` + `<= $0.01` storage/bandwidth on `<= 0.15 GB` $\implies$ **`~$0.48 USD` expected all-in** (`> 30×` under the `$15.00 USD` hard cap!).
   - **Explicit Pre-Rental Hard Cutoffs & Teardown Rules (enforced BEFORE creating any Vast.ai instance):**
     - **Offer filters:** `num_gpus == 4`, `gpu_name == RTX 4090`, `dph_total <= $2.50/hr`, `disk_space <= 30 GB` (storage `<= $0.01/hr`), `inet_down_cost <= $0.05/GB`, `inet_up_cost <= $0.05/GB`, `host_id != 136815` (blacklisted faulty Thailand host).
     - **Hard transfer allowance:** `<= 0.05 GB` upload + `<= 0.15 GB` download (`<= 0.20 GB` total, `<= $0.01` transfer cost).
     - **Hard runtime & spend stop deadlines:**
       1. Mandatory remote gate FIRST: compile both binaries, run 4/4 individual-GPU (`--gpu-id 0, 1, 2, 3`) bit-for-bit parity vs CPU across all 4 seams (`n = 4..7`, plus uncompressed `n = 4`) — **immediate destroy on ANY mismatch**.
       2. First `n = 10` timing job hard timeout: **`180s`** (projects `<= 36 min` for 12 jobs) — **immediate destroy if exceeded**.
       3. Hard wall-clock deadline from instance creation: **`45 minutes`** (worst-case all-in rental + storage + transfer `<= $1.95 USD << $5.00 safety tripwire << $15.00 hard cap`) — **enforced via local `timeout` + `EXIT` trap calling `vastai destroy instance <OUR_ID>` on ANY failure, timeout, or completion**.
     - **Instance isolation & billing receipt:** Track ONLY our own newly created `instance_id` (NEVER touch pre-existing `61387079`/`62468036` or sibling workers' active instances!); archive all raw JSON outputs + SHA-256 manifest locally BEFORE destroying `<OUR_ID>`, verify `<OUR_ID>` is absent from `vastai show instances`, and save `results/vast_billing_receipt.json`.
