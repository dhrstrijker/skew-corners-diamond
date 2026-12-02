# SkewCornersDiamond — Carry-Positive $2^{-4\sqrt{\log_2 N}}$ Skew-Corner Lower Bounds, Bregman Potential Walls & Lean 4 Verification

[![Verify SkewCorners Lean 4 Proof](https://github.com/dhrstrijker/skew-corners-diamond/actions/workflows/verify.yml/badge.svg)](https://github.com/dhrstrijker/skew-corners-diamond/actions/workflows/verify.yml)

> **Status & Transparency Notice**
>
> This repository and accompanying preprint were prepared with AI assistance, are **not yet peer-reviewed**, and are **still undergoing final human verification by the author**.
>
> **Exact Trust Boundary:**
> - **Machine-checked in Lean 4 (`lean/Statements.lean`):** Every formal theorem in `SkewCorners` — carry-positive skew-corner elimination (`triShell_skewCornerFree` over all $d \in \mathbb{Z} \setminus \{0\}$), the exact finite-$N$ shell bound (`skew_corners_finite_bound`), the explicit $1/16$ bound for all $N \ge 2^{250}$ (`skew_corners_explicit_bound`), and the asymptotic and exponent comparison theorems (`skew_corners_asymptotic`, `beats_e9_exponent`, `beats_beker_exponent`, `beats_e9_asymptotic`) — is verified purely by the **Lean 4.33.1 kernel** (`leanchecker`-replayed, zero `sorry`, zero `decide`/`native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only). Their mathematical correctness depends solely on the Lean 4 kernel, Mathlib, and inspecting the four-line definition `SkewCornerFree` in [`lean/SkewCorners/Defs.lean`](lean/SkewCorners/Defs.lean) — not on human review of the prose.
> - **Pen-and-paper + Python-audited (`paper/main.pdf`, `verify/verify_skew_corners.py`):** The sharper $(\frac{1}{8}-o(1))$ asymptotic prefactor via the strictly monotone envelope $\Phi(L)$, the Universal Sink Ceiling and cyclic staircase $B_{\mathrm{stair}}(m)$, the discrete curvature wall ($\alpha \ge 4$) and continuous Bregman rigidity, the exact 2D Symmetric-Bregman Product Wall ($\mu_2 \le 1/4$) and strongly anisotropic diagonal wall ($\lambda > 3m$), and the negative empirical ledger are pen-and-paper arguments verified by exact-arithmetic Python scripts and remain subject to human review.
>
> Feedback, error reports, and pointers to related prior literature are warmly welcomed.

---

## Main Results

A subset $A \subseteq [N]^2 = \{0, 1, \dots, N-1\}^2 \subset \mathbb{Z}^2$ (or $A \subseteq G \times G$ for an abelian group $G$) is **skew-corner-free** if it contains no triple
$$\{(x, y),\ (x, y + d),\ (x + d, y')\} \qquad \text{with } d \ne 0$$
(covering both $d > 0$ and $d < 0$ in $\mathbb{Z}$). Write $s(N)$ and $s(G)$ for the maximum sizes of skew-corner-free subsets of $[N]^2$ and $G \times G$.

### 1. Carry-Positive Digit Triangle $B_{\mathrm{tri}}$ ($C_{\mathrm{skew}} = 4.000000$, Lean 4 Kernel-Verified)

Under quadratic base-$M$ shell potentials $H(x) = \sum_{i=0}^{n-1} x_i^2$ and $G(x,y) = 2\sum_{i=0}^{n-1} x_i y_i$, **positive carries help rather than hurt**: on the discrete digit triangle
$$B_M := \{(a, b) \in \mathbb{Z}^2 : 1 \le a \le M - 1,\ 0 \le b \le M - 1 - a\}, \qquad |B_M| = \frac{M(M - 1)}{2},$$
every carry in $(x'_i - x_i) - (y'_i - y_i) = M c_{i+1} - c_i$ satisfies $c_i \in \{0, 1\}$, and summation by parts yields $2\sum_{j=1}^{n-1} c_j(M x_{j-1} - x_j) \ge 0$ whenever $x_i \ge 1$. A $6$-line proof + Popoviciu–Chebyshev shell count gives:

$$s(N) \;\ge\; \frac{1}{4 n M^4}\left(\frac{M(M - 1)}{2}\right)^n \qquad (\forall M \ge 2,\ n \ge 1,\ M^n \le N),$$

and choosing $n = \lceil 2\sqrt{\log_2 N}\rceil$, $M = \lfloor N^{1/n}\rfloor$ yields

$$s(N) \;\ge\; \left(\frac{1}{8} - o(1)\right)\frac{N^2}{\sqrt{\log_2 N} \cdot 2^{4\sqrt{\log_2 N}}}, \qquad\text{and explicitly}\qquad s(N) \;\ge\; \frac{1}{16}\,\frac{N^2}{\sqrt{\log_2 N} \cdot 2^{4\sqrt{\log_2 N}}} \quad (\forall N \ge 2^{250}).$$

| Base-$M$ digit block | Continuous area $\mu_1$ | Exponent $4\sqrt{\log_2(1/\mu_1)}$ | Improvement vs. baseline | Status |
|---|---|---|---|---|
| Standard product-Behrend | $1/4$ | $4\sqrt{2} \approx 5.6569$ | --- | Baseline benchmark |
| Optimal two-sided zero-carry | $1/3$ | $4\sqrt{\log_2 3} \approx 5.0358$ | $-0.6210$ ($-11.0\%$) | Optimal zero-carry (`paper/main.pdf`, Thm 1.2) |
| **Carry-positive $B_M$ (`B_tri`)** | **$1/2$** | **$4.0000$** | **$-1.6569$ ($-29.3\%$)** | **Lean 4 kernel-verified (`SkewCorners`)** |

**Citation hygiene:** Adrian Beker (*Math. Proc. Camb. Phil. Soc.* 178(2), 2025; `arXiv:2402.19169`) proved the first $N^2 \exp(-O(\sqrt{\log N}))$ lower bound for skew-corner-free sets via spheres and inner products (following Kevin Pratt, ITCS 2024). We did **not** inspect the raw `.tex` source of `arXiv:2402.19169` for Beker's exact numerical exponent constant; accordingly, all strict constant comparisons here are against the standard product-Behrend benchmark ($4\sqrt{2}$) and the optimal two-sided zero-carry benchmark ($4\sqrt{\log_2 3}$), and we warmly welcome pointers to any sharper published constant. (In Lean 4, the theorem `beats_beker_exponent` certifies $4 < 4\sqrt{2}$, and `beats_e9_exponent` / `beats_e9_asymptotic` certify the comparison against $4\sqrt{\log_2 3}$.)

### 2. Universal Sink Ceiling & Sharp Cyclic Attainment `B_stair` (`paper/main.pdf`, Theorem 1.2)

- **Universal Sink Ceiling (4-line proof):** Every potential-certified skew-corner block $B \subseteq G \times G$ on any finite abelian group $G$ of order $m$ satisfies $|B| \le \frac{m(m+1)}{2}$. Continuously on $[0, 1)^2$, one-sided carry-positive blocks have area $\le 1/2$ and two-sided zero-carry blocks have area $\le 1/3$.
- **Sharp Cyclic Attainment `B_stair(m)`:** On every cyclic group $\mathbb{Z}_m$, the staircase $B_{\mathrm{stair}}(m) = \{(a,b) \in \{0,\dots,m-1\}^2 : a + b \le m - 1\}$ attains the exact $\frac{m(m+1)}{2}$ potential ceiling via $h(a) = a^2$, $g(a,b) = 2ab$, giving
  $$s(\mathbb{Z}_m^n) \;\ge\; \frac{1}{4 n m^4}\left(\frac{m(m + 1)}{2}\right)^n \qquad \left(\text{e.g. } \ge \frac{6^n}{324 n} \text{ in } \mathbb{F}_3^n,\;\; \ge \frac{15^n}{2500 n} \text{ in } \mathbb{F}_5^n\right).$$
  *(Novelty note: $B_{\mathrm{stair}}(2)$ is the disjoint-support Hamming shell giving $3^n/\mathrm{poly}(n)$; novelty of general-$m$ cyclic attainment relative to finite-group skew-corner literature is unchecked.)*

### 3. Structural Potential Barriers Explaining Why $C_{\mathrm{skew}} = 4$ Stands (`paper/main.pdf`, Theorems 1.4 & 1.5)

- **Discrete Mixed-Difference Curvature ($\alpha \ge 4$ over $\mathbb{Z}$) & Continuous Bregman Rigidity:** On any grid rectangle $[a_1, a_2] \times [b_1, b_2]$ inside a zero-carry potential-certified block, $\Delta_{x,1}\Delta_{y,1} g \ge 2$ and $\Delta_x^2 h \ge 2$, forcing $\operatorname{osc}(g) \ge w_1 w_2$ and $\operatorname{osc}(h) \ge \lfloor w_1^2 / 4 \rfloor$ (sharp to the last integer; no sub-quadratic potential bypass). Smoothly in any dimension $d \ge 1$, $\nabla_y g = \nabla h$, $\nabla^2 h \succeq 0$, and wrap gain equals $D_h(x' \| x) + \langle \nabla h(x), k \rangle$.
- **Exact 2D Symmetric-Bregman Product Wall ($\mu_2 \le 1/4$):** Via a 12-line Progression-Slice & Empty-Gap proof resolving non-clique cross-diagonal interactions, for **every** symmetric positive-definite $Q = \begin{pmatrix} a & b \\ b & a \end{pmatrix}$ with $a > b \ge 0$, every $m \ge 1$, and every $x \in [m]^2$, every torus-$Q$-valid fiber satisfies $|I_x| \le (m - x_1)(m - x_2)$ and $|B| \le \left(\frac{m(m+1)}{2}\right)^2$ (continuously $\lambda_2(I_x) \le (1-x_1)(1-x_2)$, $\lambda_4(B) \le 1/4$).
- **Strongly Anisotropic Diagonal Wall:** For $Q = \mathrm{diag}(1, \lambda)$ with $\lambda > 3m$, $|I_x| \le (m - x_1)(m - x_2)$ holds for all $x \in [m]^2$.

---

## Repository Layout

- `paper/main.tex` & `paper/main.pdf`: Standalone 8-page manuscript containing full self-contained proofs of all main theorems, the audited negative empirical ledger, and Lean 4 architecture notes.
- `lean/`: Standalone Lean 4.33.1 library (`SkewCorners`, 4 modules, 1,328 LOC):
  - `SkewCorners/Defs.lean`: `SkewCornerFree` (`d : ℤ, d ≠ 0`), `triBlock`, `baseVal`, `encodePair`, `potH`, `potG`, `triSeqs`, `triShell`, cardinality and injectivity lemmas.
  - `SkewCorners/CarryProof.lean`: explicit tail-sum carry `tailCarry`, inductive carry bounds $c_k \in \{0, 1\}$, summation by parts, and `triShell_skewCornerFree`.
  - `SkewCorners/ShellBound.lean`: finite-sum Popoviciu–Chebyshev variance additivity over `Fintype.piFinset` and pigeonhole proving `skew_corners_finite_bound`.
  - `SkewCorners/Asymptotic.lean`: calculus-free rational prefactor verification proving `skew_corners_explicit_bound` ($\forall N \ge 2^{250}$), `skew_corners_asymptotic`, `beats_e9_exponent`, `beats_beker_exponent`, and `beats_e9_asymptotic`.
  - `Statements.lean`: hand-written root-qualified Mathlib type pins for all 8 definitions and 7 headline theorems.
  - `Audit.lean` & `axioms.expected`: `#print axioms` verification across all 23 public declarations (`propext`, `Classical.choice`, `Quot.sound` only).
  - `check.sh`: 6-stage acceptance harness (aborts before any `lake` call if Stage `[a]` layout/toolchain check fails; runs `leanchecker` kernel replay on 4/4 modules).
  - `mutants.sh`: 14-mutant adversarial audit suite (14/14 caught, 0 survived, bounded $\le 2$ workers).
- `verify/verify_skew_corners.py` & `verify/skew_tri_cert.json`: Pure Python 3 stdlib exact verifier (`< 1s`) checking all 5 suites (`B_tri` brute-force across 1,259 shells + monotone $\Phi(L)$ + Lean rational prefactor; `B_stair(m)` finite-group shells + char-2 ceiling; discrete curvature extremal witnesses + shifted 1D parabola; 2D Symmetric-Bregman exact MIS + anisotropic wall; negative empirical ledger).
- `docs/OUTREACH_NOTE.md`: Concise specialist review & outreach notes.
- `.github/workflows/verify.yml`: Clean Ubuntu CI workflow running `lake exe cache get`, `./check.sh` (with `leanchecker`), and `python3 verify/verify_skew_corners.py`.

## Independent Verification

```bash
cd lean
lake exe cache get   # on a fresh machine without local Mathlib oleans
./check.sh           # runs all 6 stages including leanchecker kernel replay
./mutants.sh         # runs 14 adversarial mutants against check.sh
cd ..
python3 verify/verify_skew_corners.py
```

## Companion Repositories

- [**`corners-diamond`**](https://github.com/dhrstrijker/corners-diamond) (Zenodo DOI: [10.5281/zenodo.24733795](https://doi.org/10.5281/zenodo.24733795)): Formalized $\sqrt{2}$ improvement for corner-free sets in $[N]^2$ ($r_\angle([N]^2) \ge \frac{1}{400000}\frac{N^2}{\log_2 N} 2^{-2\sqrt{\log_2(4/3)}\sqrt{\log_2 N}}$).
- [**`finite-corners-diamond`**](https://github.com/dhrstrijker/finite-corners-diamond) (Zenodo DOI: [10.5281/zenodo.24733799](https://doi.org/10.5281/zenodo.24733799)): Elementary $(2\sqrt{3})^n$ corner-free sets in finite abelian groups beyond FunSearch and Lean 4 verification.
