# Specialist Review & Outreach Notes — `skew-corners-diamond`

> **Note to author before sending:** Replace `[ZENODO_DOI_PLACEHOLDER]` below once the Zenodo DOI for `dhrstrijker/skew-corners-diamond` is minted after toggling Zenodo ON for release `v1.0.0`. Companion DOIs (`10.5281/zenodo.24733795` for `corners-diamond` and `10.5281/zenodo.24733799` for `finite-corners-diamond`) are already live. Keep the tone modest and transparent: highlight the Lean 4 kernel trust boundary, explicitly acknowledge that we did not inspect the raw `.tex` of `arXiv:2402.19169` for Beker's exact constant, and welcome pointers to any sharper or related prior work.

---

## 1. Draft Note for Adrian Beker & Kevin Pratt (Skew-Corner Specialists)

**Recipients (fill in current institutional email addresses from paper/homepage):**
- **Adrian Beker** (author of *Sets without skew corners*, *Math. Proc. Camb. Phil. Soc.* 178(2), 2025; `arXiv:2402.19169`)
- **Kevin Pratt** (author of *A stronger triangle removal lemma with balance for fast matrix multiplication*, ITCS 2024)

**Attachment:** `paper/main.pdf` (8-page standalone PDF)

**Subject:** Elementary 6-line carry-positive 2^(-4*sqrt(log2 N)) skew-corner lower bound, 2D Bregman wall & Lean 4 formalization

---

Dear Adrian / Kevin,

Inspired by your work introducing and establishing Behrend-type lower bounds for skew-corner-free subsets of $[N]^2$, I am sharing a short 8-page preprint and Lean 4 formalization exploring a carry-positive base-$M$ construction and structural potential barriers for skew corners:

1. **6-line carry-positive proof (`paper/main.pdf`, Theorem 1.1; Lean 4 verified):** On the area-$1/2$ digit triangle $B_M = \{(a, b) : 1 \le a \le M - 1,\ 0 \le b \le M - 1 - a\}$ with shells $(\sum x_i^2 = R_1,\ \sum x_i y_i = R_2)$, any skew corner $(x,y),(x,y+d),(x+d,y')$ ($d \in \mathbb{Z} \setminus \{0\}$) has carries $c_i \in \{0, 1\}$, and summation by parts converts the carry contribution into $2\sum_{j=1}^{n-1} c_j(M x_{j-1} - x_j) \ge 0$ (since $x_i \ge 1$). A Popoviciu–Chebyshev shell count gives
   $$s(N) \;\ge\; \frac{1}{4 n M^4}\left(\frac{M(M - 1)}{2}\right)^n \qquad (\forall M \ge 2,\ n \ge 1,\ M^n \le N),$$
   yielding $s(N) \ge \frac{1}{16} N^2 / (\sqrt{\log_2 N} \cdot 2^{4\sqrt{\log_2 N}})$ for all $N \ge 2^{250}$ and $(\frac{1}{8} - o(1))$ asymptotically ($C_{\mathrm{skew}} = 4$, strictly improving standard product-Behrend $4\sqrt{2} \approx 5.6569$ and optimal two-sided zero-carry $4\sqrt{\log_2 3} \approx 5.0358$).
2. **Sharp potential ceilings & 2D Bregman wall (Theorems 1.2, 1.4, 1.5):** We prove a 4-line Universal Sink Ceiling $|B| \le |G|(|G|+1)/2$ for potential-certified blocks on any finite abelian group $G$ (attained on every cyclic $\mathbb{Z}_m$ by the staircase $B_{\mathrm{stair}}(m)$, giving $s(\mathbb{Z}_m^n) \ge \frac{1}{4 n m^4}(\frac{m(m+1)}{2})^n$), a discrete mixed-difference curvature wall over $\mathbb{Z}$ forcing shell exponent $\alpha \ge 4$, and an exact 2D Symmetric-Bregman Product Wall proving $|I_x| \le (m-x_1)(m-x_2)$ ($\mu_2 \le 1/4$) for every symmetric positive-definite $Q = \begin{pmatrix} a & b \\ b & a \end{pmatrix}$ with $a > b \ge 0$ (plus a strongly anisotropic diagonal wall for $\lambda > 3m$).
3. **End-to-end Lean 4 formalization (`SkewCorners`, Theorem 1.6):** The carry-positive theorem (for all nonzero $d \in \mathbb{Z}$), finite-$N$ bound, explicit $N \ge 2^{250}$ bound, and asymptotic exponent comparisons are formally verified in Lean 4.33.1 + Mathlib (`leanchecker`-replayed, zero `sorry`, standard axioms only, 14/14 adversarial mutants caught).

**Citation & transparency note:** I have not inspected the raw `.tex` source of `arXiv:2402.19169` to check the exact numerical exponent constant in Adrian's paper (and I have not exhaustively checked prior finite-group literature for general-$m$ $B_{\mathrm{stair}}(m)$), so I would be especially grateful to learn how $C_{\mathrm{skew}} = 4$ compares to the exact constant in `arXiv:2402.19169` or any subsequent work! Full disclosure: this preprint and repository were prepared with AI assistance, are not yet peer-reviewed, and are still undergoing my final human verification. The formal theorems in `lean/Statements.lean` are purely Lean 4 kernel-verified (depending only on Lean 4, Mathlib, and inspecting the four-line `SkewCornerFree` definition), while the $(\frac{1}{8}-o(1))$ prefactor, Universal Sink Ceiling, `B_stair`, and 2D Bregman walls are pen-and-paper proofs checked by `verify/verify_skew_corners.py` and remain subject to human review.

Repository: https://github.com/dhrstrijker/skew-corners-diamond (Zenodo DOI: [ZENODO_DOI_PLACEHOLDER])
Companion repositories: `corners-diamond` (https://doi.org/10.5281/zenodo.24733795) and `finite-corners-diamond` (https://doi.org/10.5281/zenodo.24733799).

I would greatly appreciate any comments, corrections, or pointers to related literature.

Best regards,
Dylan Strijker

---

## 2. Draft Note for Ben Green & Zach Hunter (Additive Combinatorics)

**Recipients (verified from arXiv primary `.tex` sources):**
- **Ben Green:** `ben.green@maths.ox.ac.uk` (University of Oxford)
- **Zach Hunter:** `zach.hunter@math.ethz.ch` (ETH Zürich)

**Attachment:** `paper/main.pdf` (8-page standalone PDF)

**Subject:** Follow-up on skew corners: 6-line carry-positive 2^(-4*sqrt(log2 N)) bound, 2D Bregman wall (+ Lean 4)

---

Dear Prof. Green / Zach,

Following up on `corners-diamond` and `finite-corners-diamond`, I wanted to share a third companion 8-page note and Lean 4 formalization applying potential/barrier analysis to **skew corners** $\{(x,y),(x,y+d),(x+d,y')\}$ ($d \neq 0$):

1. **Carry-positive triangle $B_M$ (`paper/main.pdf`, Theorem 1.1; Lean 4 verified):** Because positive base-$M$ carries $c_j \in \{0, 1\}$ yield a non-negative summation-by-parts term $2\sum c_j(M x_{j-1} - x_j) \ge 0$ when $x_i \ge 1$, the admissible digit set expands from the optimal two-sided zero-carry area $1/3$ ($C = 4\sqrt{\log_2 3} \approx 5.0358$) to the full area-$1/2$ triangle $B_M$, giving
   $$s(N) \;\ge\; \frac{1}{4 n M^4}\left(\frac{M(M - 1)}{2}\right)^n \implies s(N) \;\ge\; \frac{1}{16}\,\frac{N^2}{\sqrt{\log_2 N}\cdot 2^{4\sqrt{\log_2 N}}} \quad (\forall N \ge 2^{250})$$
   (and $(\frac{1}{8}-o(1))$ asymptotically). This part is formally verified end-to-end in Lean 4.33.1 + Mathlib (`SkewCorners`, `leanchecker`-replayed, 0 `sorry`).
2. **Why $C_{\mathrm{skew}} = 4$ is a sharp Bregman barrier (Theorems 1.2, 1.4, 1.5):** We prove a 4-line Universal Sink Ceiling $|B| \le |G|(|G|+1)/2$ (sharply attained on $\mathbb{Z}_m$ by $B_{\mathrm{stair}}(m)$), a discrete mixed-difference curvature wall over $\mathbb{Z}$ forcing $\alpha \ge 4$, and an exact 2D Symmetric-Bregman Product Wall ($\mu_2 \le 1/4$) via a 12-line progression-slice / empty-gap proof that handles non-clique cross-diagonal interactions. An intriguing open question is whether an asymmetric lattice/Euclidean-ball construction (analogous to our corners work) can bypass the Bregman potential framework and break $C_{\mathrm{skew}} < 4$.

**Transparency & citation note:** We did not inspect the raw `.tex` source of Beker (`arXiv:2402.19169`) for Beker's exact numerical constant, so our verified comparisons are against standard product-Behrend ($4\sqrt{2}$) and two-sided zero-carry ($4\sqrt{\log_2 3}$). This work was prepared with AI assistance, is not yet peer-reviewed, and is still undergoing final human verification; the formal statements in `lean/Statements.lean` are purely Lean 4 kernel-verified, while the pen-and-paper ceiling and 2D wall proofs in `paper/main.pdf` (audited by `verify/verify_skew_corners.py`) remain subject to human review.

Repository: https://github.com/dhrstrijker/skew-corners-diamond (Zenodo DOI: [ZENODO_DOI_PLACEHOLDER])
Companion repositories: `corners-diamond` (https://doi.org/10.5281/zenodo.24733795) and `finite-corners-diamond` (https://doi.org/10.5281/zenodo.24733799).

Any feedback or pointers to prior constants for skew corners would be warmly welcomed.

Best regards,
Dylan Strijker

---

## 3. Draft Note for Shachar Lovett (Additive Combinatorics & TCS)

**Recipient (fill in current institutional email address from homepage / arXiv papers):**
- **Shachar Lovett** (UC San Diego)

**Attachment:** `paper/main.pdf` (8-page standalone PDF)

**Subject:** Elementary 2^(-4*sqrt(log2 N)) skew-corner lower bound, Bregman barrier, and Lean 4 formalization

---

Dear Prof. Lovett,

Given your recent work on quasipolynomial bounds for corners and related additive-combinatorial configurations, I am sharing a short 8-page preprint and Lean 4 formalization on lower bounds and potential barriers for **skew-corner-free** sets:

- **Carry-positive triangle construction (`paper/main.pdf`, Theorem 1.1; Lean 4 verified):** Using a 6-line summation-by-parts identity showing positive base-$M$ carries $c_j \in \{0, 1\}$ help rather than hurt on $B_M = \{1 \le a \le M-1,\ 0 \le b \le M-1-a\}$, we obtain $s(N) \ge \frac{1}{4 n M^4}(\frac{M(M-1)}{2})^n$ and explicitly $s(N) \ge \frac{1}{16} N^2 / (\sqrt{\log_2 N} \cdot 2^{4\sqrt{\log_2 N}})$ for all $N \ge 2^{250}$ ($C_{\mathrm{skew}} = 4$, improving standard product-Behrend $4\sqrt{2}$ and two-sided zero-carry $4\sqrt{\log_2 3}$; we note honestly that we did not inspect the raw `.tex` of Beker `arXiv:2402.19169` for Beker's exact constant).
- **Finite-group ceiling & 2D Bregman barrier (Theorems 1.2, 1.4, 1.5):** We prove the Universal Sink Ceiling $|B| \le |G|(|G|+1)/2$ on arbitrary finite abelian groups (attained on $\mathbb{Z}_m$ by $B_{\mathrm{stair}}(m)$, yielding $s(\mathbb{Z}_m^n) \ge \frac{1}{4 n m^4}(\frac{m(m+1)}{2})^n$), discrete mixed-difference curvature ($\alpha \ge 4$ over $\mathbb{Z}$), and an exact 2D Symmetric-Bregman Product Wall ($\mu_2 \le 1/4$).
- **Transparency & trust boundary:** Prepared with AI assistance, not yet peer-reviewed, and still undergoing final human review. The main carry-positive theorem and explicit $N \ge 2^{250}$ bound in `lean/Statements.lean` are verified purely by the Lean 4.33.1 kernel (`leanchecker`-replayed, zero `sorry`), while the pen-and-paper ceiling and 2D Bregman wall proofs (checked by `verify/verify_skew_corners.py`) remain subject to human review.

Repository: https://github.com/dhrstrijker/skew-corners-diamond (Zenodo DOI: [ZENODO_DOI_PLACEHOLDER])
Companion corners repositories: `corners-diamond` (https://doi.org/10.5281/zenodo.24733795) and `finite-corners-diamond` (https://doi.org/10.5281/zenodo.24733799).

I would be grateful for any comments or pointers to related literature.

Best regards,
Dylan Strijker
