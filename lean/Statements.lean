import SkewCorners

/-!
Statement pins for SkewCorners.

Every headline definition and theorem of `SkewCorners` is restated here by hand with explicit
root-qualified Mathlib names and no open namespaces. Compiling `lake env lean Statements.lean`
with zero output confirms that the kernel-checked types in `SkewCorners` are definitionally
equal to the exact mathematical statements below.
-/

example (A : Finset (ℕ × ℕ)) :
    SkewCorners.SkewCornerFree A ↔
      ∀ (x y y' : ℕ) (d : ℤ), d ≠ 0 →
        ∀ (x₁ y₁ : ℕ), (x₁ : ℤ) = (x : ℤ) + d → (y₁ : ℤ) = (y : ℤ) + d →
          ¬ ((x, y) ∈ A ∧ (x, y₁) ∈ A ∧ (x₁, y') ∈ A) :=
  Iff.rfl

example (M : ℕ) :
    SkewCorners.triBlock M =
      (Finset.Icc 1 (M - 1) ×ˢ Finset.range M).filter (fun ab => ab.1 + ab.2 ≤ M - 1) :=
  rfl

example (M n : ℕ) (d : Fin n → ℕ) :
    SkewCorners.baseVal M n d = ∑ i : Fin n, d i * M ^ (i : ℕ) :=
  rfl

example (M n : ℕ) (p : Fin n → ℕ × ℕ) :
    SkewCorners.encodePair M n p =
      (SkewCorners.baseVal M n (fun i => (p i).1), SkewCorners.baseVal M n (fun i => (p i).2)) :=
  rfl

example (n : ℕ) (x : Fin n → ℕ) :
    SkewCorners.potH n x = ∑ i : Fin n, (x i) ^ 2 :=
  rfl

example (n : ℕ) (x y : Fin n → ℕ) :
    SkewCorners.potG n x y = ∑ i : Fin n, x i * y i :=
  rfl

example (M n : ℕ) :
    SkewCorners.triSeqs M n = Fintype.piFinset (fun _ : Fin n => SkewCorners.triBlock M) :=
  rfl

example (M n R₁ R₂ : ℕ) :
    SkewCorners.triShell M n R₁ R₂ =
      ((SkewCorners.triSeqs M n).filter (fun p =>
        SkewCorners.potH n (fun i => (p i).1) = R₁ ∧
        SkewCorners.potG n (fun i => (p i).1) (fun i => (p i).2) = R₂)).image
          (SkewCorners.encodePair M n) :=
  rfl

/-- Every potential shell of the carry-positive digit triangle is skew-corner-free. -/
example :
    ∀ (M n R₁ R₂ : ℕ), 2 ≤ M →
      SkewCorners.SkewCornerFree (SkewCorners.triShell M n R₁ R₂) :=
  @SkewCorners.triShell_skewCornerFree

/-- Exact finite-`N` Popoviciu-Chebyshev shell bound for all `M ≥ 2`, `n ≥ 1`, `M^n ≤ N`. -/
example :
    ∀ (M n N : ℕ), 2 ≤ M → 1 ≤ n → M ^ n ≤ N →
      ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧
        SkewCorners.SkewCornerFree A ∧
        (((M : ℝ) * ((M : ℝ) - 1) / 2) ^ n) / (4 * (n : ℝ) * (M : ℝ) ^ 4) ≤ (A.card : ℝ) :=
  @SkewCorners.skew_corners_finite_bound

/-- Explicit non-asymptotic bound with prefactor `1/16` for all `N ≥ 2^250`. -/
example :
    ∀ (N : ℕ), 2 ^ 250 ≤ N →
      ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧
        SkewCorners.SkewCornerFree A ∧
        (1 / 16 : ℝ) * (N : ℝ) ^ 2 /
          (Real.sqrt (Real.logb 2 (N : ℝ)) * (2 : ℝ) ^ (4 * Real.sqrt (Real.logb 2 (N : ℝ)))) ≤
          (A.card : ℝ) :=
  @SkewCorners.skew_corners_explicit_bound

/-- Asymptotic bound with exponent `4 + ε` for every `ε > 0`. -/
example :
    ∀ (ε : ℝ), 0 < ε →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧
          SkewCorners.SkewCornerFree A ∧
          (N : ℝ) ^ 2 / (2 : ℝ) ^ ((4 + ε) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (A.card : ℝ) :=
  @SkewCorners.skew_corners_asymptotic

/-- Strict exponent beat over the two-sided zero-carry constant (`4 < 4 √(log₂ 3)`). -/
example : (4 : ℝ) < 4 * Real.sqrt (Real.logb 2 3) :=
  @SkewCorners.beats_e9_exponent

/-- Strict exponent beat over the standard product-Behrend constant (`4 < 4 √2`). -/
example : (4 : ℝ) < 4 * Real.sqrt 2 :=
  @SkewCorners.beats_beker_exponent

/-- Strict asymptotic domination over the two-sided zero-carry bound for all sufficiently large `N`. -/
example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧
        SkewCorners.SkewCornerFree A ∧
        (N : ℝ) ^ 2 / (2 : ℝ) ^ ((4 * Real.sqrt (Real.logb 2 3)) * Real.sqrt (Real.logb 2 (N : ℝ))) <
          (A.card : ℝ) :=
  @SkewCorners.beats_e9_asymptotic
