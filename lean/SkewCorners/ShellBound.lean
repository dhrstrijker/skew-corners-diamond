import Mathlib
import SkewCorners.Defs
import SkewCorners.CarryProof

namespace SkewCorners

private lemma popoviciu_sum {α : Type*} (B : Finset α) (φ : α → ℝ) (L : ℝ)
    (hlo : ∀ b ∈ B, 0 ≤ φ b) (hhi : ∀ b ∈ B, φ b ≤ L) (hB : B.Nonempty) :
    let μ := (∑ b ∈ B, φ b) / (B.card : ℝ)
    ∑ b ∈ B, (φ b - μ) ^ 2 ≤ (B.card : ℝ) * (L ^ 2 / 4) := by
  intro μ
  have hcard_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hsum_φ : ∑ b ∈ B, φ b = (B.card : ℝ) * μ := by
    dsimp [μ]
    field_simp
  have hvar_id : ∑ b ∈ B, (φ b - μ) ^ 2 = (∑ b ∈ B, (φ b) ^ 2) - (B.card : ℝ) * μ ^ 2 := by
    have hexp : ∀ b ∈ B, (φ b - μ) ^ 2 = (φ b) ^ 2 - 2 * μ * φ b + μ ^ 2 := fun b _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hsum_φ]
    ring
  have hbound : ∑ b ∈ B, (φ b) ^ 2 ≤ L * ((B.card : ℝ) * μ) := by
    rw [← hsum_φ, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro b hb
    have h1 := hlo b hb
    have h2 := hhi b hb
    nlinarith
  rw [hvar_id]
  have hquad : L * μ - μ ^ 2 ≤ L ^ 2 / 4 := by
    have : (μ - L / 2) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith
  nlinarith

private lemma sum_sq_dev_piFinset {α : Type*} [DecidableEq α] (B : Finset α) (g : α → ℝ)
    (hzero : ∑ b ∈ B, g b = 0) :
    ∀ n : ℕ,
      (B.card : ℝ) * ∑ p ∈ Fintype.piFinset (fun _ : Fin n => B), (∑ i : Fin n, g (p i)) ^ 2 =
      (n : ℝ) * ((B.card : ℝ) ^ n) * (∑ b ∈ B, (g b) ^ 2) := by
  intro n
  induction n with
  | zero =>
    simp
  | succ k ih =>
    let e : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) :=
      { toFun := fun ⟨b, q⟩ => Fin.cons b q
        invFun := fun p => (p 0, fun i => p i.succ)
        left_inv := fun ⟨b, q⟩ => by
          ext
          · simp
          · simp
        right_inv := fun p => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j
            simp }
    have hmap : Fintype.piFinset (fun _ : Fin (k + 1) => B) =
        (B ×ˢ Fintype.piFinset (fun _ : Fin k => B)).map e.toEmbedding := by
      ext p
      simp only [Fintype.mem_piFinset, Finset.mem_map, Finset.mem_product,
        Equiv.coe_toEmbedding]
      constructor
      · intro hp
        refine ⟨(p 0, fun i => p i.succ), ⟨hp 0, fun i => hp i.succ⟩, ?_⟩
        exact e.right_inv p
      · rintro ⟨⟨b, q⟩, ⟨hb, hq⟩, rfl⟩ i
        refine Fin.cases ?_ ?_ i
        · simpa [e] using hb
        · intro j
          simpa [e] using hq j
    have hsum_eq :
        ∑ p ∈ Fintype.piFinset (fun _ : Fin (k + 1) => B), (∑ i : Fin (k + 1), g (p i)) ^ 2 =
        ∑ b ∈ B, ∑ q ∈ Fintype.piFinset (fun _ : Fin k => B),
          (g b + ∑ j : Fin k, g (q j)) ^ 2 := by
      rw [hmap, Finset.sum_map, Finset.sum_product]
      refine Finset.sum_congr rfl ?_
      intro b _
      refine Finset.sum_congr rfl ?_
      intro q _
      congr 1
      change ∑ i : Fin (k + 1), g (Fin.cons (α := fun _ => α) b q i) = g b + ∑ j : Fin k, g (q j)
      rw [Fin.sum_univ_succ]
      simp
    have hcard_k : ((Fintype.piFinset (fun _ : Fin k => B)).card : ℝ) = (B.card : ℝ) ^ k := by
      rw [Fintype.card_piFinset]
      simp
    have hexp :
        ∑ b ∈ B, ∑ q ∈ Fintype.piFinset (fun _ : Fin k => B),
          (g b + ∑ j : Fin k, g (q j)) ^ 2 =
        ((B.card : ℝ) ^ k) * (∑ b ∈ B, (g b) ^ 2) +
        (B.card : ℝ) * (∑ q ∈ Fintype.piFinset (fun _ : Fin k => B), (∑ j : Fin k, g (q j)) ^ 2) := by
      have hinner : ∀ b ∈ B,
          ∑ q ∈ Fintype.piFinset (fun _ : Fin k => B), (g b + ∑ j : Fin k, g (q j)) ^ 2 =
          ((B.card : ℝ) ^ k) * (g b) ^ 2 +
          2 * g b * (∑ q ∈ Fintype.piFinset (fun _ : Fin k => B), ∑ j : Fin k, g (q j)) +
          ∑ q ∈ Fintype.piFinset (fun _ : Fin k => B), (∑ j : Fin k, g (q j)) ^ 2 := by
        intro b _
        have hsq : ∀ q ∈ Fintype.piFinset (fun _ : Fin k => B),
            (g b + ∑ j : Fin k, g (q j)) ^ 2 =
            (g b) ^ 2 + 2 * g b * (∑ j : Fin k, g (q j)) + (∑ j : Fin k, g (q j)) ^ 2 :=
          fun q _ => by ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul, hcard_k, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid :
          ∑ b ∈ B, 2 * g b * (∑ q ∈ Fintype.piFinset (fun _ : Fin k => B), ∑ j : Fin k, g (q j)) = 0 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hzero]
        ring
      rw [hmid, add_zero]
    rw [hsum_eq, hexp, ih]
    push_cast
    rw [pow_succ']
    ring

private lemma iid_popoviciu_bound {α : Type*} [DecidableEq α] (B : Finset α) (φ : α → ℝ) (L : ℝ)
    (hlo : ∀ b ∈ B, 0 ≤ φ b) (hhi : ∀ b ∈ B, φ b ≤ L) (hB : B.Nonempty) (n : ℕ) :
    let μ := (∑ b ∈ B, φ b) / (B.card : ℝ)
    ∑ p ∈ Fintype.piFinset (fun _ : Fin n => B), ((∑ i : Fin n, φ (p i)) - (n : ℝ) * μ) ^ 2 ≤
      ((Fintype.piFinset (fun _ : Fin n => B)).card : ℝ) * ((n : ℝ) * (L ^ 2 / 4)) := by
  intro μ
  have hBpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hpop := popoviciu_sum B φ L hlo hhi hB
  have hzero : ∑ b ∈ B, (φ b - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp [μ]
    field_simp
    ring
  have hid := sum_sq_dev_piFinset B (fun b => φ b - μ) hzero n
  have hSc : ((Fintype.piFinset (fun _ : Fin n => B)).card : ℝ) = (B.card : ℝ) ^ n := by
    rw [Fintype.card_piFinset]
    simp
  have hrew : ∀ p : Fin n → α, (∑ i : Fin n, φ (p i)) - (n : ℝ) * μ = ∑ i : Fin n, (φ (p i) - μ) := by
    intro p
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hrew]
  have hmul : (B.card : ℝ) *
      (∑ p ∈ Fintype.piFinset (fun _ : Fin n => B), (∑ i : Fin n, (φ (p i) - μ)) ^ 2) ≤
      (B.card : ℝ) * (((Fintype.piFinset (fun _ : Fin n => B)).card : ℝ) * ((n : ℝ) * (L ^ 2 / 4))) := by
    rw [hid, hSc]
    have hnn : 0 ≤ (n : ℝ) * (B.card : ℝ) ^ n := by positivity
    have hstep := mul_le_mul_of_nonneg_left hpop hnn
    linarith
  exact le_of_mul_le_mul_left hmul hBpos

private lemma chebyshev_filter_card {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c t V : ℝ)
    (ht : 0 < t) (hvar : ∑ p ∈ S, (f p - c) ^ 2 ≤ (S.card : ℝ) * V) :
    ((S.filter (fun p => t ≤ |f p - c|)).card : ℝ) * t ^ 2 ≤ (S.card : ℝ) * V := by
  have h1 : ((S.filter (fun p => t ≤ |f p - c|)).card : ℝ) * t ^ 2 ≤
      ∑ p ∈ S.filter (fun p => t ≤ |f p - c|), (f p - c) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro p hp
    have hge : t ≤ |f p - c| := (Finset.mem_filter.mp hp).2
    have hsq : t ^ 2 ≤ |f p - c| ^ 2 := by nlinarith
    rwa [sq_abs] at hsq
  have h2 : ∑ p ∈ S.filter (fun p => t ≤ |f p - c|), (f p - c) ^ 2 ≤
      ∑ p ∈ S, (f p - c) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => sq_nonneg _)
  exact le_trans h1 (le_trans h2 hvar)

private lemma card_nat_in_open_interval (μ r : ℝ) (hr : 0 < r) (T : Finset ℕ)
    (hT : ∀ k ∈ T, |(k : ℝ) - μ| < r) :
    (T.card : ℝ) ≤ 2 * r + 1 := by
  let lo : ℤ := ⌈μ - r⌉
  let hi : ℤ := ⌊μ + r⌋
  have hsub : T.image (fun k : ℕ => (k : ℤ)) ⊆ Finset.Icc lo hi := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
    have hlt := abs_lt.mp (hT k hk)
    rw [Finset.mem_Icc]
    constructor
    · exact Int.ceil_le.mpr (by exact_mod_cast (show μ - r ≤ (k : ℝ) by linarith))
    · exact Int.le_floor.mpr (by exact_mod_cast (show (k : ℝ) ≤ μ + r by linarith))
  have hcard_eq : (T.image (fun k : ℕ => (k : ℤ))).card = T.card :=
    Finset.card_image_of_injective T Int.ofNat_injective
  have hle_nat : T.card ≤ (Finset.Icc lo hi).card := by
    rw [← hcard_eq]
    exact Finset.card_le_card hsub
  have hle_real : (T.card : ℝ) ≤ ((Finset.Icc lo hi).card : ℝ) := by exact_mod_cast hle_nat
  by_cases hord : lo ≤ hi
  · have hIcc : ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) - (lo : ℝ) + 1 := by
      have hcardZ : ((Finset.Icc lo hi).card : ℤ) = hi + 1 - lo := by
        rw [Int.card_Icc]
        omega
      have hcardR : ((Finset.Icc lo hi).card : ℝ) = ((hi + 1 - lo : ℤ) : ℝ) := by
        exact_mod_cast hcardZ
      rw [hcardR]
      push_cast
      ring
    have hlo_ge : μ - r ≤ (lo : ℝ) := Int.le_ceil (μ - r)
    have hhi_le : (hi : ℝ) ≤ μ + r := Int.floor_le (μ + r)
    linarith
  · have hemp : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty hord
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hle_real
    linarith

private lemma triBlock_nonempty (M : ℕ) (hM : 2 ≤ M) : (triBlock M).Nonempty := by
  refine ⟨(1, 0), ?_⟩
  exact (mem_triBlock_iff hM).mpr ⟨le_rfl, by omega⟩

private lemma var_potH_bound (M n : ℕ) (hM : 2 ≤ M) :
    let μ₁ := (∑ ab ∈ triBlock M, (ab.1 : ℝ) ^ 2) / ((triBlock M).card : ℝ)
    ∑ p ∈ triSeqs M n, ((potH n (fun i => (p i).1) : ℝ) - (n : ℝ) * μ₁) ^ 2 ≤
      ((triSeqs M n).card : ℝ) * ((n : ℝ) * (M : ℝ) ^ 4 / 4) := by
  intro μ₁
  have h := iid_popoviciu_bound (triBlock M) (fun ab => (ab.1 : ℝ) ^ 2) ((M : ℝ) ^ 2)
    (fun ab _ => sq_nonneg _)
    (fun ab hab => by
      have h1 : ab.1 < M := by have := (mem_triBlock_iff hM).mp hab; omega
      have h1R : (ab.1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_of_lt h1
      have h0R : (0 : ℝ) ≤ (ab.1 : ℝ) := Nat.cast_nonneg _
      nlinarith)
    (triBlock_nonempty M hM) n
  have hcast : ∀ p : Fin n → ℕ × ℕ, (potH n (fun i => (p i).1) : ℝ) = ∑ i : Fin n, ((p i).1 : ℝ) ^ 2 := by
    intro p
    unfold potH
    push_cast
    rfl
  simp_rw [hcast]
  have hrhs : (n : ℝ) * (((M : ℝ) ^ 2) ^ 2 / 4) = (n : ℝ) * (M : ℝ) ^ 4 / 4 := by ring
  rw [← hrhs]
  exact h

private lemma var_potG_bound (M n : ℕ) (hM : 2 ≤ M) :
    let μ₂ := (∑ ab ∈ triBlock M, (ab.1 : ℝ) * (ab.2 : ℝ)) / ((triBlock M).card : ℝ)
    ∑ p ∈ triSeqs M n, ((potG n (fun i => (p i).1) (fun i => (p i).2) : ℝ) - (n : ℝ) * μ₂) ^ 2 ≤
      ((triSeqs M n).card : ℝ) * ((n : ℝ) * (M : ℝ) ^ 4 / 64) := by
  intro μ₂
  have h := iid_popoviciu_bound (triBlock M) (fun ab => (ab.1 : ℝ) * (ab.2 : ℝ)) ((M : ℝ) ^ 2 / 4)
    (fun ab _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun ab hab => by
      have hsum : ab.1 + ab.2 ≤ M := by have := (mem_triBlock_iff hM).mp hab; omega
      have hsumR : (ab.1 : ℝ) + (ab.2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hsum
      have hsq : ((ab.1 : ℝ) - (ab.2 : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith)
    (triBlock_nonempty M hM) n
  have hcast : ∀ p : Fin n → ℕ × ℕ,
      (potG n (fun i => (p i).1) (fun i => (p i).2) : ℝ) = ∑ i : Fin n, ((p i).1 : ℝ) * ((p i).2 : ℝ) := by
    intro p
    unfold potG
    push_cast
    rfl
  simp_rw [hcast]
  have hrhs : (n : ℝ) * (((M : ℝ) ^ 2 / 4) ^ 2 / 4) = (n : ℝ) * (M : ℝ) ^ 4 / 64 := by ring
  rw [← hrhs]
  exact h

private lemma box_count_bound (M n : ℕ) (hM : 2 ≤ M) (hn : 1 ≤ n) :
    let r₁ : ℝ := Real.sqrt (n : ℝ) * (M : ℝ) ^ 2
    let r₂ : ℝ := Real.sqrt (n : ℝ) * (M : ℝ) ^ 2 / 4
    (2 * r₁ + 1) * (2 * r₂ + 1) ≤ 2 * (n : ℝ) * (M : ℝ) ^ 4 := by
  intro r₁ r₂
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hn_real
  have hr₁_ge : (4 : ℝ) ≤ r₁ := by dsimp [r₁]; nlinarith
  have hr₁_sq : r₁ ^ 2 = (n : ℝ) * (M : ℝ) ^ 4 := by
    dsimp [r₁]
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hr₂_eq : 2 * r₂ = r₁ / 2 := by dsimp [r₁, r₂]; ring
  rw [hr₂_eq, mul_assoc, ← hr₁_sq]
  nlinarith

/-- Finite-`N` Popoviciu-Chebyshev shell bound: for all `M ≥ 2`, `n ≥ 1`, `M^n ≤ N`,
there exists a skew-corner-free subset `A ⊆ [0, N)^2` of size at least
`(M(M-1)/2)^n / (4 n M^4)`. -/
theorem skew_corners_finite_bound (M n N : ℕ) (hM : 2 ≤ M) (hn : 1 ≤ n) (hMN : M ^ n ≤ N) :
    ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧ SkewCornerFree A ∧
      (((M : ℝ) * ((M : ℝ) - 1) / 2) ^ n) / (4 * (n : ℝ) * (M : ℝ) ^ 4) ≤ (A.card : ℝ) := by
  set S : Finset (Fin n → ℕ × ℕ) := triSeqs M n
  have hS_card : (S.card : ℝ) = ((M : ℝ) * ((M : ℝ) - 1) / 2) ^ n := by
    have hc : S.card = (triBlock M).card ^ n := by
      rw [show S = triSeqs M n from rfl, triSeqs, Fintype.card_piFinset]
      simp
    rw [hc, Nat.cast_pow, card_triBlock_real M (by omega)]
  have hM_real : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set μ₁ : ℝ := (∑ ab ∈ triBlock M, (ab.1 : ℝ) ^ 2) / ((triBlock M).card : ℝ)
  set μ₂ : ℝ := (∑ ab ∈ triBlock M, (ab.1 : ℝ) * (ab.2 : ℝ)) / ((triBlock M).card : ℝ)
  set f₁ : (Fin n → ℕ × ℕ) → ℝ := fun p => (potH n (fun i => (p i).1) : ℝ)
  set f₂ : (Fin n → ℕ × ℕ) → ℝ := fun p => (potG n (fun i => (p i).1) (fun i => (p i).2) : ℝ)
  set r₁ : ℝ := Real.sqrt (n : ℝ) * (M : ℝ) ^ 2
  set r₂ : ℝ := Real.sqrt (n : ℝ) * (M : ℝ) ^ 2 / 4
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₂_pos : 0 < r₂ := by positivity
  have hr₁_sq : r₁ ^ 2 = (n : ℝ) * (M : ℝ) ^ 4 := by
    rw [show r₁ = Real.sqrt (n : ℝ) * (M : ℝ) ^ 2 from rfl, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
    ring
  have hr₂_sq : r₂ ^ 2 = (n : ℝ) * (M : ℝ) ^ 4 / 16 := by
    rw [show r₂ = Real.sqrt (n : ℝ) * (M : ℝ) ^ 2 / 4 from rfl, div_pow, mul_pow,
      Real.sq_sqrt (le_of_lt hn_pos)]
    ring
  set Bad₁ := S.filter (fun p => r₁ ≤ |f₁ p - (n : ℝ) * μ₁|)
  set Bad₂ := S.filter (fun p => r₂ ≤ |f₂ p - (n : ℝ) * μ₂|)
  set Good := S.filter (fun p => |f₁ p - (n : ℝ) * μ₁| < r₁ ∧ |f₂ p - (n : ℝ) * μ₂| < r₂)
  have hBad₁ : (Bad₁.card : ℝ) ≤ (S.card : ℝ) / 4 := by
    have h := chebyshev_filter_card S f₁ ((n : ℝ) * μ₁) r₁ ((n : ℝ) * (M : ℝ) ^ 4 / 4) hr₁_pos
      (var_potH_bound M n hM)
    rw [hr₁_sq] at h
    have hpos : 0 < (n : ℝ) * (M : ℝ) ^ 4 := by positivity
    nlinarith
  have hBad₂ : (Bad₂.card : ℝ) ≤ (S.card : ℝ) / 4 := by
    have h := chebyshev_filter_card S f₂ ((n : ℝ) * μ₂) r₂ ((n : ℝ) * (M : ℝ) ^ 4 / 64) hr₂_pos
      (var_potG_bound M n hM)
    rw [hr₂_sq] at h
    have hpos : 0 < (n : ℝ) * (M : ℝ) ^ 4 := by positivity
    nlinarith
  have hGood_card : (S.card : ℝ) / 2 ≤ (Good.card : ℝ) := by
    have hcov : S ⊆ Good ∪ (Bad₁ ∪ Bad₂) := by
      intro p hp
      simp only [Good, Bad₁, Bad₂, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : |f₁ p - (n : ℝ) * μ₁| < r₁
      · by_cases h2 : |f₂ p - (n : ℝ) * μ₂| < r₂
        · exact Or.inl ⟨hp, h1, h2⟩
        · exact Or.inr (Or.inr ⟨hp, not_lt.mp h2⟩)
      · exact Or.inr (Or.inl ⟨hp, not_lt.mp h1⟩)
    have hle : S.card ≤ Good.card + Bad₁.card + Bad₂.card := by
      calc
        S.card ≤ (Good ∪ (Bad₁ ∪ Bad₂)).card := Finset.card_le_card hcov
        _ ≤ Good.card + (Bad₁ ∪ Bad₂).card := Finset.card_union_le _ _
        _ ≤ Good.card + (Bad₁.card + Bad₂.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ = Good.card + Bad₁.card + Bad₂.card := by omega
    have hleR : (S.card : ℝ) ≤ (Good.card : ℝ) + (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by
      exact_mod_cast hle
    linarith
  set shellKey : (Fin n → ℕ × ℕ) → ℕ × ℕ :=
    fun p => (potH n (fun i => (p i).1), potG n (fun i => (p i).1) (fun i => (p i).2))
  set T₁ : Finset ℕ := Good.image (fun p => (shellKey p).1)
  set T₂ : Finset ℕ := Good.image (fun p => (shellKey p).2)
  set Keys : Finset (ℕ × ℕ) := Good.image shellKey
  have hT₁ : (T₁.card : ℝ) ≤ 2 * r₁ + 1 := by
    refine card_nat_in_open_interval ((n : ℝ) * μ₁) r₁ hr₁_pos T₁ ?_
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2.1
  have hT₂ : (T₂.card : ℝ) ≤ 2 * r₂ + 1 := by
    refine card_nat_in_open_interval ((n : ℝ) * μ₂) r₂ hr₂_pos T₂ ?_
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2.2
  have hKeys_card : (Keys.card : ℝ) ≤ 2 * (n : ℝ) * (M : ℝ) ^ 4 := by
    have hsub : Keys ⊆ T₁ ×ˢ T₂ := by
      intro kv hkv
      rcases Finset.mem_image.mp hkv with ⟨p, hp, rfl⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    have hle1 : (Keys.card : ℝ) ≤ (T₁.card : ℝ) * (T₂.card : ℝ) := by
      have : Keys.card ≤ (T₁ ×ˢ T₂).card := Finset.card_le_card hsub
      rw [Finset.card_product] at this
      exact_mod_cast this
    have hle2 : (T₁.card : ℝ) * (T₂.card : ℝ) ≤ (2 * r₁ + 1) * (2 * r₂ + 1) :=
      mul_le_mul hT₁ hT₂ (Nat.cast_nonneg _) (by positivity)
    exact le_trans (le_trans hle1 hle2) (box_count_bound M n hM hn)
  have hGood_nonempty : Good.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by
      rw [hS_card]
      have : (0 : ℝ) < (M : ℝ) * ((M : ℝ) - 1) / 2 := by nlinarith
      exact pow_pos this n
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hGood_card
    linarith
  have hKeys_nonempty : Keys.Nonempty := hGood_nonempty.image shellKey
  have hsum_fibers : ∑ kv ∈ Keys, (Good.filter (fun p => shellKey p = kv)).card = Good.card :=
    (Finset.card_eq_sum_card_fiberwise (f := shellKey) (s := Good) (t := Keys)
      (fun p hp => Finset.mem_image_of_mem shellKey hp)).symm
  obtain ⟨⟨R₁, R₂⟩, _, hR_max⟩ :=
    Finset.exists_max_image Keys (fun kv => (Good.filter (fun p => shellKey p = kv)).card)
      hKeys_nonempty
  have hfiber_ge : (Good.card : ℝ) ≤
      (Keys.card : ℝ) * ((Good.filter (fun p => shellKey p = (R₁, R₂))).card : ℝ) := by
    have hnat : Good.card ≤ Keys.card * (Good.filter (fun p => shellKey p = (R₁, R₂))).card := by
      rw [← hsum_fibers]
      calc
        ∑ kv ∈ Keys, (Good.filter (fun p => shellKey p = kv)).card
            ≤ ∑ _kv ∈ Keys, (Good.filter (fun p => shellKey p = (R₁, R₂))).card :=
              Finset.sum_le_sum (fun kv hkv => hR_max kv hkv)
        _ = Keys.card * (Good.filter (fun p => shellKey p = (R₁, R₂))).card := by
              rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  set A : Finset (ℕ × ℕ) := triShell M n R₁ R₂
  have hA_card_ge : (Good.filter (fun p => shellKey p = (R₁, R₂))).card ≤ A.card := by
    set F := S.filter (fun p => potH n (fun i => (p i).1) = R₁ ∧
      potG n (fun i => (p i).1) (fun i => (p i).2) = R₂)
    have hsub : Good.filter (fun p => shellKey p = (R₁, R₂)) ⊆ F := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpG, hpK⟩
      have hpS : p ∈ S := (Finset.mem_filter.mp hpG).1
      exact Finset.mem_filter.mpr ⟨hpS, congrArg Prod.fst hpK, congrArg Prod.snd hpK⟩
    have hF_inj : Set.InjOn (encodePair M n) (F : Set (Fin n → ℕ × ℕ)) :=
      (encodePair_injOn M n hM).mono (Finset.filter_subset _ _)
    have hA_eq : A.card = F.card := Finset.card_image_of_injOn hF_inj
    rw [hA_eq]
    exact Finset.card_le_card hsub
  refine ⟨A, triShell_subset_square M n R₁ R₂ N hM hMN, triShell_skewCornerFree M n R₁ R₂ hM, ?_⟩
  have hA_card_geR : ((Good.filter (fun p => shellKey p = (R₁, R₂))).card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast hA_card_ge
  have hden_pos : (0 : ℝ) < 4 * (n : ℝ) * (M : ℝ) ^ 4 := by positivity
  rw [div_le_iff₀ hden_pos, ← hS_card]
  have hstep1 : (S.card : ℝ) / 2 ≤ (Keys.card : ℝ) * (A.card : ℝ) := by
    calc
      (S.card : ℝ) / 2 ≤ (Good.card : ℝ) := hGood_card
      _ ≤ (Keys.card : ℝ) * ((Good.filter (fun p => shellKey p = (R₁, R₂))).card : ℝ) := hfiber_ge
      _ ≤ (Keys.card : ℝ) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_left hA_card_geR (Nat.cast_nonneg _)
  have hstep2 : (Keys.card : ℝ) * (A.card : ℝ) ≤ (2 * (n : ℝ) * (M : ℝ) ^ 4) * (A.card : ℝ) :=
    mul_le_mul_of_nonneg_right hKeys_card (Nat.cast_nonneg _)
  linarith

end SkewCorners
