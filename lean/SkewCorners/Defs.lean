import Mathlib

namespace SkewCorners

/-- A finite subset `A` of `ℕ × ℕ` is skew-corner-free if it contains no triple
`(x, y), (x, y + d), (x + d, y')` with nonzero integer shift `d : ℤ` (covering both
positive and negative shifts) and arbitrary second coordinate `y'`. -/
def SkewCornerFree (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ (x y y' : ℕ) (d : ℤ), d ≠ 0 →
    ∀ (x₁ y₁ : ℕ), (x₁ : ℤ) = (x : ℤ) + d → (y₁ : ℤ) = (y : ℤ) + d →
      ¬ ((x, y) ∈ A ∧ (x, y₁) ∈ A ∧ (x₁, y') ∈ A)

/-- The carry-positive digit triangle `B_M = {(a, b) : 1 ≤ a ≤ M - 1, 0 ≤ b ≤ M - 1 - a}`. -/
def triBlock (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (M - 1) ×ˢ Finset.range M).filter (fun ab => ab.1 + ab.2 ≤ M - 1)

/-- Base-`M` evaluation of an `n`-digit vector `d : Fin n → ℕ`. -/
def baseVal (M n : ℕ) (d : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, d i * M ^ (i : ℕ)

/-- Base-`M` encoding of a sequence of `n` digit pairs into `ℕ × ℕ`. -/
def encodePair (M n : ℕ) (p : Fin n → ℕ × ℕ) : ℕ × ℕ :=
  (baseVal M n (fun i => (p i).1), baseVal M n (fun i => (p i).2))

/-- First shell potential `H(x) = ∑ x_i^2`. -/
def potH (n : ℕ) (x : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Second shell potential `G(x, y) = ∑ x_i * y_i`. -/
def potG (n : ℕ) (x y : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, x i * y i

/-- All `n`-tuples of digit pairs drawn from `triBlock M`. -/
def triSeqs (M n : ℕ) : Finset (Fin n → ℕ × ℕ) :=
  Fintype.piFinset (fun _ : Fin n => triBlock M)

/-- The `(R₁, R₂)` potential shell of `triSeqs M n` encoded into `ℕ × ℕ`. -/
def triShell (M n R₁ R₂ : ℕ) : Finset (ℕ × ℕ) :=
  ((triSeqs M n).filter (fun p =>
      potH n (fun i => (p i).1) = R₁ ∧
      potG n (fun i => (p i).1) (fun i => (p i).2) = R₂)).image (encodePair M n)

lemma mem_triBlock_iff {M a b : ℕ} (hM : 2 ≤ M) :
    (a, b) ∈ triBlock M ↔ 1 ≤ a ∧ a + b ≤ M - 1 := by
  unfold triBlock
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  omega

private lemma card_triBlock_succ (M : ℕ) (hM : 1 ≤ M) :
    (triBlock (M + 1)).card = (triBlock M).card + M := by
  have hdisj : Disjoint (triBlock M) ((Finset.Icc 1 M).image (fun a => (a, M - a))) := by
    rw [Finset.disjoint_left]
    intro ab hab himg
    unfold triBlock at hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hab
    rcases Finset.mem_image.mp himg with ⟨a, ha, rfl⟩
    simp only [Finset.mem_Icc] at ha
    omega
  have hunion : triBlock (M + 1) = triBlock M ∪ (Finset.Icc 1 M).image (fun a => (a, M - a)) := by
    ext ⟨a, b⟩
    unfold triBlock
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_range, Finset.mem_image]
    constructor
    · intro h
      by_cases hsum : a + b = M
      · right
        refine ⟨a, ⟨h.1.1.1, by omega⟩, ?_⟩
        exact Prod.ext rfl (by omega)
      · left
        refine ⟨⟨⟨h.1.1.1, by omega⟩, by omega⟩, by omega⟩
    · rintro (h | ⟨a', ha', hpair⟩)
      · refine ⟨⟨⟨h.1.1.1, by omega⟩, by omega⟩, by omega⟩
      · cases hpair
        refine ⟨⟨⟨ha'.1, by omega⟩, by omega⟩, by omega⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective]
  · simp only [Nat.card_Icc]
    omega
  · intro a₁ a₂ h
    exact congrArg Prod.fst h

lemma card_triBlock_mul_two (M : ℕ) (hM : 1 ≤ M) :
    2 * (triBlock M).card = M * (M - 1) := by
  induction M with
  | zero => omega
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · rw [card_triBlock_succ k hk]
      have hih := ih hk
      have hmul : 2 * ((triBlock k).card + k) = 2 * (triBlock k).card + 2 * k := by ring
      rw [hmul, hih]
      cases k with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
    · have hk0 : k = 0 := by omega
      subst hk0
      have hemp : triBlock 1 = ∅ := by
        ext ⟨a, b⟩
        unfold triBlock
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
          Finset.notMem_empty, iff_false]
        omega
      rw [hemp]
      simp

lemma card_triBlock_real (M : ℕ) (hM : 1 ≤ M) :
    ((triBlock M).card : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  have h := card_triBlock_mul_two M hM
  have hR : (2 : ℝ) * ((triBlock M).card : ℝ) = (M : ℝ) * ((M - 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub hM, Nat.cast_one] at hR
  linarith

lemma baseVal_lt (M n : ℕ) (d : Fin n → ℕ) (hd : ∀ i, d i < M) :
    baseVal M n d < M ^ n := by
  induction n with
  | zero =>
    unfold baseVal
    simp
  | succ k ih =>
    unfold baseVal
    rw [Fin.sum_univ_castSucc]
    have hlt : baseVal M k (fun i : Fin k => d i.castSucc) < M ^ k :=
      ih (fun i => d i.castSucc) (fun i => hd i.castSucc)
    have hlast : d (Fin.last k) < M := hd (Fin.last k)
    have hlast_le : d (Fin.last k) + 1 ≤ M := hlast
    unfold baseVal at hlt
    simp only [Fin.val_castSucc, Fin.val_last] at hlt ⊢
    calc
      (∑ x : Fin k, d x.castSucc * M ^ (x : ℕ)) + d (Fin.last k) * M ^ k
          < M ^ k + d (Fin.last k) * M ^ k := Nat.add_lt_add_right hlt _
      _ = (d (Fin.last k) + 1) * M ^ k := by ring
      _ ≤ M * M ^ k := Nat.mul_le_mul_right (M ^ k) hlast_le
      _ = M ^ (k + 1) := by rw [pow_succ']

lemma baseVal_injective (M n : ℕ) (d₁ d₂ : Fin n → ℕ)
    (h₁ : ∀ i, d₁ i < M) (h₂ : ∀ i, d₂ i < M)
    (heq : baseVal M n d₁ = baseVal M n d₂) : d₁ = d₂ := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    let r₁ : ℕ := baseVal M k (fun i : Fin k => d₁ i.castSucc)
    let r₂ : ℕ := baseVal M k (fun i : Fin k => d₂ i.castSucc)
    have hr₁ : r₁ < M ^ k := baseVal_lt M k _ (fun i => h₁ i.castSucc)
    have hr₂ : r₂ < M ^ k := baseVal_lt M k _ (fun i => h₂ i.castSucc)
    have heq' : r₁ + d₁ (Fin.last k) * M ^ k = r₂ + d₂ (Fin.last k) * M ^ k := by
      unfold baseVal at heq
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
      simp only [Fin.val_castSucc, Fin.val_last] at heq
      exact heq
    have hlast_eq : d₁ (Fin.last k) = d₂ (Fin.last k) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (d₁ (Fin.last k) + 1) * M ^ k ≤ d₂ (Fin.last k) * M ^ k :=
          Nat.mul_le_mul_right (M ^ k) hlt
        nlinarith
      · have h1 : (d₂ (Fin.last k) + 1) * M ^ k ≤ d₁ (Fin.last k) * M ^ k :=
          Nat.mul_le_mul_right (M ^ k) hgt
        nlinarith
    have hlow_eq : r₁ = r₂ := by
      rw [hlast_eq] at heq'
      omega
    have hlow : (fun i : Fin k => d₁ i.castSucc) = (fun i : Fin k => d₂ i.castSucc) :=
      ih _ _ (fun i => h₁ i.castSucc) (fun i => h₂ i.castSucc) hlow_eq
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun hlow j) i
    exact hlast_eq

lemma mem_triSeqs_bounds {M n : ℕ} (hM : 2 ≤ M) {p : Fin n → ℕ × ℕ}
    (hp : p ∈ triSeqs M n) (i : Fin n) :
    1 ≤ (p i).1 ∧ (p i).1 + (p i).2 ≤ M - 1 ∧ (p i).1 < M ∧ (p i).2 < M := by
  unfold triSeqs at hp
  rw [Fintype.mem_piFinset] at hp
  have hi := (mem_triBlock_iff hM).mp (hp i)
  refine ⟨hi.1, hi.2, by omega, by omega⟩

lemma encodePair_injOn (M n : ℕ) (hM : 2 ≤ M) :
    Set.InjOn (encodePair M n) (triSeqs M n : Set (Fin n → ℕ × ℕ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  unfold encodePair at heq
  have h1 : baseVal M n (fun i => (p₁ i).1) = baseVal M n (fun i => (p₂ i).1) :=
    congrArg Prod.fst heq
  have h2 : baseVal M n (fun i => (p₁ i).2) = baseVal M n (fun i => (p₂ i).2) :=
    congrArg Prod.snd heq
  have hx := baseVal_injective M n _ _
    (fun i => (mem_triSeqs_bounds hM hp₁ i).2.2.1)
    (fun i => (mem_triSeqs_bounds hM hp₂ i).2.2.1) h1
  have hy := baseVal_injective M n _ _
    (fun i => (mem_triSeqs_bounds hM hp₁ i).2.2.2)
    (fun i => (mem_triSeqs_bounds hM hp₂ i).2.2.2) h2
  funext i
  exact Prod.ext (congrFun hx i) (congrFun hy i)

lemma triShell_subset_square (M n R₁ R₂ N : ℕ) (hM : 2 ≤ M) (hMN : M ^ n ≤ N) :
    triShell M n R₁ R₂ ⊆ Finset.range N ×ˢ Finset.range N := by
  intro uv huv
  unfold triShell at huv
  rcases Finset.mem_image.mp huv with ⟨p, hp, rfl⟩
  have hpS : p ∈ triSeqs M n := (Finset.mem_filter.mp hp).1
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
  unfold encodePair
  constructor
  · exact lt_of_lt_of_le (baseVal_lt M n _ (fun i => (mem_triSeqs_bounds hM hpS i).2.2.1)) hMN
  · exact lt_of_lt_of_le (baseVal_lt M n _ (fun i => (mem_triSeqs_bounds hM hpS i).2.2.2)) hMN

end SkewCorners
