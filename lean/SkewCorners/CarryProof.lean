import Mathlib
import SkewCorners.Defs

namespace SkewCorners

private def tailCarry (M n : ℕ) (δ : Fin n → ℤ) (k : ℕ) : ℤ :=
  - ∑ i : Fin n, if k ≤ (i : ℕ) then δ i * (M : ℤ) ^ ((i : ℕ) - k) else 0

private lemma tailCarry_zero (M n : ℕ) (δ : Fin n → ℤ)
    (hsum : ∑ i : Fin n, δ i * (M : ℤ) ^ (i : ℕ) = 0) :
    tailCarry M n δ 0 = 0 := by
  unfold tailCarry
  simp [hsum]

private lemma tailCarry_end (M n : ℕ) (δ : Fin n → ℤ) :
    tailCarry M n δ n = 0 := by
  unfold tailCarry
  have hzero : ∀ i : Fin n, ¬ (n ≤ (i : ℕ)) := fun i => Nat.not_le.mpr i.isLt
  simp [hzero]

private lemma tailCarry_rec (M n : ℕ) (δ : Fin n → ℤ) (k : Fin n) :
    (M : ℤ) * tailCarry M n δ ((k : ℕ) + 1) = δ k + tailCarry M n δ (k : ℕ) := by
  unfold tailCarry
  have hsplit :
      (∑ i : Fin n, if (k : ℕ) ≤ (i : ℕ) then δ i * (M : ℤ) ^ ((i : ℕ) - (k : ℕ)) else 0) =
      δ k + (M : ℤ) * (∑ i : Fin n,
        if (k : ℕ) + 1 ≤ (i : ℕ) then δ i * (M : ℤ) ^ ((i : ℕ) - ((k : ℕ) + 1)) else 0) := by
    rw [Finset.mul_sum]
    have hmem : k ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ k
    rw [← Finset.add_sum_erase _ _ hmem]
    have hdiag : (if (k : ℕ) ≤ (k : ℕ) then δ k * (M : ℤ) ^ ((k : ℕ) - (k : ℕ)) else 0) = δ k := by
      simp
    rw [hdiag]
    congr 1
    rw [← Finset.add_sum_erase _ _ hmem]
    have hdiag2 : (M : ℤ) * (if (k : ℕ) + 1 ≤ (k : ℕ) then
        δ k * (M : ℤ) ^ ((k : ℕ) - ((k : ℕ) + 1)) else 0) = 0 := by
      simp
    rw [hdiag2, zero_add]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hne : (i : ℕ) ≠ (k : ℕ) := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
    by_cases hle : (k : ℕ) ≤ (i : ℕ)
    · have hlt : (k : ℕ) + 1 ≤ (i : ℕ) := by omega
      rw [if_pos hle, if_pos hlt]
      have hexp : (i : ℕ) - (k : ℕ) = ((i : ℕ) - ((k : ℕ) + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    · have hnlt : ¬ ((k : ℕ) + 1 ≤ (i : ℕ)) := by omega
      rw [if_neg hle, if_neg hnlt, mul_zero]
  linarith

private lemma tailCarry_bounds (M n : ℕ) (hM : 2 ≤ M)
    (x y y₂ x' : Fin n → ℕ)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ M - 1)
    (hx' : ∀ i, 1 ≤ x' i ∧ x' i ≤ M - 1)
    (hy : ∀ i, y i ≤ M - 1)
    (hxy₂ : ∀ i, x i + y₂ i ≤ M - 1)
    (hsum : ∑ i : Fin n, (((x' i : ℤ) - (x i : ℤ)) - ((y₂ i : ℤ) - (y i : ℤ))) * (M : ℤ) ^ (i : ℕ) = 0) :
    ∀ k : ℕ, k ≤ n →
      0 ≤ tailCarry M n (fun i => ((x' i : ℤ) - (x i : ℤ)) - ((y₂ i : ℤ) - (y i : ℤ))) k ∧
      tailCarry M n (fun i => ((x' i : ℤ) - (x i : ℤ)) - ((y₂ i : ℤ) - (y i : ℤ))) k ≤ 1 := by
  set δ : Fin n → ℤ := fun i => ((x' i : ℤ) - (x i : ℤ)) - ((y₂ i : ℤ) - (y i : ℤ))
  intro k
  induction k with
  | zero =>
    intro _
    rw [tailCarry_zero M n δ hsum]
    omega
  | succ m ih =>
    intro hm
    have hmlt : m < n := by omega
    have hprev := ih (by omega)
    let j : Fin n := ⟨m, hmlt⟩
    have hrec := tailCarry_rec M n δ j
    have hM_int : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    have hx_lo : (1 : ℤ) ≤ (x j : ℤ) := by exact_mod_cast (hx j).1
    have hx'_lo : (1 : ℤ) ≤ (x' j : ℤ) := by exact_mod_cast (hx' j).1
    have hx'_hi : (x' j : ℤ) ≤ (M : ℤ) - 1 := by
      have := (hx' j).2; omega
    have hy_hi : (y j : ℤ) ≤ (M : ℤ) - 1 := by
      have := hy j; omega
    have hy_lo : (0 : ℤ) ≤ (y j : ℤ) := Int.natCast_nonneg _
    have hy₂_lo : (0 : ℤ) ≤ (y₂ j : ℤ) := Int.natCast_nonneg _
    have hxy₂_hi : (x j : ℤ) + (y₂ j : ℤ) ≤ (M : ℤ) - 1 := by
      have := hxy₂ j; omega
    have hδ_lo : 2 - (M : ℤ) ≤ δ j := by
      change 2 - (M : ℤ) ≤ ((x' j : ℤ) - (x j : ℤ)) - ((y₂ j : ℤ) - (y j : ℤ))
      linarith
    have hδ_hi : δ j ≤ 2 * (M : ℤ) - 3 := by
      change ((x' j : ℤ) - (x j : ℤ)) - ((y₂ j : ℤ) - (y j : ℤ)) ≤ 2 * (M : ℤ) - 3
      linarith
    have hMc_lo : -(M : ℤ) < (M : ℤ) * tailCarry M n δ (m + 1) := by
      have : (j : ℕ) = m := rfl
      rw [this] at hrec
      linarith
    have hMc_hi : (M : ℤ) * tailCarry M n δ (m + 1) < 2 * (M : ℤ) := by
      have : (j : ℕ) = m := rfl
      rw [this] at hrec
      linarith
    constructor <;> nlinarith

private lemma sum_by_parts_nonneg (M n : ℕ) (hM : 2 ≤ M)
    (x : Fin n → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ M - 1)
    (c : ℕ → ℤ) (hc0 : c 0 = 0) (hcn : c n = 0) (hc_nonneg : ∀ k, k ≤ n → 0 ≤ c k) :
    0 ≤ ∑ k : Fin n, (x k : ℤ) * ((M : ℤ) * c ((k : ℕ) + 1) - c (k : ℕ)) := by
  have h1 : ∑ k : Fin n, (x k : ℤ) * ((M : ℤ) * c ((k : ℕ) + 1) - c (k : ℕ)) =
      (∑ k : Fin n, (M : ℤ) * (x k : ℤ) * c ((k : ℕ) + 1)) -
      (∑ k : Fin n, (x k : ℤ) * c (k : ℕ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [h1]
  cases n with
  | zero => simp
  | succ m =>
    have hfirst : (∑ k : Fin (m + 1), (M : ℤ) * (x k : ℤ) * c ((k : ℕ) + 1)) =
        ∑ j : Fin m, (M : ℤ) * (x j.castSucc : ℤ) * c ((j : ℕ) + 1) := by
      rw [Fin.sum_univ_castSucc]
      simp [hcn]
    have hsecond : (∑ k : Fin (m + 1), (x k : ℤ) * c (k : ℕ)) =
        ∑ j : Fin m, (x j.succ : ℤ) * c ((j : ℕ) + 1) := by
      rw [Fin.sum_univ_succ]
      simp [hc0]
    rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg ?_
    intro j _
    have hcj : 0 ≤ c ((j : ℕ) + 1) := hc_nonneg ((j : ℕ) + 1) (by omega)
    have hxj : (1 : ℤ) ≤ (x j.castSucc : ℤ) := by exact_mod_cast (hx j.castSucc).1
    have hxj1 : (x j.succ : ℤ) ≤ (M : ℤ) - 1 := by
      have := (hx j.succ).2; omega
    have hM_int : (2 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hM
    have hfac : (M : ℤ) * (x j.castSucc : ℤ) * c ((j : ℕ) + 1) -
        (x j.succ : ℤ) * c ((j : ℕ) + 1) =
        c ((j : ℕ) + 1) * ((M : ℤ) * (x j.castSucc : ℤ) - (x j.succ : ℤ)) := by ring
    rw [hfac]
    exact mul_nonneg hcj (by nlinarith)

/-- Core theorem: every potential shell of the carry-positive digit triangle `triBlock M`
is skew-corner-free (for both positive and negative nonzero integer shifts `d`). -/
theorem triShell_skewCornerFree (M n R₁ R₂ : ℕ) (hM : 2 ≤ M) :
    SkewCornerFree (triShell M n R₁ R₂) := by
  intro a b b' d hd a₁ b₁ ha₁ hb₁ hmem
  rcases hmem with ⟨h0, h1, h2⟩
  unfold triShell at h0 h1 h2
  rcases Finset.mem_image.mp h0 with ⟨p, hp, hp_enc⟩
  rcases Finset.mem_image.mp h1 with ⟨p₂, hp₂, hp₂_enc⟩
  rcases Finset.mem_image.mp h2 with ⟨p', hp', hp'_enc⟩
  rcases Finset.mem_filter.mp hp with ⟨hpS, hpH, hpG⟩
  rcases Finset.mem_filter.mp hp₂ with ⟨hp₂S, _, hp₂G⟩
  rcases Finset.mem_filter.mp hp' with ⟨hp'S, hp'H, _⟩
  let x : Fin n → ℕ := fun i => (p i).1
  let y : Fin n → ℕ := fun i => (p i).2
  let x₂ : Fin n → ℕ := fun i => (p₂ i).1
  let y₂ : Fin n → ℕ := fun i => (p₂ i).2
  let x' : Fin n → ℕ := fun i => (p' i).1
  have ha_eq : baseVal M n x = a := congrArg Prod.fst hp_enc
  have hb_eq : baseVal M n y = b := congrArg Prod.snd hp_enc
  have ha₂_eq : baseVal M n x₂ = a := congrArg Prod.fst hp₂_enc
  have hb₁_eq : baseVal M n y₂ = b₁ := congrArg Prod.snd hp₂_enc
  have ha₁_eq : baseVal M n x' = a₁ := congrArg Prod.fst hp'_enc
  have hx₂_eq_x : x₂ = x :=
    baseVal_injective M n x₂ x
      (fun i => (mem_triSeqs_bounds hM hp₂S i).2.2.1)
      (fun i => (mem_triSeqs_bounds hM hpS i).2.2.1)
      (ha₂_eq.trans ha_eq.symm)
  have hpotH_eq : potH n x' = potH n x := hp'H.trans hpH.symm
  have hpotG_eq : potG n x y₂ = potG n x y := by
    have : potG n x₂ y₂ = potG n x y := hp₂G.trans hpG.symm
    rwa [hx₂_eq_x] at this
  have hdiff_eq : (baseVal M n x' : ℤ) - (baseVal M n x : ℤ) =
      (baseVal M n y₂ : ℤ) - (baseVal M n y : ℤ) := by
    rw [ha₁_eq, ha_eq, hb₁_eq, hb_eq, ha₁, hb₁]
    ring
  set δ : Fin n → ℤ := fun i => ((x' i : ℤ) - (x i : ℤ)) - ((y₂ i : ℤ) - (y i : ℤ))
  have hsum_zero : ∑ i : Fin n, δ i * (M : ℤ) ^ (i : ℕ) = 0 := by
    have hcast : ∀ f : Fin n → ℕ, (baseVal M n f : ℤ) = ∑ i : Fin n, (f i : ℤ) * (M : ℤ) ^ (i : ℕ) := by
      intro f
      unfold baseVal
      push_cast
      rfl
    have hsub : (baseVal M n x' : ℤ) - (baseVal M n x : ℤ) -
        ((baseVal M n y₂ : ℤ) - (baseVal M n y : ℤ)) = 0 := by linarith
    rw [hcast x', hcast x, hcast y₂, hcast y] at hsub
    rw [← hsub]
    simp only [δ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  set c : ℕ → ℤ := tailCarry M n δ
  have hc0 : c 0 = 0 := tailCarry_zero M n δ hsum_zero
  have hcn : c n = 0 := tailCarry_end M n δ
  have hx_b : ∀ i, 1 ≤ x i ∧ x i ≤ M - 1 := fun i =>
    ⟨(mem_triSeqs_bounds hM hpS i).1, by have h := (mem_triSeqs_bounds hM hpS i).2.1; change (p i).1 ≤ M - 1; omega⟩
  have hx'_b : ∀ i, 1 ≤ x' i ∧ x' i ≤ M - 1 := fun i =>
    ⟨(mem_triSeqs_bounds hM hp'S i).1, by have h := (mem_triSeqs_bounds hM hp'S i).2.1; change (p' i).1 ≤ M - 1; omega⟩
  have hy_b : ∀ i, y i ≤ M - 1 := fun i => by
    have h := (mem_triSeqs_bounds hM hpS i).2.1; change (p i).2 ≤ M - 1; omega
  have hxy₂_b : ∀ i, x i + y₂ i ≤ M - 1 := fun i => by
    have h := (mem_triSeqs_bounds hM hp₂S i).2.1
    have hxi : x₂ i = x i := congrFun hx₂_eq_x i
    change x₂ i + y₂ i ≤ M - 1 at h
    rwa [hxi] at h
  have hc_b := tailCarry_bounds M n hM x y y₂ x' hx_b hx'_b hy_b hxy₂_b hsum_zero
  have htele_nonneg : 0 ≤ ∑ k : Fin n, (x k : ℤ) * ((M : ℤ) * c ((k : ℕ) + 1) - c (k : ℕ)) :=
    sum_by_parts_nonneg M n hM x hx_b c hc0 hcn (fun k hk => (hc_b k hk).1)
  have hmain_id :
      (∑ k : Fin n, ((x' k : ℤ) - (x k : ℤ)) ^ 2) +
      2 * (∑ k : Fin n, (x k : ℤ) * ((M : ℤ) * c ((k : ℕ) + 1) - c (k : ℕ))) = 0 := by
    have hpt : ∀ k : Fin n,
        ((x' k : ℤ) - (x k : ℤ)) ^ 2 + 2 * ((x k : ℤ) * ((M : ℤ) * c ((k : ℕ) + 1) - c (k : ℕ))) =
        ((x' k : ℤ) ^ 2 - (x k : ℤ) ^ 2) - 2 * ((x k : ℤ) * (y₂ k : ℤ) - (x k : ℤ) * (y k : ℤ)) := by
      intro k
      have hrec : (M : ℤ) * c ((k : ℕ) + 1) - c (k : ℕ) = δ k := by
        have := tailCarry_rec M n δ k
        linarith
      rw [hrec]
      change ((x' k : ℤ) - (x k : ℤ)) ^ 2 +
          2 * ((x k : ℤ) * (((x' k : ℤ) - (x k : ℤ)) - ((y₂ k : ℤ) - (y k : ℤ)))) =
          ((x' k : ℤ) ^ 2 - (x k : ℤ) ^ 2) - 2 * ((x k : ℤ) * (y₂ k : ℤ) - (x k : ℤ) * (y k : ℤ))
      ring
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    trans ∑ k : Fin n,
        (((x' k : ℤ) ^ 2 - (x k : ℤ) ^ 2) - 2 * ((x k : ℤ) * (y₂ k : ℤ) - (x k : ℤ) * (y k : ℤ)))
    · exact Finset.sum_congr rfl (fun k _ => hpt k)
    · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hH_z : (∑ k : Fin n, (x' k : ℤ) ^ 2) = ∑ k : Fin n, (x k : ℤ) ^ 2 := by
        have : (potH n x' : ℤ) = (potH n x : ℤ) := by exact_mod_cast hpotH_eq
        unfold potH at this
        push_cast at this
        exact this
      have hG_z : (∑ k : Fin n, (x k : ℤ) * (y₂ k : ℤ)) = ∑ k : Fin n, (x k : ℤ) * (y k : ℤ) := by
        have : (potG n x y₂ : ℤ) = (potG n x y : ℤ) := by exact_mod_cast hpotG_eq
        unfold potG at this
        push_cast at this
        exact this
      linarith
  have hsq_nonpos : ∑ k : Fin n, ((x' k : ℤ) - (x k : ℤ)) ^ 2 ≤ 0 := by linarith
  have hsq_nonneg : 0 ≤ ∑ k : Fin n, ((x' k : ℤ) - (x k : ℤ)) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hsq_zero : ∑ k : Fin n, ((x' k : ℤ) - (x k : ℤ)) ^ 2 = 0 := le_antisymm hsq_nonpos hsq_nonneg
  have hx'_eq_x : x' = x := by
    funext k
    have hk : ((x' k : ℤ) - (x k : ℤ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsq_zero k (Finset.mem_univ k)
    have hdiff0 : (x' k : ℤ) - (x k : ℤ) = 0 := sq_eq_zero_iff.mp hk
    omega
  have ha₁_eq_a : a₁ = a := by
    rw [← ha₁_eq, hx'_eq_x, ha_eq]
  apply hd
  linarith

end SkewCorners
