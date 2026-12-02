import Mathlib
import SkewCorners.Defs
import SkewCorners.CarryProof
import SkewCorners.ShellBound

namespace SkewCorners

private lemma bernoulli_sub {a : ℝ} (ha1 : a ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * a ≤ (1 - a) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ m ih =>
    have h1a : 0 ≤ 1 - a := by linarith
    have hmul : (1 - (m : ℝ) * a) * (1 - a) ≤ (1 - a) ^ m * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1a
    have hrem : 0 ≤ (m : ℝ) * a ^ 2 := by positivity
    rw [pow_succ, Nat.cast_succ]
    nlinarith

private lemma two_rpow_153_20_gt : (200 : ℝ) < (2 : ℝ) ^ ((153 : ℝ) / 20) := by
  have hpow : ((200 : ℝ) ^ (20 : ℕ)) < ((2 : ℝ) ^ ((153 : ℝ) / 20)) ^ (20 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((153 : ℝ) / 20)) 20,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((153 : ℝ) / 20) * (20 : ℕ) = (153 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 20 (by positivity) hpow

private lemma two_rpow_inv31_lt : (2 : ℝ) ^ ((1 : ℝ) / 31) < (103 : ℝ) / 100 := by
  have hpow : ((2 : ℝ) ^ ((1 : ℝ) / 31)) ^ (31 : ℕ) < ((103 : ℝ) / 100) ^ (31 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 31)) 31,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : ((1 : ℝ) / 31) * (31 : ℕ) = 1 := by norm_num
    rw [hexp, Real.rpow_one]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 31 (by positivity) hpow

private lemma one_add_mul_log_two_le_two_rpow (t : ℝ) :
    1 + t * Real.log 2 ≤ (2 : ℝ) ^ t := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := Real.add_one_le_exp (Real.log 2 * t)
  linarith

private lemma den_rpow_bound {u L r : ℝ} {n M : ℕ}
    (hu0 : (158 : ℝ) / 10 ≤ u) (hu_sq : u ^ 2 = L)
    (hn_ge : 2 * u ≤ (n : ℝ)) (hn_lt : (n : ℝ) < 2 * u + 1)
    (hr_two : r = (2 : ℝ) ^ (L / (n : ℝ)))
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hM_le_r : (M : ℝ) ≤ r) :
    4 * (n : ℝ) * (M : ℝ) ^ 4 * (2 : ℝ) ^ n ≤
      (4 * (2 + 1 / ((158 : ℝ) / 10)) * (103 / 100)) * (u * (2 : ℝ) ^ (4 * u)) := by
  have hu_pos : (0 : ℝ) < u := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_bound : (n : ℝ) ≤ (2 + 1 / ((158 : ℝ) / 10)) * u := by
    have h1 : 1 / u ≤ 1 / ((158 : ℝ) / 10) := one_div_le_one_div_of_le (by norm_num) hu0
    have h2 : (2 + 1 / u) * u = 2 * u + 1 := by field_simp
    have h3 : (2 + 1 / u) * u ≤ (2 + 1 / ((158 : ℝ) / 10)) * u :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hu_pos)
    linarith
  have hM4_le : (M : ℝ) ^ 4 ≤ r ^ 4 := pow_le_pow_left₀ (le_of_lt hM_pos) hM_le_r 4
  have hr4_2n : r ^ 4 * (2 : ℝ) ^ n ≤ (103 / 100 : ℝ) * (2 : ℝ) ^ (4 * u) := by
    rw [hr_two, ← Real.rpow_natCast ((2 : ℝ) ^ (L / (n : ℝ))) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp_le : L / (n : ℝ) * (4 : ℕ) + (n : ℝ) ≤ 4 * u + (1 : ℝ) / 31 := by
      have hdiff_sq : ((n : ℝ) - 2 * u) ^ 2 ≤ 1 := by nlinarith
      have hquad : L / (n : ℝ) * (4 : ℕ) + (n : ℝ) = 4 * u + ((n : ℝ) - 2 * u) ^ 2 / (n : ℝ) := by
        rw [← hu_sq]
        field_simp
        ring
      rw [hquad]
      have h31 : (31 : ℝ) ≤ (n : ℝ) := by linarith
      have hdiv : ((n : ℝ) - 2 * u) ^ 2 / (n : ℝ) ≤ 1 / 31 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 31)]
        nlinarith
      linarith
    have hmono : (2 : ℝ) ^ (L / (n : ℝ) * (4 : ℕ) + (n : ℝ)) ≤
        (2 : ℝ) ^ (4 * u + (1 : ℝ) / 31) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hsplit : (2 : ℝ) ^ (4 * u + (1 : ℝ) / 31) =
        (2 : ℝ) ^ (4 * u) * (2 : ℝ) ^ ((1 : ℝ) / 31) :=
      Real.rpow_add (by norm_num : (0 : ℝ) < 2) (4 * u) ((1 : ℝ) / 31)
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt two_rpow_inv31_lt)
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (4 * u)))
    linarith
  have hM4_2n : (M : ℝ) ^ 4 * (2 : ℝ) ^ n ≤ (103 / 100 : ℝ) * (2 : ℝ) ^ (4 * u) :=
    le_trans (mul_le_mul_of_nonneg_right hM4_le (by positivity)) hr4_2n
  have hcomb := mul_le_mul hn_bound hM4_2n (by positivity) (by positivity)
  linarith

private lemma shell_ratio_rewrite {M n : ℕ} {r N : ℝ}
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hr_pos : (0 : ℝ) < r) (hr_pow : r ^ n = N) :
    (((M : ℝ) * ((M : ℝ) - 1) / 2) ^ n) / (4 * (n : ℝ) * (M : ℝ) ^ 4) =
      (((M : ℝ) / r) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n * N ^ 2) /
        (4 * (n : ℝ) * (M : ℝ) ^ 4 * (2 : ℝ) ^ n) := by
  have hsub_eq : (M : ℝ) - 1 = (M : ℝ) * (1 - 1 / (M : ℝ)) := by field_simp
  have hMr : ((M : ℝ) / r) ^ (2 * n) * N ^ 2 = (M : ℝ) ^ (2 * n) := by
    rw [div_pow, ← hr_pow, ← pow_mul, mul_comm n 2]
    have hr2n : r ^ (2 * n) ≠ 0 := ne_of_gt (pow_pos hr_pos _)
    field_simp
  have hM2n : (M : ℝ) ^ (2 * n) = (M : ℝ) ^ n * (M : ℝ) ^ n := by
    rw [two_mul, pow_add]
  rw [hsub_eq]
  have hbase : (M : ℝ) * ((M : ℝ) * (1 - 1 / (M : ℝ))) / 2 =
      ((M : ℝ) * (M : ℝ) * (1 - 1 / (M : ℝ))) / 2 := by ring
  rw [hbase, div_pow, mul_pow, mul_pow]
  have hrew : ((M : ℝ) / r) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n * N ^ 2 =
      (M : ℝ) ^ n * (M : ℝ) ^ n * (1 - 1 / (M : ℝ)) ^ n := by
    calc
      ((M : ℝ) / r) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n * N ^ 2
          = (((M : ℝ) / r) ^ (2 * n) * N ^ 2) * (1 - 1 / (M : ℝ)) ^ n := by ring
      _ = (M : ℝ) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n := by rw [hMr]
      _ = (M : ℝ) ^ n * (M : ℝ) ^ n * (1 - 1 / (M : ℝ)) ^ n := by rw [hM2n]
  rw [hrew, div_div]
  ring

private lemma bernoulli_factors_bound {u r : ℝ} {n M : ℕ}
    (hu0 : (158 : ℝ) / 10 ≤ u) (hn_lt : (n : ℝ) < 2 * u + 1)
    (hr_ge_t : 200 * (2 : ℝ) ^ ((u - (158 : ℝ) / 10) / 2) ≤ r)
    (hr_sub1_lt_M : r - 1 < (M : ℝ)) :
    (1 - (4 * ((158 : ℝ) / 10) + 2) / 200) * (1 - (2 * ((158 : ℝ) / 10) + 1) / 199) ≤
      ((M : ℝ) / r) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n := by
  set u₀ : ℝ := (158 : ℝ) / 10 with hu₀_def
  set t : ℝ := (u - u₀) / 2 with ht_def
  have ht_nonneg : 0 ≤ t := by
    rw [ht_def]
    exact div_nonneg (sub_nonneg.mpr hu0) (by norm_num)
  have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ t :=
    Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) ht_nonneg
  have hr_ge200 : (200 : ℝ) ≤ r := by nlinarith
  have hr_pos : (0 : ℝ) < r := by linarith
  have hr1_pos : (0 : ℝ) < r - 1 := by linarith
  have hlog2 : (693 : ℝ) / 1000 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h4u_le : 4 * u + 2 ≤ (4 * u₀ + 2) * (2 : ℝ) ^ t := by
    have hlin : 4 * u + 2 = (4 * u₀ + 2) + 8 * t := by
      rw [ht_def]
      ring
    have hstep1 : (4 * u₀ + 2) + 8 * t ≤ (4 * u₀ + 2) * (1 + t * Real.log 2) := by
      rw [hu₀_def]
      nlinarith
    have hstep2 : (4 * u₀ + 2) * (1 + t * Real.log 2) ≤ (4 * u₀ + 2) * (2 : ℝ) ^ t :=
      mul_le_mul_of_nonneg_left (one_add_mul_log_two_le_two_rpow t)
        (by rw [hu₀_def]; norm_num)
    linarith
  have h2u_le : 2 * u + 1 ≤ (2 * u₀ + 1) * (2 : ℝ) ^ t := by
    have hlin : 2 * u + 1 = (2 * u₀ + 1) + 4 * t := by
      rw [ht_def]
      ring
    have hstep1 : (2 * u₀ + 1) + 4 * t ≤ (2 * u₀ + 1) * (1 + t * Real.log 2) := by
      rw [hu₀_def]
      nlinarith
    have hstep2 : (2 * u₀ + 1) * (1 + t * Real.log 2) ≤ (2 * u₀ + 1) * (2 : ℝ) ^ t :=
      mul_le_mul_of_nonneg_left (one_add_mul_log_two_le_two_rpow t)
        (by rw [hu₀_def]; norm_num)
    linarith
  have hfac1 : 1 - (4 * u₀ + 2) / 200 ≤ ((M : ℝ) / r) ^ (2 * n) := by
    have hbase : 1 - 1 / r ≤ (M : ℝ) / r := by
      have heq : 1 - 1 / r = (r - 1) / r := by field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right (le_of_lt hr_sub1_lt_M) (le_of_lt hr_pos)
    have hbern : 1 - ((2 * n : ℕ) : ℝ) * (1 / r) ≤ (1 - 1 / r) ^ (2 * n) :=
      bernoulli_sub (by rw [div_le_one hr_pos]; linarith) (2 * n)
    have hpow : (1 - 1 / r) ^ (2 * n) ≤ ((M : ℝ) / r) ^ (2 * n) :=
      pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hr_pos]; linarith) hbase (2 * n)
    have hrat : ((2 * n : ℕ) : ℝ) * (1 / r) ≤ (4 * u₀ + 2) / 200 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_one_div,
        div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 200)]
      have h2n : 2 * (n : ℝ) ≤ 4 * u + 2 := by linarith
      nlinarith
    linarith
  have hfac2 : 1 - (2 * u₀ + 1) / 199 ≤ (1 - 1 / (M : ℝ)) ^ n := by
    have hbase : 1 - 1 / (r - 1) ≤ 1 - 1 / (M : ℝ) := by
      have : 1 / (M : ℝ) ≤ 1 / (r - 1) :=
        one_div_le_one_div_of_le hr1_pos (le_of_lt hr_sub1_lt_M)
      linarith
    have hbern : 1 - (n : ℝ) * (1 / (r - 1)) ≤ (1 - 1 / (r - 1)) ^ n :=
      bernoulli_sub (by rw [div_le_one hr1_pos]; linarith) n
    have hpow : (1 - 1 / (r - 1)) ^ n ≤ (1 - 1 / (M : ℝ)) ^ n :=
      pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hr1_pos]; linarith) hbase n
    have hr1_ge : 199 * (2 : ℝ) ^ t ≤ r - 1 := by linarith
    have hrat : (n : ℝ) * (1 / (r - 1)) ≤ (2 * u₀ + 1) / 199 := by
      rw [mul_one_div, div_le_div_iff₀ hr1_pos (by norm_num : (0 : ℝ) < 199)]
      nlinarith
    linarith
  have h1nn : 0 ≤ 1 - (4 * u₀ + 2) / 200 := by rw [show u₀ = 158 / 10 from rfl]; norm_num
  have h2nn : 0 ≤ 1 - (2 * u₀ + 1) / 199 := by rw [show u₀ = 158 / 10 from rfl]; norm_num
  exact mul_le_mul hfac1 hfac2 h2nn (le_trans h1nn hfac1)

/-- Explicit non-asymptotic lower bound for skew-corner-free sets in `[0, N)^2`:
for every `N ≥ 2^250`, there exists a skew-corner-free set `A ⊆ [0, N)^2` of cardinality at least
`(1 / 16) * N^2 / (√(log₂ N) * 2^(4 √(log₂ N)))`. -/
theorem skew_corners_explicit_bound (N : ℕ) (hN : 2 ^ 250 ≤ N) :
    ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧ SkewCornerFree A ∧
      (1 / 16 : ℝ) * (N : ℝ) ^ 2 /
        (Real.sqrt (Real.logb 2 (N : ℝ)) * (2 : ℝ) ^ (4 * Real.sqrt (Real.logb 2 (N : ℝ)))) ≤
        (A.card : ℝ) := by
  have hN_real_ge : (2 : ℝ) ^ (250 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ (250 : ℕ) := by positivity
    linarith
  set L : ℝ := Real.logb 2 (N : ℝ)
  have hL_ge : (250 : ℝ) ≤ L := by
    rw [show L = Real.logb 2 (N : ℝ) from rfl,
      Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hN_pos]
    have hpow : (2 : ℝ) ^ (250 : ℝ) = (2 : ℝ) ^ (250 : ℕ) := by norm_cast
    rw [hpow]
    exact hN_real_ge
  have hL_pos : (0 : ℝ) < L := by linarith
  set u : ℝ := Real.sqrt L
  have hu_sq : u ^ 2 = L := Real.sq_sqrt (le_of_lt hL_pos)
  have hu_ge : (158 : ℝ) / 10 ≤ u := by
    have hsq : ((158 : ℝ) / 10) ^ 2 ≤ L := by norm_num; linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ (158 : ℝ) / 10)] at this
  have hu_pos : (0 : ℝ) < u := by linarith
  set n : ℕ := Nat.ceil (2 * u)
  have hn_ge : 2 * u ≤ (n : ℝ) := Nat.le_ceil (2 * u)
  have hn_lt : (n : ℝ) < 2 * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ge1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  set r : ℝ := (N : ℝ) ^ ((1 : ℝ) / (n : ℝ))
  have hr_pos : (0 : ℝ) < r := Real.rpow_pos_of_pos hN_pos _
  have hr_pow_n : r ^ n = (N : ℝ) := by
    rw [show r = (N : ℝ) ^ ((1 : ℝ) / (n : ℝ)) from rfl,
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos_real
    rw [one_div_mul_cancel hne, Real.rpow_one]
  have hr_two : r = (2 : ℝ) ^ (L / (n : ℝ)) := by
    rw [show r = (N : ℝ) ^ ((1 : ℝ) / (n : ℝ)) from rfl]
    have hN_eq : (N : ℝ) = (2 : ℝ) ^ L :=
      (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hN_pos).symm
    conv_lhs => rw [hN_eq]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  set t : ℝ := (u - (158 : ℝ) / 10) / 2
  have ht_nonneg : 0 ≤ t := by
    have : t = (u - (158 : ℝ) / 10) / 2 := rfl
    linarith
  have hexp_ge : (153 : ℝ) / 20 + t ≤ L / (n : ℝ) := by
    have h1 : u ^ 2 / (2 * u + 1) ≤ u ^ 2 / (n : ℝ) :=
      div_le_div_of_nonneg_left (sq_nonneg u) hn_pos_real (le_of_lt hn_lt)
    have h2 : u / 2 - 1 / 4 ≤ u ^ 2 / (2 * u + 1) := by
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * u + 1)]
      nlinarith
    have h3 : (153 : ℝ) / 20 + t = u / 2 - 1 / 4 := by
      have : t = (u - (158 : ℝ) / 10) / 2 := rfl
      linarith
    rw [h3, ← hu_sq]
    exact le_trans h2 h1
  have hr_ge_t : 200 * (2 : ℝ) ^ t ≤ r := by
    rw [hr_two]
    have hmono : (2 : ℝ) ^ ((153 : ℝ) / 20 + t) ≤ (2 : ℝ) ^ (L / (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmono
    have hmul : 200 * (2 : ℝ) ^ t ≤ (2 : ℝ) ^ ((153 : ℝ) / 20) * (2 : ℝ) ^ t :=
      mul_le_mul_of_nonneg_right (le_of_lt two_rpow_153_20_gt) (by positivity)
    exact le_trans hmul hmono
  have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ t :=
    Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) ht_nonneg
  have hr_ge200 : (200 : ℝ) ≤ r := by nlinarith
  set M : ℕ := Nat.floor r
  have hM_le_r : (M : ℝ) ≤ r := Nat.floor_le (le_of_lt hr_pos)
  have hr_sub1_lt_M : r - 1 < (M : ℝ) := Nat.sub_one_lt_floor r
  have hM_ge2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge2
    linarith
  have hMN : M ^ n ≤ N := by
    have hR : ((M ^ n : ℕ) : ℝ) ≤ (N : ℝ) := by
      rw [Nat.cast_pow, ← hr_pow_n]
      exact pow_le_pow_left₀ (le_of_lt hM_pos) hM_le_r n
    exact_mod_cast hR
  obtain ⟨A, hAsub, hAcf, hAcard⟩ := skew_corners_finite_bound M n N hM_ge2 hn_ge1 hMN
  refine ⟨A, hAsub, hAcf, le_trans ?_ hAcard⟩
  rw [shell_ratio_rewrite hM_pos hr_pos hr_pow_n]
  have hnum_prod := bernoulli_factors_bound hu_ge hn_lt hr_ge_t hr_sub1_lt_M
  have hden_le := den_rpow_bound hu_ge hu_sq hn_ge hn_lt hr_two hM_pos hM_le_r
  set c_num : ℝ := (1 - (4 * ((158 : ℝ) / 10) + 2) / 200) * (1 - (2 * ((158 : ℝ) / 10) + 1) / 199)
  set c_den : ℝ := 4 * (2 + 1 / ((158 : ℝ) / 10)) * (103 / 100)
  have hpref : (1 / 16 : ℝ) ≤ c_num / c_den := by
    rw [show c_num = (1 - (4 * ((158 : ℝ) / 10) + 2) / 200) * (1 - (2 * ((158 : ℝ) / 10) + 1) / 199) from rfl,
      show c_den = 4 * (2 + 1 / ((158 : ℝ) / 10)) * (103 / 100) from rfl]
    norm_num
  have hc_den_pos : 0 < c_den := by
    rw [show c_den = 4 * (2 + 1 / ((158 : ℝ) / 10)) * (103 / 100) from rfl]; norm_num
  have hdenA_pos : (0 : ℝ) < 4 * (n : ℝ) * (M : ℝ) ^ 4 * (2 : ℝ) ^ n := by positivity
  have hdenB_pos : (0 : ℝ) < u * (2 : ℝ) ^ (4 * u) := by positivity
  have hnum_ge : c_num * (N : ℝ) ^ 2 ≤
      ((M : ℝ) / r) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n * (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hnum_prod (sq_nonneg _)
  have hnum_nn : 0 ≤ ((M : ℝ) / r) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n * (N : ℝ) ^ 2 := by
    have h1 : 0 ≤ c_num := by
      rw [show c_num = (1 - (4 * ((158 : ℝ) / 10) + 2) / 200) * (1 - (2 * ((158 : ℝ) / 10) + 1) / 199) from rfl]
      norm_num
    exact le_trans (mul_nonneg h1 (sq_nonneg _)) hnum_ge
  calc
    (1 / 16 : ℝ) * (N : ℝ) ^ 2 / (u * (2 : ℝ) ^ (4 * u))
        ≤ (c_num / c_den) * (N : ℝ) ^ 2 / (u * (2 : ℝ) ^ (4 * u)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpref (sq_nonneg _))
            (le_of_lt hdenB_pos)
    _ = (c_num * (N : ℝ) ^ 2) / (c_den * (u * (2 : ℝ) ^ (4 * u))) := by
          rw [div_mul_eq_mul_div, div_div]
    _ ≤ (((M : ℝ) / r) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n * (N : ℝ) ^ 2) /
          (c_den * (u * (2 : ℝ) ^ (4 * u))) :=
          div_le_div_of_nonneg_right hnum_ge (mul_nonneg (le_of_lt hc_den_pos) (le_of_lt hdenB_pos))
    _ ≤ (((M : ℝ) / r) ^ (2 * n) * (1 - 1 / (M : ℝ)) ^ n * (N : ℝ) ^ 2) /
          (4 * (n : ℝ) * (M : ℝ) ^ 4 * (2 : ℝ) ^ n) :=
          div_le_div_of_nonneg_left hnum_nn hdenA_pos hden_le

/-- Asymptotic lower bound: for every `ε > 0`, for all sufficiently large `N`,
there exists a skew-corner-free set `A ⊆ [0, N)^2` of size at least
`N^2 / 2^((4 + ε) √(log₂ N))`. -/
theorem skew_corners_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧ SkewCornerFree A ∧
        (N : ℝ) ^ 2 / (2 : ℝ) ^ ((4 + ε) * Real.sqrt (Real.logb 2 (N : ℝ))) ≤ (A.card : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  set U : ℝ := 64 / (ε * Real.log 2) ^ 2
  set K : ℕ := max 250 (Nat.ceil (U ^ 2))
  refine ⟨2 ^ K, ?_⟩
  intro N hN
  have hN250 : 2 ^ 250 ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)) hN
  obtain ⟨A, hAsub, hAcf, hAcard⟩ := skew_corners_explicit_bound N hN250
  refine ⟨A, hAsub, hAcf, le_trans ?_ hAcard⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ^ (250 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN250
    have : (0 : ℝ) < (2 : ℝ) ^ (250 : ℕ) := by positivity
    linarith
  set L : ℝ := Real.logb 2 (N : ℝ)
  set u : ℝ := Real.sqrt L
  have hL_ge_K : (K : ℝ) ≤ L := by
    rw [show L = Real.logb 2 (N : ℝ) from rfl,
      Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hN_pos, Real.rpow_natCast]
    exact_mod_cast hN
  have hU_nonneg : 0 ≤ U := by rw [show U = 64 / (ε * Real.log 2) ^ 2 from rfl]; positivity
  have hL_ge_U2 : U ^ 2 ≤ L := by
    have hK_ge_nat : Nat.ceil (U ^ 2) ≤ K := le_max_right 250 (Nat.ceil (U ^ 2))
    have hK_ge : U ^ 2 ≤ (K : ℝ) := le_trans (Nat.le_ceil (U ^ 2)) (Nat.cast_le.mpr hK_ge_nat)
    linarith
  have hu_ge_U : U ≤ u := by
    have := Real.sqrt_le_sqrt hL_ge_U2
    rwa [Real.sqrt_sq hU_nonneg] at this
  have hL_pos : (0 : ℝ) < L := by
    have h250_nat : 250 ≤ K := le_max_left 250 (Nat.ceil (U ^ 2))
    have h250_real : (250 : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr h250_nat
    linarith
  have hu_pos : (0 : ℝ) < u := Real.sqrt_pos.mpr hL_pos
  have h16u_le : 16 * u ≤ (2 : ℝ) ^ (ε * u) := by
    set x : ℝ := ε * u * Real.log 2
    have hx_pos : 0 < x := by positivity
    have hhalf : x / 2 ≤ Real.exp (x / 2) := by
      have := Real.add_one_le_exp (x / 2)
      linarith
    have hexp_ge : x ^ 2 / 4 ≤ Real.exp x := by
      have hsq : (x / 2) ^ 2 ≤ (Real.exp (x / 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf 2
      have h2 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by
        rw [sq, ← Real.exp_add]
        ring_nf
      linarith
    have h2eu : (2 : ℝ) ^ (ε * u) = Real.exp x := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [show x = ε * u * Real.log 2 from rfl]
      ring_nf
    rw [h2eu]
    have hux : 16 * u ≤ x ^ 2 / 4 := by
      have hU_mul : 64 ≤ u * (ε * Real.log 2) ^ 2 := by
        have h' : 64 / (ε * Real.log 2) ^ 2 ≤ u := hu_ge_U
        have := (div_le_iff₀ (sq_pos_of_pos (mul_pos hε hlog2_pos))).mp h'
        linarith
      have hmul := mul_le_mul_of_nonneg_left hU_mul (le_of_lt hu_pos)
      rw [show x = ε * u * Real.log 2 from rfl]
      linarith
    exact le_trans hux hexp_ge
  have hden_le : 16 * (u * (2 : ℝ) ^ (4 * u)) ≤ (2 : ℝ) ^ ((4 + ε) * u) := by
    have hsplit : (2 : ℝ) ^ ((4 + ε) * u) = (2 : ℝ) ^ (4 * u) * (2 : ℝ) ^ (ε * u) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [hsplit]
    have hmul := mul_le_mul_of_nonneg_left h16u_le
      (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (4 * u)))
    linarith
  have h16_eq : (1 / 16 : ℝ) * (N : ℝ) ^ 2 / (u * (2 : ℝ) ^ (4 * u)) =
      (N : ℝ) ^ 2 / (16 * (u * (2 : ℝ) ^ (4 * u))) := by
    ring
  rw [h16_eq]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le

/-- Strict exponent improvement over the optimal two-sided zero-carry constant `4 √(log₂ 3) ≈ 5.0358`. -/
theorem beats_e9_exponent : (4 : ℝ) < 4 * Real.sqrt (Real.logb 2 3) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h1 : (1 : ℝ) < Real.logb 2 3 := by
    rw [Real.logb, one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hsqrt : (1 : ℝ) < Real.sqrt (Real.logb 2 3) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) h1
  linarith

/-- Strict exponent improvement over the standard product-Behrend constant `4 √2 ≈ 5.6569`. -/
theorem beats_beker_exponent : (4 : ℝ) < 4 * Real.sqrt 2 := by
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Asymptotic strict domination over the optimal two-sided zero-carry bound:
for all sufficiently large `N`, there exists a skew-corner-free set `A ⊆ [0, N)^2` strictly larger than
`N^2 / 2^((4 √(log₂ 3)) √(log₂ N))`. -/
theorem beats_e9_asymptotic :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset (ℕ × ℕ), A ⊆ Finset.range N ×ˢ Finset.range N ∧ SkewCornerFree A ∧
        (N : ℝ) ^ 2 / (2 : ℝ) ^ ((4 * Real.sqrt (Real.logb 2 3)) * Real.sqrt (Real.logb 2 (N : ℝ))) <
          (A.card : ℝ) := by
  let ε : ℝ := (4 * Real.sqrt (Real.logb 2 3) - 4) / 2
  have hε : 0 < ε := by
    have := beats_e9_exponent
    dsimp [ε]
    linarith
  obtain ⟨N₁, hN₁⟩ := skew_corners_asymptotic ε hε
  refine ⟨max N₁ 2, ?_⟩
  intro N hN
  obtain ⟨A, hAsub, hAcf, hAcard⟩ := hN₁ N (le_trans (le_max_left _ _) hN)
  refine ⟨A, hAsub, hAcf, lt_of_lt_of_le ?_ hAcard⟩
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL_ge1 : (1 : ℝ) ≤ Real.logb 2 (N : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hN_pos, Real.rpow_one]
    exact hN_ge2
  have hu_pos : (0 : ℝ) < Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_pos.mpr (by linarith)
  have hexp_lt : (4 + ε) * Real.sqrt (Real.logb 2 (N : ℝ)) <
      (4 * Real.sqrt (Real.logb 2 3)) * Real.sqrt (Real.logb 2 (N : ℝ)) := by
    have hcoeff : 4 + ε < 4 * Real.sqrt (Real.logb 2 3) := by
      have := beats_e9_exponent
      dsimp [ε]
      linarith
    exact mul_lt_mul_of_pos_right hcoeff hu_pos
  have hden_lt : (2 : ℝ) ^ ((4 + ε) * Real.sqrt (Real.logb 2 (N : ℝ))) <
      (2 : ℝ) ^ ((4 * Real.sqrt (Real.logb 2 3)) * Real.sqrt (Real.logb 2 (N : ℝ))) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_lt
  exact div_lt_div_of_pos_left (sq_pos_of_pos hN_pos) (by positivity) hden_lt

end SkewCorners
