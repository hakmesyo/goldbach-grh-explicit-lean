import Mathlib
import Goldbach.Cert.Enc

/-!
# Series constants `c_Θ`, `c_e`, `f₁`, `c_Λ` (Phase 5, step 2a; FAZ5_PLAN N12, N13, N14)

* `cTheta = ∑_{j≥0} e^{-2^j} ≤ 5218659386/10^10` (first 6 terms + geometric tail
  `e^{-64}/(1-e^{-1})`; `lemmas_4c_part1.md` P3a(2), `lemmas_4c_part3.md` §9.4 4d-2).
* `c_e = ∑_{n≥1} Λ(n) e^{-n} ≤ 1` (`Λ(n) ≤ log n ≤ n` and `∑ n r^n = r/(1-r)^2`, `r = e^{-1}`;
  `lemmas_4c_part3.md` §1 P3c*(6)); hence `f₁ = max(1, c_e) = 1`.
* `cLambda = ∑ Λ(n) n^{-3/2} ≤ 16` (`Λ(n) ≤ log n ≤ 4 n^{1/4}` and the telescoping bound
  `4 n^{-5/4} ≤ 16((n-1)^{-1/4} - n^{-1/4})`). This is cruder than the partial sum + tail of
  `lemmas_4b.md` L11 used in the 4d computation (`c_Λ ≤ 1.71` at `M = 10^4`); it is valid and
  its effect on `C` is measured in `results/faz5_step2a/<run>/` (it enters only through
  `c_{L11}`).
-/

namespace Goldbach.Cert

open Real Finset

/-- `c_Θ = ∑_{j ≥ 0} e^{-2^j}`. -/
noncomputable def cTheta : ℝ := ∑' j : ℕ, Real.exp (-(2 : ℝ) ^ j)

/-- `c_e = ∑_{n ≥ 1} Λ(n) e^{-n}` (the `n = 0` term is `Λ(0) = 0`). -/
noncomputable def c_e : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ))

/-- `c_Λ = ∑_{n ≥ 1} Λ(n) n^{-3/2}`, written `Λ(n)/(n √n)` (the `n = 0` term is `0`). -/
noncomputable def cLambda : ℝ :=
  ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n)

/-! ## `c_Θ` -/

theorem exp_neg_natCast (m : ℕ) : Real.exp (-(m : ℝ)) = Real.exp (-1) ^ m := by
  rw [← Real.exp_nat_mul]; ring_nf

theorem exp_neg_one_le : Real.exp (-1) ≤ 10 ^ 10 / 27182818283 := by
  rw [Real.exp_neg, ← one_div]
  have h := enc_e.1
  calc 1 / Real.exp 1 ≤ 1 / (27182818283 / 10 ^ 10) :=
        one_div_le_one_div_of_le (by norm_num) h
    _ = 10 ^ 10 / 27182818283 := by norm_num

theorem exp_neg_one_lt_one : Real.exp (-1) < 1 := by
  have := exp_neg_one_le; linarith [show (10 ^ 10 / 27182818283 : ℝ) < 1 by norm_num]

theorem cTheta_term_eq (j : ℕ) : Real.exp (-(2 : ℝ) ^ j) = Real.exp (-1) ^ (2 ^ j) := by
  rw [← exp_neg_natCast]; push_cast; ring_nf

theorem cTheta_term_le_geom (j : ℕ) : Real.exp (-(2 : ℝ) ^ j) ≤ Real.exp (-1) ^ j := by
  rw [← exp_neg_natCast, Real.exp_le_exp, neg_le_neg_iff]
  have : (j : ℝ) < 2 ^ j := by exact_mod_cast Nat.lt_two_pow_self
  linarith

theorem cTheta_summable : Summable (fun j : ℕ => Real.exp (-(2 : ℝ) ^ j)) :=
  Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) cTheta_term_le_geom
    (summable_geometric_of_lt_one (Real.exp_pos _).le exp_neg_one_lt_one)

theorem cTheta_tail_le (j : ℕ) :
    Real.exp (-(2 : ℝ) ^ (j + 6)) ≤ Real.exp (-64) * Real.exp (-1) ^ j := by
  rw [← exp_neg_natCast, ← Real.exp_add, Real.exp_le_exp]
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at h1
  have h2 : (2 : ℝ) ^ (j + 6) = 64 * 2 ^ j := by rw [pow_add]; norm_num; ring
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [h2]; nlinarith

theorem cTheta_le : cTheta ≤ 5218659386 / 10 ^ 10 := by
  unfold cTheta
  rw [← cTheta_summable.sum_add_tsum_nat_add 6]
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 := exp_neg_one_lt_one
  have hgeo : Summable (fun j : ℕ => Real.exp (-64) * Real.exp (-1) ^ j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have htail : ∑' j : ℕ, Real.exp (-(2 : ℝ) ^ (j + 6)) ≤ Real.exp (-64) / (1 - Real.exp (-1)) := by
    calc ∑' j : ℕ, Real.exp (-(2 : ℝ) ^ (j + 6))
        ≤ ∑' j : ℕ, Real.exp (-64) * Real.exp (-1) ^ j :=
          Summable.tsum_le_tsum cTheta_tail_le
            ((summable_nat_add_iff 6).2 cTheta_summable) hgeo
      _ = Real.exp (-64) / (1 - Real.exp (-1)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  have hr := exp_neg_one_le
  have hsum : ∑ j ∈ range 6, Real.exp (-(2 : ℝ) ^ j) ≤
      ∑ j ∈ range 6, (10 ^ 10 / 27182818283 : ℝ) ^ (2 ^ j) := by
    apply Finset.sum_le_sum
    intro j _
    rw [cTheta_term_eq]
    exact pow_le_pow_left₀ hr0 hr _
  have h64 : Real.exp (-64) ≤ (10 ^ 10 / 27182818283 : ℝ) ^ 64 := by
    have := exp_neg_natCast 64
    push_cast at this
    rw [this]
    exact pow_le_pow_left₀ hr0 hr _
  have hden : 1 - 10 ^ 10 / 27182818283 ≤ 1 - Real.exp (-1) := by linarith
  have htail' : Real.exp (-64) / (1 - Real.exp (-1)) ≤
      (10 ^ 10 / 27182818283 : ℝ) ^ 64 / (1 - 10 ^ 10 / 27182818283) := by
    apply div_le_div₀ (by positivity) h64 (by norm_num) hden
  have hnum : ∑ j ∈ range 6, (10 ^ 10 / 27182818283 : ℝ) ^ (2 ^ j) +
      (10 ^ 10 / 27182818283 : ℝ) ^ 64 / (1 - 10 ^ 10 / 27182818283) ≤ 5218659386 / 10 ^ 10 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

theorem cTheta_nonneg : 0 ≤ cTheta := tsum_nonneg (fun j => (Real.exp_pos _).le)

theorem enc_cTheta : Enc cTheta 0 (5218659386 / 10 ^ 10) := ⟨cTheta_nonneg, cTheta_le⟩

/-! ## `c_e` and `f₁` -/

theorem ce_term_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ)) :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le

theorem ce_term_le (n : ℕ) :
    ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ)) ≤ (n : ℝ) * Real.exp (-1) ^ n := by
  rw [exp_neg_natCast]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.exp_pos _).le _)
  refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith [Real.log_le_sub_one_of_pos this]

theorem ce_le : c_e ≤ 1 := by
  have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
  have hr1 := exp_neg_one_lt_one
  have hnorm : ‖Real.exp (-1)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hs := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  unfold c_e
  have h1 : ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * Real.exp (-(n : ℝ)) ≤
      Real.exp (-1) / (1 - Real.exp (-1)) ^ 2 := by
    rw [← hs.tsum_eq]
    exact Summable.tsum_le_tsum ce_term_le
      (Summable.of_nonneg_of_le ce_term_nonneg ce_term_le hs.summable) hs.summable
  refine h1.trans ?_
  have hr := exp_neg_one_le
  have hden : (1 - 10 ^ 10 / 27182818283 : ℝ) ^ 2 ≤ (1 - Real.exp (-1)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  calc Real.exp (-1) / (1 - Real.exp (-1)) ^ 2
      ≤ (10 ^ 10 / 27182818283) / (1 - 10 ^ 10 / 27182818283) ^ 2 :=
        div_le_div₀ (by norm_num) hr (by norm_num) hden
    _ ≤ 1 := by norm_num

theorem ce_nonneg : 0 ≤ c_e := tsum_nonneg ce_term_nonneg

theorem enc_ce : Enc c_e 0 1 := ⟨ce_nonneg, ce_le⟩

/-- `f₁ = max(1, c_e) = 1`. -/
theorem enc_f1 : Enc (max 1 c_e) 1 1 :=
  Enc.emax (Enc.lit 1) enc_ce le_rfl le_rfl le_rfl

/-! ## `c_Λ` -/

/-- `q(n) = n^{1/4} = √(√n)`. -/
noncomputable def qrt (n : ℕ) : ℝ := Real.sqrt (Real.sqrt n)

theorem qrt_pow4 (n : ℕ) : qrt n ^ 4 = n := by
  unfold qrt
  have h1 : Real.sqrt (Real.sqrt n) ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  calc Real.sqrt (Real.sqrt n) ^ 4 = (Real.sqrt (Real.sqrt n) ^ 2) ^ 2 := by ring
    _ = (n : ℝ) := by rw [h1, h2]

theorem qrt_sq (n : ℕ) : qrt n ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem qrt_nonneg (n : ℕ) : 0 ≤ qrt n := Real.sqrt_nonneg _

theorem one_le_qrt {n : ℕ} (hn : 1 ≤ n) : 1 ≤ qrt n := by
  unfold qrt
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 ≤ Real.sqrt (n : ℝ) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

theorem qrt_one : qrt 1 = 1 := by simp [qrt]

/-- `Λ(n)/(n√n) ≤ 4/q(n)^5` for `n ≥ 1`. -/
theorem cLambda_term_le {n : ℕ} (hn : 1 ≤ n) :
    ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) ≤ 4 / qrt n ^ 5 := by
  have hq1 := one_le_qrt hn
  have hq0 : 0 < qrt n := by linarith
  have hn' : (n : ℝ) = qrt n ^ 4 := (qrt_pow4 n).symm
  have hs' : Real.sqrt n = qrt n ^ 2 := (qrt_sq n).symm
  have hlog : Real.log n ≤ 4 * (qrt n - 1) := by
    rw [hn', Real.log_pow]
    have := Real.log_le_sub_one_of_pos hq0
    push_cast; linarith
  have hL : ArithmeticFunction.vonMangoldt n ≤ 4 * qrt n := by
    have := ArithmeticFunction.vonMangoldt_le_log (n := n); linarith
  rw [hs', hn']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h0 := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  calc ArithmeticFunction.vonMangoldt n * qrt n ^ 5 ≤ 4 * qrt n * qrt n ^ 5 :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ = 4 * (qrt n ^ 4 * qrt n ^ 2) := by ring

/-- Telescoping step: `4/q(n)^5 ≤ 16 (1/q(n-1) - 1/q(n))` for `n ≥ 2`. -/
theorem telescope_step {n : ℕ} (hn : 2 ≤ n) :
    4 / qrt n ^ 5 ≤ 16 * (1 / qrt (n - 1) - 1 / qrt n) := by
  set a := qrt (n - 1) with ha_def
  set b := qrt n with hb_def
  have ha1 : 1 ≤ a := one_le_qrt (by omega)
  have hb1 : 1 ≤ b := one_le_qrt (by omega)
  have ha4 : a ^ 4 = ((n - 1 : ℕ) : ℝ) := qrt_pow4 _
  have hb4 : b ^ 4 = (n : ℝ) := qrt_pow4 _
  have hdiff : b ^ 4 - a ^ 4 = 1 := by
    rw [ha4, hb4]; push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring
  have hab : a ≤ b := by
    by_contra h
    push_neg at h
    have : b ^ 4 < a ^ 4 := pow_lt_pow_left₀ h (by linarith) (by norm_num)
    linarith
  have hkey : 1 ≤ 4 * (b - a) * b ^ 3 := by
    have hid : b ^ 4 - a ^ 4 = (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) := by ring
    have hle : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * b ^ 3 := by
      have h1 : b ^ 2 * a ≤ b ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hab (sq_nonneg b)]
      have h2 : b * a ^ 2 ≤ b ^ 3 := by nlinarith [mul_le_mul hab hab (by linarith) (by linarith)]
      have h3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by linarith) hab 3
      linarith
    have hba : 0 ≤ b - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hle hba]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hR : 16 * (1 / a - 1 / b) = 16 * (b - a) / (a * b) := by field_simp
  rw [hR, div_le_div_iff₀ (by positivity) (by positivity)]
  have e1 : 4 * b ^ 2 ≤ 4 * b ^ 2 * (4 * (b - a) * b ^ 3) :=
    le_mul_of_one_le_right (by positivity) hkey
  have e2 : 4 * (a * b) ≤ 4 * b ^ 2 := by nlinarith
  have e3 : 16 * (b - a) * b ^ 5 = 4 * b ^ 2 * (4 * (b - a) * b ^ 3) := by ring
  linarith

theorem cLambda_term_nonneg (n : ℕ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg _))

theorem cLambda_partial (N : ℕ) :
    ∑ n ∈ range (N + 2), ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) ≤
      16 - 16 / qrt (N + 1) := by
  induction N with
  | zero =>
    simp [Finset.sum_range_succ, qrt_one]
  | succ N ih =>
    have e : N + 1 + 2 = (N + 2) + 1 := by ring
    rw [e, Finset.sum_range_succ]
    have h1 := cLambda_term_le (n := N + 2) (by omega)
    have h2 := telescope_step (n := N + 2) (by omega)
    have h3 : N + 2 - 1 = N + 1 := by omega
    rw [h3] at h2
    have e2 : N + 1 + 1 = N + 2 := by ring
    rw [e2]
    have e3 : 16 * (1 / qrt (N + 1) - 1 / qrt (N + 2)) = 16 / qrt (N + 1) - 16 / qrt (N + 2) := by
      ring
    linarith

theorem cLambda_le : cLambda ≤ 16 := by
  unfold cLambda
  apply Real.tsum_le_of_sum_range_le cLambda_term_nonneg
  intro N
  have hsub : ∑ n ∈ range N, ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) ≤
      ∑ n ∈ range (N + 2), ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => cLambda_term_nonneg i)
  have hq : 0 ≤ 16 / qrt (N + 1) := div_nonneg (by norm_num) (qrt_nonneg _)
  linarith [cLambda_partial N]

theorem cLambda_nonneg : 0 ≤ cLambda := tsum_nonneg cLambda_term_nonneg

theorem enc_cLambda : Enc cLambda 0 16 := ⟨cLambda_nonneg, cLambda_le⟩

end Goldbach.Cert
