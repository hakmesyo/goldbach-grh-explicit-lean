/-
Faz 5 M5a. Paper Appendix A, Lemma A.1 (`lem:A8`) (1): `𝒥_q(arctan U) ≤ 𝒥^♯(A_q, P)`,
`A_q = log q + log 3 + c`, `P = log(1+U)`, with the certificate's `𝒥^♯ = Cert.Sharp.Jsh`; and (3)
`ℛ_q ≤ ℛ^♯(log q)` with the certificate's `Cert.Sharp.Rsh Ifin` (Lemma 5.9's `ℛ_q = Analytic.Rcal q`).

Proof as in the paper: `cosh(ϑt) ≤ (e^{ϑt}+1)/2`, `(cosh πt)^{−1/2} ≤ √2 e^{−πt/2}`, so
`𝒥_q(ϑ) ≤ (2π)^{−1/2}[I(ε) + I(π/2)]`, `I(s) = ∫₀^∞ (log(q(t+2)) + c) e^{−st} (1/4+t²)^{−1/2} dt`; on `[0,1]` the integrand
is at most `2A_q`; on `[1,∞)`, `(1/4+t²)^{−1/2} ≤ 1/t` and `log(q(t+2)) + c ≤ A_q + log t`; with `𝔭 = log max(1, 1/s)`
(= `log⁺(1/s)`), `∫₁^∞ e^{−st}/t ≤ 𝔭 + e^{−1}` and `∫₁^∞ e^{−st} log t/t ≤ 𝔭²/2 + 𝔭/e + e^{−1}` (split at `max(1,1/s)`;
on the tail `log t ≤ log T + t/T − 1`). The statement holds for every `c ≥ 0` (the paper: `c = c_{L11}`).
-/
import Goldbach.Analytic.LemmaUAnalytic

open Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

/-! ## The two tail integrals -/

lemma integrableOn_exp_Ioi {s : ℝ} (hs : 0 < s) (c : ℝ) :
    IntegrableOn (fun t => Real.exp (-(s * t))) (Ioi c) := by
  have := integrableOn_exp_mul_Ioi (a := -s) (by linarith) c
  simpa only [neg_mul] using this

lemma integral_exp_Ioi {s : ℝ} (hs : 0 < s) (c : ℝ) :
    ∫ t in Ioi c, Real.exp (-(s * t)) = Real.exp (-(s * c)) / s := by
  have := integral_exp_mul_Ioi (a := -s) (by linarith) c
  simp only [neg_mul] at this
  rw [this]; field_simp

/-- `e^{−x}/x ≤ e^{−1}` for `x ≥ 1`. -/
lemma exp_neg_div_le {x : ℝ} (hx : 1 ≤ x) : Real.exp (-x) / x ≤ Real.exp (-1) := by
  have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ hx0]
  have := Real.exp_pos (-1)
  nlinarith

/-- **Tail integrals of Lemma A.1(1).** For `s > 0`, `T = max(1, 1/s)`:
`∫₁^∞ e^{−st}/t ≤ log T + e^{−1}` and `∫₁^∞ e^{−st} log t / t ≤ (log T)²/2 + (log T)/e + e^{−1}`, with integrability. -/
theorem tail_integrals {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => Real.exp (-(s * t)) / t) (Ioi 1) ∧
    IntegrableOn (fun t => Real.exp (-(s * t)) * Real.log t / t) (Ioi 1) ∧
    ∫ t in Ioi 1, Real.exp (-(s * t)) / t ≤ Real.log (max 1 (1 / s)) + Real.exp (-1) ∧
    ∫ t in Ioi 1, Real.exp (-(s * t)) * Real.log t / t ≤
      Real.log (max 1 (1 / s)) ^ 2 / 2 + Real.log (max 1 (1 / s)) * Real.exp (-1) + Real.exp (-1) := by
  set T := max 1 (1 / s) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have hsT : 1 ≤ s * T := by
    have : 1 / s ≤ T := le_max_right _ _
    rw [div_le_iff₀ hs] at this; linarith
  have hlT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hE := integrableOn_exp_Ioi hs 1
  have hm1 : Measurable fun t : ℝ => Real.exp (-(s * t)) / t := by fun_prop
  have hm2 : Measurable fun t : ℝ => Real.exp (-(s * t)) * Real.log t / t := by fun_prop
  -- integrability by domination with `e^{−st}`
  have hI1 : IntegrableOn (fun t => Real.exp (-(s * t)) / t) (Ioi 1) := by
    refine Integrable.mono' hE hm1.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have he := Real.exp_pos (-(s * t))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    nlinarith
  have hI2 : IntegrableOn (fun t => Real.exp (-(s * t)) * Real.log t / t) (Ioi 1) := by
    refine Integrable.mono' hE hm2.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : (1 : ℝ) < t := ht
    have he := Real.exp_pos (-(s * t))
    have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlt : Real.log t ≤ t := by have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t); linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hlt he.le]
  refine ⟨hI1, hI2, ?_, ?_⟩
  · -- split at `T`
    rw [← Ioc_union_Ioi_eq_Ioi hT1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hI1.mono_set (Ioc_subset_Ioi_self)) (hI1.mono_set (Ioi_subset_Ioi hT1))]
    have hinv : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 1 T) :=
      ((continuousOn_id.inv₀ fun x hx => (ne_of_gt (lt_of_lt_of_le one_pos hx.1)))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hA : ∫ t in Ioc 1 T, Real.exp (-(s * t)) / t ≤ Real.log T := by
      refine (setIntegral_mono_on (hI1.mono_set Ioc_subset_Ioi_self) hinv measurableSet_Ioc
        fun t ht => ?_).trans (le_of_eq ?_)
      · have ht0 : (0 : ℝ) < t := lt_trans one_pos ht.1
        rw [div_eq_mul_inv]
        have : Real.exp (-(s * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have := inv_pos.2 ht0
        nlinarith
      · rw [← intervalIntegral.integral_of_le hT1, integral_inv_of_pos one_pos hT0, div_one]
    have hEi := integrableOn_exp_Ioi hs T
    have hB : ∫ t in Ioi T, Real.exp (-(s * t)) / t ≤ Real.exp (-1) := by
      refine (setIntegral_mono_on (hI1.mono_set (Ioi_subset_Ioi hT1)) (hEi.div_const T) measurableSet_Ioi
        fun t ht => ?_).trans ?_
      · have hTt : T < t := ht
        exact div_le_div_of_nonneg_left (Real.exp_pos _).le hT0 hTt.le
      · rw [integral_div, integral_exp_Ioi hs T, div_div]
        have := exp_neg_div_le hsT
        rwa [mul_comm s T] at this ⊢
    linarith
  · rw [← Ioc_union_Ioi_eq_Ioi hT1, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hI2.mono_set (Ioc_subset_Ioi_self)) (hI2.mono_set (Ioi_subset_Ioi hT1))]
    have hcont : ContinuousOn (fun t : ℝ => Real.log t / t) (Icc 1 T) := by
      apply ContinuousOn.div (Real.continuousOn_log.mono fun x hx => ?_) continuousOn_id fun x hx => ?_
      · exact ne_of_gt (lt_of_lt_of_le one_pos hx.1)
      · exact ne_of_gt (lt_of_lt_of_le one_pos hx.1)
    have hli : IntegrableOn (fun t : ℝ => Real.log t / t) (Ioc 1 T) :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hA : ∫ t in Ioc 1 T, Real.exp (-(s * t)) * Real.log t / t ≤ Real.log T ^ 2 / 2 := by
      refine (setIntegral_mono_on (hI2.mono_set Ioc_subset_Ioi_self) hli measurableSet_Ioc
        fun t ht => ?_).trans (le_of_eq ?_)
      · have ht0 : (0 : ℝ) < t := lt_trans one_pos ht.1
        have : Real.exp (-(s * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have hq : 0 ≤ Real.log t / t := div_nonneg (Real.log_nonneg ht.1.le) ht0.le
        rw [mul_div_assoc]
        nlinarith
      · rw [← intervalIntegral.integral_of_le hT1]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log t ^ 2 / 2)]
        · simp
        · intro x hx
          rw [uIcc_of_le hT1] at hx
          have hx0 : 0 < x := lt_of_lt_of_le one_pos hx.1
          have := ((Real.hasDerivAt_log hx0.ne').pow 2).div_const 2
          convert this using 1
          field_simp
          norm_num
          try ring
        · exact (hcont.mono (by rw [uIcc_of_le hT1])).intervalIntegrable
    have hEi := integrableOn_exp_Ioi hs T
    have hB : ∫ t in Ioi T, Real.exp (-(s * t)) * Real.log t / t ≤ (Real.log T + 1) * Real.exp (-1) := by
      refine (setIntegral_mono_on (hI2.mono_set (Ioi_subset_Ioi hT1)) ((hEi.mul_const ((Real.log T + 1) / T)))
        measurableSet_Ioi fun t ht => ?_).trans ?_
      · have hTt : T < t := ht
        have ht0 : 0 < t := by linarith
        have he := Real.exp_pos (-(s * t))
        -- `log t / t ≤ (log T + 1)/T`
        have htan := Cert.Box.log_le_tangent ht0 hT0
        have h1 : Real.log t / t ≤ (Real.log T + 1) / T := by
          rw [div_le_div_iff₀ ht0 hT0]
          have : Real.log T * T ≤ Real.log T * t := mul_le_mul_of_nonneg_left hTt.le hlT
          have hm := mul_le_mul_of_nonneg_left htan hT0.le
          have htT : T * (t / T) = t := by field_simp
          linarith [hm, htT, this, hT0]
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 he.le
      · rw [integral_mul_const, integral_exp_Ioi hs T]
        have := exp_neg_div_le hsT
        have e : Real.exp (-(s * T)) / s * ((Real.log T + 1) / T) =
            (Real.log T + 1) * (Real.exp (-(s * T)) / (s * T)) := by field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left this (by linarith)
    nlinarith [hA, hB]

/-! ## `I(s)` -/

/-- **`I(s)` of the proof of Lemma A.1(1).** For `s > 0`, `q ≥ 1`, `c ≥ 0`, with `A = log q + log 3 + c` and
`𝔭 = log max(1, 1/s)`: `∫₀^∞ e^{−st}(log(q(t+2)) + c)/√(1/4+t²) ≤ A(2 + e^{−1} + 𝔭) + 𝔭²/2 + 𝔭 e^{−1} + e^{−1}`. -/
theorem I_bound {s q c : ℝ} (hs : 0 < s) (hq : 1 ≤ q) (hc : 0 ≤ c) :
    IntegrableOn (fun t => Real.exp (-(s * t)) * (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2)) (Ioi 0) ∧
    ∫ t in Ioi 0, Real.exp (-(s * t)) * (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2) ≤
      (Real.log q + Real.log 3 + c) * (2 + Real.exp (-1) + Real.log (max 1 (1 / s))) +
        Real.log (max 1 (1 / s)) ^ 2 / 2 + Real.log (max 1 (1 / s)) * Real.exp (-1) + Real.exp (-1) := by
  set A := Real.log q + Real.log 3 + c with hA
  set F : ℝ → ℝ := fun t => Real.exp (-(s * t)) * (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2) with hF
  have hq0 : 0 < q := by linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ A := by have := Real.log_nonneg hq; linarith
  have hsq : ∀ t : ℝ, (1 / 2 : ℝ) ≤ √(1 / 4 + t ^ 2) := fun t =>
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg t])
  have hL0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.log (q * (t + 2)) + c := fun t ht => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q * (t + 2) by nlinarith); linarith
  have hF0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ F t := fun t ht => by
    have := hL0 t ht; have := hsq t; simp only [hF]; positivity
  have hFm : Measurable F := by simp only [hF]; fun_prop
  -- integrability on `(0,∞)`
  obtain ⟨hQ, -⟩ := Cert.Box.quadExp (A := 2 * (2 * q + c)) (B := 2 * q) (C := 0) hs
  have hFi : IntegrableOn F (Ioi 0) := by
    refine Integrable.mono' hQ hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hF0 t ht0.le)]
    have he := Real.exp_pos (-(s * t))
    have hlog : Real.log (q * (t + 2)) ≤ q * t + 2 * q := by
      have := Real.log_le_sub_one_of_pos (show 0 < q * (t + 2) by positivity); nlinarith
    have hs2 := hsq t
    have hsp : 0 < √(1 / 4 + t ^ 2) := by linarith
    simp only [hF]
    rw [div_le_iff₀ hsp]
    have hL := hL0 t ht0.le
    have h1 : Real.exp (-(s * t)) * (Real.log (q * (t + 2)) + c) ≤ Real.exp (-(s * t)) * (q * t + 2 * q + c) :=
      mul_le_mul_of_nonneg_left (by linarith) he.le
    have h2 : 0 ≤ Real.exp (-(s * t)) * (q * t + 2 * q + c) := by positivity
    calc Real.exp (-(s * t)) * (Real.log (q * (t + 2)) + c) ≤ Real.exp (-(s * t)) * (q * t + 2 * q + c) := h1
      _ ≤ (2 * (2 * q + c) * (t ^ 0 * Real.exp (-(s * t))) + 2 * q * (t ^ 1 * Real.exp (-(s * t))) +
            0 * (t ^ 2 * Real.exp (-(s * t)))) * √(1 / 4 + t ^ 2) := by
          simp only [pow_zero, pow_one, one_mul, zero_mul, add_zero]
          nlinarith [mul_le_mul_of_nonneg_left hs2 h2]
  refine ⟨hFi, ?_⟩
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hFi.mono_set Ioc_subset_Ioi_self) (hFi.mono_set (Ioi_subset_Ioi zero_le_one))]
  -- `(0,1]`: `F ≤ 2A`
  have hcI : IntegrableOn (fun _ : ℝ => 2 * A) (Ioc 0 1) :=
    (continuousOn_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h01 : ∫ t in Ioc 0 1, F t ≤ 2 * A := by
    refine (setIntegral_mono_on (hFi.mono_set Ioc_subset_Ioi_self) hcI measurableSet_Ioc
      fun t ht => ?_).trans (le_of_eq ?_)
    · have ht0 : (0 : ℝ) < t := ht.1
      have he1 : Real.exp (-(s * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have he0 := Real.exp_pos (-(s * t))
      have hL := hL0 t ht0.le
      have hLA : Real.log (q * (t + 2)) + c ≤ A := by
        have : Real.log (q * (t + 2)) ≤ Real.log (q * 3) :=
          Real.log_le_log (by positivity) (by nlinarith [ht.2])
        rw [Real.log_mul (x := q) (y := 3) hq0.ne' (by norm_num)] at this
        linarith
      have hs2 := hsq t
      have hsp : 0 < √(1 / 4 + t ^ 2) := by linarith
      simp only [hF]
      rw [div_le_iff₀ hsp]
      have : Real.exp (-(s * t)) * (Real.log (q * (t + 2)) + c) ≤ A := by nlinarith
      nlinarith
    · rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const, smul_eq_mul]
      ring
  -- `(1,∞)`: `F ≤ A e^{−st}/t + e^{−st} log t/t`
  obtain ⟨hI1, hI2, hV1, hV2⟩ := tail_integrals hs
  have h1i : ∫ t in Ioi 1, F t ≤ A * (Real.log (max 1 (1 / s)) + Real.exp (-1)) +
      (Real.log (max 1 (1 / s)) ^ 2 / 2 + Real.log (max 1 (1 / s)) * Real.exp (-1) + Real.exp (-1)) := by
    have hG : IntegrableOn (fun t => A * (Real.exp (-(s * t)) / t) + Real.exp (-(s * t)) * Real.log t / t) (Ioi 1) :=
      (hI1.const_mul A).add hI2
    refine (setIntegral_mono_on (hFi.mono_set (Ioi_subset_Ioi zero_le_one)) hG measurableSet_Ioi
      fun t ht => ?_).trans ?_
    · have ht1 : (1 : ℝ) < t := ht
      have ht0 : (0 : ℝ) < t := by linarith
      have he0 := Real.exp_pos (-(s * t))
      have hL := hL0 t ht0.le
      have hLA : Real.log (q * (t + 2)) + c ≤ A + Real.log t := by
        have : Real.log (q * (t + 2)) ≤ Real.log (q * 3 * t) :=
          Real.log_le_log (by positivity) (by nlinarith)
        rw [Real.log_mul (x := q * 3) (y := t) (by positivity) ht0.ne',
          Real.log_mul (x := q) (y := 3) hq0.ne' (by norm_num)] at this
        linarith
      have hst : t ≤ √(1 / 4 + t ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
      simp only [hF]
      calc Real.exp (-(s * t)) * (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2)
          ≤ Real.exp (-(s * t)) * (Real.log (q * (t + 2)) + c) / t :=
            div_le_div_of_nonneg_left (by positivity) ht0 hst
        _ ≤ Real.exp (-(s * t)) * (A + Real.log t) / t :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLA he0.le) ht0.le
        _ = A * (Real.exp (-(s * t)) / t) + Real.exp (-(s * t)) * Real.log t / t := by ring
    · rw [integral_add (hI1.const_mul A) hI2, integral_const_mul]
      have := mul_le_mul_of_nonneg_left hV1 hA0
      linarith
  linarith

/-! ## Lemma A.1 (1), (3) -/

/-- `1/√π · √2/2 = (2π)^{−1/2}` (`Cert.Sharp.invs2pi`). -/
lemma inv_sqrt_pi_mul : 1 / √Real.pi * (√2 / 2) = Cert.Sharp.invs2pi := by
  unfold Cert.Sharp.invs2pi
  have hpi := Real.pi_pos
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  have h2p : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp
  nlinarith [h2]

/-- **Lemma A.1 (A8) (1).** For every real `q ≥ 1`, `U ≥ 0` and `c ≥ 0`:
`𝒥_q(arctan U) ≤ 𝒥^♯(A_q, P)`, `A_q = log q + log 3 + c`, `P = log(1+U)`, with the certificate's
`𝒥^♯ = Cert.Sharp.Jsh` (`(2π)^{−1/2}[A(4 + 2/e + P) + P²/2 + P/e + 2/e]`). -/
theorem A8_1 {q U c : ℝ} (hq : 1 ≤ q) (hU : 0 ≤ U) (hc : 0 ≤ c) :
    Jcal q c (Real.arctan U) ≤ Cert.Sharp.Jsh (Real.log q + Real.log 3 + c) (Real.log (1 + U)) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hq0 : 0 < q := by linarith
  set ϑ := Real.arctan U with hϑ
  have hϑ0 : 0 ≤ ϑ := Real.arctan_nonneg.2 hU
  have habs : |ϑ| < Real.pi / 2 := by
    rw [abs_lt]; exact ⟨Real.neg_pi_div_two_lt_arctan U, Real.arctan_lt_pi_div_two U⟩
  obtain ⟨hε, hεU⟩ := one_div_eps_le hU
  rw [← hϑ, abs_of_nonneg hϑ0] at hε hεU
  set ε := Real.pi / 2 - ϑ with hεdef
  set A := Real.log q + Real.log 3 + c with hA
  have hA0 : 0 ≤ A := by
    have := Real.log_nonneg hq; have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); linarith
  obtain ⟨hIe, hVe⟩ := I_bound hε hq hc
  obtain ⟨hIp, hVp⟩ := I_bound (s := Real.pi / 2) (by positivity) hq hc
  -- `𝔭(π/2) = 0`, `0 ≤ 𝔭(ε) ≤ P`
  have hp2 : Real.log (max 1 (1 / (Real.pi / 2))) = 0 := by
    rw [max_eq_left (by rw [div_le_one (by positivity)]; linarith), Real.log_one]
  rw [hp2] at hVp
  set p := Real.log (max 1 (1 / ε)) with hpdef
  have hp0 : 0 ≤ p := Real.log_nonneg (le_max_left _ _)
  have hpP : p ≤ Real.log (1 + U) :=
    Real.log_le_log (by positivity) (max_le (by linarith) hεU)
  -- pointwise bound of the integrand
  have hpt : ∀ t ∈ Ioi (0 : ℝ), JcalInt q c ϑ t ≤ √2 / 2 *
      (Real.exp (-(ε * t)) * (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2) +
        Real.exp (-(Real.pi / 2 * t)) * (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have hL : 0 ≤ Real.log (q * (t + 2)) + c := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ q * (t + 2) by nlinarith); linarith
    have hs : 0 < √(1 / 4 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hcp : 0 < √(Real.cosh (Real.pi * t)) := Real.sqrt_pos.2 (Real.cosh_pos _)
    have h1 := Cert.Box.inv_sqrt_cosh_le (Real.pi * t)
    have h2 : Real.cosh (ϑ * t) ≤ (Real.exp (ϑ * t) + 1) / 2 := by
      rw [Real.cosh_eq]
      have : Real.exp (-(ϑ * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    have hK : Real.cosh (ϑ * t) / √(Real.cosh (Real.pi * t)) ≤
        √2 / 2 * (Real.exp (-(ε * t)) + Real.exp (-(Real.pi / 2 * t))) := by
      rw [div_eq_mul_one_div]
      calc Real.cosh (ϑ * t) * (1 / √(Real.cosh (Real.pi * t)))
          ≤ ((Real.exp (ϑ * t) + 1) / 2) * (√2 * Real.exp (-(Real.pi * t / 2))) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = √2 / 2 * (Real.exp (-(Real.pi * t / 2)) * Real.exp (ϑ * t) + Real.exp (-(Real.pi * t / 2))) := by ring
        _ = √2 / 2 * (Real.exp (-(ε * t)) + Real.exp (-(Real.pi / 2 * t))) := by
            rw [← Real.exp_add]
            have e1 : -(Real.pi * t / 2) + ϑ * t = -(ε * t) := by rw [hεdef]; ring
            have e2 : -(Real.pi * t / 2) = -(Real.pi / 2 * t) := by ring
            rw [e1, e2]
    unfold JcalInt
    calc (Real.log (q * (t + 2)) + c) * Real.cosh (ϑ * t) / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))
        = (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2) *
            (Real.cosh (ϑ * t) / √(Real.cosh (Real.pi * t))) := by field_simp
      _ ≤ (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2) *
            (√2 / 2 * (Real.exp (-(ε * t)) + Real.exp (-(Real.pi / 2 * t)))) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
      _ = √2 / 2 * (Real.exp (-(ε * t)) * (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2) +
            Real.exp (-(Real.pi / 2 * t)) * (Real.log (q * (t + 2)) + c) / √(1 / 4 + t ^ 2)) := by ring
  have hJi := integrableOn_Jcal_integrand_real hq c habs
  have hRi := (hIe.add hIp).const_mul (√2 / 2)
  have hint := setIntegral_mono_on hJi hRi measurableSet_Ioi hpt
  rw [integral_const_mul] at hint
  simp only [Pi.add_apply] at hint
  rw [integral_add hIe hIp] at hint
  rw [Jcal_eq_JcalInt]
  have hsp : 0 ≤ 1 / √Real.pi := by positivity
  have h3 := mul_le_mul_of_nonneg_left hint hsp
  have hsum := add_le_add hVe hVp
  have h22 : 0 ≤ √(2 : ℝ) / 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left hsum h22
  have h5 := mul_le_mul_of_nonneg_left h4 hsp
  have hinv := inv_sqrt_pi_mul
  -- the final majorant in `p ≤ P`
  have hmono : A * (2 + Real.exp (-1) + p) + p ^ 2 / 2 + p * Real.exp (-1) + Real.exp (-1) +
      (A * (2 + Real.exp (-1) + 0) + 0 ^ 2 / 2 + 0 * Real.exp (-1) + Real.exp (-1)) ≤
      A * (4 + 2 / Real.exp 1 + Real.log (1 + U)) + Real.log (1 + U) ^ 2 / 2 + Real.log (1 + U) / Real.exp 1 +
        2 / Real.exp 1 := by
    have hei : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg, inv_eq_one_div]
    have he0 : 0 < Real.exp (-1) := Real.exp_pos _
    rw [hei] at he0 ⊢
    have h1 := mul_le_mul_of_nonneg_left hpP hA0
    have h2 : p ^ 2 ≤ Real.log (1 + U) ^ 2 := pow_le_pow_left₀ hp0 hpP 2
    have h3' : p * (1 / Real.exp 1) ≤ Real.log (1 + U) * (1 / Real.exp 1) := mul_le_mul_of_nonneg_right hpP he0.le
    have e : Real.log (1 + U) / Real.exp 1 = Real.log (1 + U) * (1 / Real.exp 1) := by ring
    rw [e]
    have hd : A * (4 + 2 / Real.exp 1 + Real.log (1 + U)) + Real.log (1 + U) ^ 2 / 2 +
        Real.log (1 + U) * (1 / Real.exp 1) + 2 / Real.exp 1 -
        (A * (2 + 1 / Real.exp 1 + p) + p ^ 2 / 2 + p * (1 / Real.exp 1) + 1 / Real.exp 1 +
          (A * (2 + 1 / Real.exp 1 + 0) + 0 ^ 2 / 2 + 0 * (1 / Real.exp 1) + 1 / Real.exp 1)) =
        (A * Real.log (1 + U) - A * p) + (Real.log (1 + U) ^ 2 - p ^ 2) / 2 +
          (Real.log (1 + U) * (1 / Real.exp 1) - p * (1 / Real.exp 1)) := by ring
    have hX : 0 ≤ (A * Real.log (1 + U) - A * p) + (Real.log (1 + U) ^ 2 - p ^ 2) / 2 +
        (Real.log (1 + U) * (1 / Real.exp 1) - p * (1 / Real.exp 1)) :=
      add_nonneg (add_nonneg (sub_nonneg.2 h1) (div_nonneg (sub_nonneg.2 h2) zero_le_two)) (sub_nonneg.2 h3')
    rw [← hd] at hX
    exact sub_nonneg.1 hX
  have hfin := mul_le_mul_of_nonneg_left hmono (show 0 ≤ Cert.Sharp.invs2pi by
    unfold Cert.Sharp.invs2pi; positivity)
  unfold Cert.Sharp.Jsh
  have e5 : 1 / √Real.pi * (√2 / 2 * (A * (2 + Real.exp (-1) + p) + p ^ 2 / 2 + p * Real.exp (-1) + Real.exp (-1) +
      (A * (2 + Real.exp (-1) + 0) + 0 ^ 2 / 2 + 0 * Real.exp (-1) + Real.exp (-1)))) =
      Cert.Sharp.invs2pi * (A * (2 + Real.exp (-1) + p) + p ^ 2 / 2 + p * Real.exp (-1) + Real.exp (-1) +
      (A * (2 + Real.exp (-1) + 0) + 0 ^ 2 / 2 + 0 * Real.exp (-1) + Real.exp (-1))) := by
    rw [← hinv]; ring
  have e6 : Cert.Sharp.invs2pi * (A * (4 + 2 / Real.exp 1 + Real.log (1 + U)) + Real.log (1 + U) ^ 2 / 2 +
      Real.log (1 + U) / Real.exp 1 + 2 / Real.exp 1) =
      Cert.Sharp.invs2pi * (A * (4 + 2 / Real.exp 1 + Real.log (1 + U)) + Real.log (1 + U) ^ 2 / 2 +
      Real.log (1 + U) / Real.exp 1 + 2 / Real.exp 1) := rfl
  linarith [h3, h5, hfin, e5]

/-- **Lemma A.1(1)** with `c = c_{L11}`, in the form used in `ℛ^♯`, `σ_S^♯`, `𝔥^♯`:
`𝒥_q(arctan U) ≤ 𝒥^♯(log q + (log 3 + c_{L11}), log(1+U))` (`Cert.Sharp.aJ = log 3 + c_{L11}`). -/
theorem A8_1_cL11 {q U : ℝ} (hq : 1 ≤ q) (hU : 0 ≤ U) :
    Jcal q Cert.Sharp.cL11 (Real.arctan U) ≤ Cert.Sharp.Jsh (Real.log q + Cert.Sharp.aJ) (Real.log (1 + U)) := by
  have h := A8_1 hq hU cL11_nonneg
  unfold Cert.Sharp.aJ Cert.Sharp.log3
  rwa [← add_assoc]

/-- `𝒥^♯` (`Cert.Sharp.Jsh`) is nondecreasing in both arguments on `[0,∞)²` (Lemma A.1(1), last clause). -/
theorem Jsh_mono {A A' P P' : ℝ} (hA : 0 ≤ A) (hAA : A ≤ A') (hP : 0 ≤ P) (hPP : P ≤ P') :
    Cert.Sharp.Jsh A P ≤ Cert.Sharp.Jsh A' P' := by
  have he := Real.exp_pos 1
  have hi : 0 ≤ Cert.Sharp.invs2pi := by unfold Cert.Sharp.invs2pi; positivity
  unfold Cert.Sharp.Jsh
  apply mul_le_mul_of_nonneg_left _ hi
  have h1 : A * (4 + 2 / Real.exp 1 + P) ≤ A' * (4 + 2 / Real.exp 1 + P') :=
    mul_le_mul hAA (by linarith) (by positivity) (by linarith)
  have h2 : P ^ 2 ≤ P' ^ 2 := pow_le_pow_left₀ hP hPP 2
  have h3 : P / Real.exp 1 ≤ P' / Real.exp 1 := div_le_div_of_nonneg_right hPP he.le
  linarith

/-- **Lemma A.1 (A8) (3)** with the certificate's `ℛ^♯ = Cert.Sharp.Rsh Ifin`: for every real `q ≥ 1`,
`ℛ_q ≤ ℛ^♯(log q) = 𝖿₁ + 𝒵₀^♯(log q) + 𝒥^♯(log q + log 3 + c_{L11}, 0)` (`ℛ_q = Analytic.Rcal q`, Lemma 5.9). -/
theorem A8_3 {q : ℝ} (hq : 1 ≤ q) : Rcal q ≤ Cert.Sharp.Rsh Cert.Estar.Ifin (Real.log q) := by
  have h2 := A8_2 hq
  have h1 := A8_1_cL11 hq (le_refl (0 : ℝ))
  rw [Real.arctan_zero, add_zero, Real.log_one] at h1
  unfold Rcal Cert.Sharp.Rsh
  linarith

/-- `ℛ^♯` (`Cert.Sharp.Rsh Ifin`) is nondecreasing on `[0,∞)` (Lemma A.1(3), last clause). -/
theorem Rsh_mono {l l' : ℝ} (hl : 0 ≤ l) (hll : l ≤ l') :
    Cert.Sharp.Rsh Cert.Estar.Ifin l ≤ Cert.Sharp.Rsh Cert.Estar.Ifin l' := by
  have hpi := Real.pi_pos
  have hcZ : 0 ≤ Cert.Sharp.cZ Cert.Estar.Ifin := by
    unfold Cert.Sharp.cZ Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Sharp.n1
    rw [Cert.Estar.Ifin_n0D1]; unfold Cert.Box.n0D1; positivity
  have haJ : 0 ≤ Cert.Sharp.aJ := by
    unfold Cert.Sharp.aJ Cert.Sharp.log3
    have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); have := cL11_nonneg; linarith
  have hJ := Jsh_mono (A := l + Cert.Sharp.aJ) (A' := l' + Cert.Sharp.aJ) (P := 0) (P' := 0)
    (by linarith) (by linarith) le_rfl le_rfl
  have hc := mul_le_mul_of_nonneg_left hll hcZ
  unfold Cert.Sharp.Rsh
  linarith

end

end Goldbach.Analytic
