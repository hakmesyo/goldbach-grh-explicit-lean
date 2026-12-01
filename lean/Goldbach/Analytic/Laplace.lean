/-
Faz 5 M5e. Paper §4, Lemma 4.2 (`lem:P1b`, "Laplace identities"), with `Y(β) = ν − 2πiβ` = `Farey.Yb N β`
(M5d), `ν = 1/(λN)` = `LowOrder.nu N`, `e(x)` = `eAdd x`.

* `integral_core_normYb_sq`: for `δ ≥ 0`, `∫_{−δ}^{δ} |Y(β)|^{−2} dβ = (πν)^{−1} arctan(2πδ/ν)` (the paper's
  substitution `v = 2πβ/ν`); `integral_core_normYb_sq_le`: `≤ 1/(2ν)`.
* `integrable_Yb_sq`: `β ↦ Y(β)^{−2} e(−nβ)` is integrable on `ℝ` (absolute convergence; `|Y|^{−2} = (ν²+4π²β²)^{−1}`).
* `laplace_Yb_sq`: `∫_ℝ Y(β)^{−2} e(−nβ) dβ = n e^{−νn}` for `n ≥ 1` and `= 0` for `n ≤ 0` (`n ∈ ℤ`).
  Proof as in the paper: `g(t) = t e^{−νt}` (`t ≥ 0`), `0` (`t < 0`) — written `g(t) = t⁺ e^{−νt⁺}`, continuous and
  integrable; `ĝ(ξ) = ∫_0^∞ t e^{−(ν+2πiξ)t} dt = (ν+2πiξ)^{−2}` (`integral_t_mul_exp_neg`, by the fundamental theorem
  of calculus with the primitive `−(t/s + 1/s²)e^{−st}`); `|ĝ|` integrable; Fourier inversion
  (Mathlib `Continuous.fourierInv_fourier_eq`) at `t = n`, and `ξ = −β`.
No hypothesis (GRH, D1, D2, L11 not used).
-/
import Goldbach.Analytic.FourierBridge
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Complex MeasureTheory Filter Topology Set FourierTransform

namespace Goldbach.Analytic.Farey

noncomputable section

open Goldbach.Analytic.LowOrder Goldbach.Cert.Sharp Goldbach.Analytic

/-! ## `|Y|²` -/

theorem normSq_Yb (N β : ℝ) : ‖Yb N β‖ ^ 2 = nu N ^ 2 + (2 * Real.pi * β) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Yb_re, Yb_im]; ring

/-- **Lemma 4.2, second identity**: `∫_{−δ}^{δ} |Y|^{−2} = (πν)^{−1} arctan(2πδ/ν)`. -/
theorem integral_core_normYb_sq {N : ℝ} (hN : 0 < lam * N) (δ : ℝ) :
    ∫ β in (-δ)..δ, (‖Yb N β‖ ^ 2)⁻¹ = 1 / (Real.pi * nu N) * Real.arctan (2 * Real.pi * δ / nu N) := by
  have hν := nu_pos_of hN
  set c : ℝ := 2 * Real.pi / nu N with hc
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have h1 : ∀ β : ℝ, (‖Yb N β‖ ^ 2)⁻¹ = (nu N ^ 2)⁻¹ * (fun x : ℝ => 1 / (1 + x ^ 2)) (c * β) := by
    intro β
    rw [normSq_Yb, hc]
    field_simp
  simp_rw [h1]
  have hcomp := intervalIntegral.integral_comp_mul_left (a := -δ) (b := δ) (fun x : ℝ => 1 / (1 + x ^ 2)) hc0
  rw [intervalIntegral.integral_const_mul, hcomp,
    integral_one_div_one_add_sq, mul_neg, Real.arctan_neg, smul_eq_mul]
  have e : c * δ = 2 * Real.pi * δ / nu N := by rw [hc]; ring
  rw [e, hc]
  field_simp
  ring

/-- **Lemma 4.2, second identity, bound**: `∫_{−δ}^{δ} |Y|^{−2} ≤ 1/(2ν)`. -/
theorem integral_core_normYb_sq_le {N : ℝ} (hN : 0 < lam * N) (δ : ℝ) :
    ∫ β in (-δ)..δ, (‖Yb N β‖ ^ 2)⁻¹ ≤ 1 / (2 * nu N) := by
  have hν := nu_pos_of hN
  rw [integral_core_normYb_sq hN]
  have h := (Real.arctan_lt_pi_div_two (2 * Real.pi * δ / nu N)).le
  calc 1 / (Real.pi * nu N) * Real.arctan (2 * Real.pi * δ / nu N)
      ≤ 1 / (Real.pi * nu N) * (Real.pi / 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 1 / (2 * nu N) := by field_simp

/-! ## Integrability of `Y^{−2}` -/

lemma norm_Yb_inv_sq (N β : ℝ) : ‖(Yb N β)⁻¹ ^ 2‖ = (‖Yb N β‖ ^ 2)⁻¹ := by
  rw [norm_pow, norm_inv, inv_pow]

lemma integrable_normYb_inv_sq {N : ℝ} (hN : 0 < lam * N) : Integrable fun β : ℝ => (‖Yb N β‖ ^ 2)⁻¹ := by
  have hν := nu_pos_of hN
  have hc0 : (2 * Real.pi / nu N) ≠ 0 := by positivity
  have h := (integrable_inv_one_add_sq.comp_mul_left' hc0).const_mul ((nu N ^ 2)⁻¹)
  refine h.congr (ae_of_all _ fun β => ?_)
  simp only
  rw [normSq_Yb]
  field_simp

/-- **Lemma 4.2, absolute convergence**: `β ↦ Y(β)^{−2} e(−nβ)` is integrable. -/
theorem integrable_Yb_sq {N : ℝ} (hN : 0 < lam * N) (n : ℤ) :
    Integrable fun β : ℝ => (Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β) := by
  have hY : Continuous fun β : ℝ => (Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β) := by
    refine ((Continuous.inv₀ (by unfold Yb; fun_prop) (fun β => Yb_ne_zero hN β)).pow 2).mul ?_
    exact continuous_eAdd.comp (continuous_const.mul continuous_id)
  refine (integrable_normYb_inv_sq hN).mono' hY.aestronglyMeasurable (ae_of_all _ fun β => ?_)
  rw [norm_mul, norm_eAdd, mul_one, norm_Yb_inv_sq]

/-! ## `∫_0^∞ t e^{−st} dt = s^{−2}` -/

lemma hasDerivAt_prim {s : ℂ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => -(((t : ℂ) / s + 1 / s ^ 2) * cexp (-(s * t)))) ((t : ℂ) * cexp (-(s * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) / s + 1 / s ^ 2) (1 / s) t := by
    have := ((hasDerivAt_id (t : ℝ)).ofReal_comp).div_const s
    simpa using this.add_const (1 / s ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => cexp (-(s * t))) (cexp (-(s * t)) * (-s)) t := by
    have h3 : HasDerivAt (fun t : ℝ => -(s * (t : ℂ))) (-s) t := by
      have h4 : HasDerivAt (fun t : ℝ => s * (t : ℂ)) s t := by
        simpa using ((hasDerivAt_id (t : ℝ)).ofReal_comp).const_mul s
      exact h4.neg
    exact h3.cexp
  convert (h1.mul h2).neg using 1
  field_simp
  ring

lemma norm_cexp_neg_mul (s : ℂ) (t : ℝ) : ‖cexp (-(s * t))‖ = Real.exp (-(s.re * t)) := by
  rw [Complex.norm_exp]; congr 1; simp

/-- `∫_0^∞ t e^{−st} dt = 1/s²` for `Re s > 0`. -/
theorem integral_t_mul_exp_neg {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) * cexp (-(s * t)) = 1 / s ^ 2 := by
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have hint : IntegrableOn (fun t : ℝ => (t : ℂ) * cexp (-(s * t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := s.re) (by norm_num) one_pos hs
    refine (h.norm).mono' ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := mem_Ioi.1 ht
      simp only [norm_mul, norm_cexp_neg_mul, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, abs_of_pos ht0]
      rw [abs_of_pos (Real.exp_pos _), neg_mul]
  have hlim : Tendsto (fun t : ℝ => -(((t : ℂ) / s + 1 / s ^ 2) * cexp (-(s * t)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s.re hs
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 s.re hs
    have hsum := (h1.const_mul (‖s‖⁻¹)).add (h0.const_mul (‖s‖⁻¹ ^ 2))
    rw [mul_zero, mul_zero, add_zero] at hsum
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hsum
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [norm_neg, norm_mul, norm_cexp_neg_mul, Real.rpow_one, Real.rpow_zero, one_mul]
    have : ‖(t : ℂ) / s + 1 / s ^ 2‖ ≤ ‖s‖⁻¹ * t + ‖s‖⁻¹ ^ 2 := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, norm_one, norm_pow]
      field_simp
    calc ‖(t : ℂ) / s + 1 / s ^ 2‖ * Real.exp (-(s.re * t))
        ≤ (‖s‖⁻¹ * t + ‖s‖⁻¹ ^ 2) * Real.exp (-(s.re * t)) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring_nf
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    (f := fun t : ℝ => -(((t : ℂ) / s + 1 / s ^ 2) * cexp (-(s * t))))
    ((hasDerivAt_prim hs0 0).continuousAt.continuousWithinAt) (fun t _ => hasDerivAt_prim hs0 t) hint hlim
  rw [h]
  simp

/-! ## Fourier inversion -/

/-- `g(t) = t⁺ e^{−νt⁺}` (`= t e^{−νt}` for `t ≥ 0`, `0` for `t ≤ 0`). -/
lemma continuous_gL (N : ℝ) :
    Continuous fun t : ℝ => (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ) := by
  fun_prop

lemma gL_eq_zero {N t : ℝ} (ht : t ≤ 0) : (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ) = 0 := by
  rw [max_eq_right ht]; simp

lemma gL_eq_pos {N t : ℝ} (ht : 0 ≤ t) :
    (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ) = (t : ℂ) * cexp (-(((nu N : ℂ)) * t)) := by
  rw [max_eq_left ht]; push_cast; rfl

lemma integrable_gL {N : ℝ} (hN : 0 < lam * N) :
    Integrable fun t : ℝ => (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ) := by
  have hν := nu_pos_of hN
  have hIoi : IntegrableOn (fun t : ℝ => (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (b := nu N) (by norm_num) one_pos hν
    refine (h.norm).mono' (continuous_gL N).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
    have ht0 : 0 < t := mem_Ioi.1 ht
    rw [max_eq_left ht0.le]
    simp only [Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, neg_mul, le_refl]
  have hIic : IntegrableOn (fun t : ℝ => (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ)) (Iic 0) := by
    refine (integrableOn_zero).congr_fun (fun t ht => (gL_eq_zero (mem_Iic.1 ht)).symm) measurableSet_Iic
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact hIic.union hIoi

/-- `ĝ(ξ) = (ν + 2πiξ)^{−2}`. -/
lemma fourier_gL {N : ℝ} (hN : 0 < lam * N) (ξ : ℝ) :
    𝓕 (fun t : ℝ => (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ)) ξ =
      1 / ((nu N : ℂ) + 2 * Real.pi * I * ξ) ^ 2 := by
  have hν := nu_pos_of hN
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) (fun t ht => by
    rw [gL_eq_zero (not_lt.1 ht), smul_zero])]
  have hre : 0 < ((nu N : ℂ) + 2 * Real.pi * I * ξ).re := by simp; exact hν
  rw [← integral_t_mul_exp_neg hre]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [gL_eq_pos (mem_Ioi.1 ht).le, smul_eq_mul]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma integrable_fourier_gL {N : ℝ} (hN : 0 < lam * N) :
    Integrable (𝓕 (fun t : ℝ => (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ))) := by
  have hc : Continuous (𝓕 (fun t : ℝ => (((max t 0) * Real.exp (-(nu N * max t 0)) : ℝ) : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (integrable_gL hN)
  have hI : Integrable fun β : ℝ => (‖Yb N (-β)‖ ^ 2)⁻¹ := (integrable_normYb_inv_sq hN).comp_neg
  refine hI.mono' hc.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
  rw [fourier_gL hN, norm_div, norm_one, norm_pow, one_div]
  apply le_of_eq
  congr 2
  unfold Yb; push_cast; ring_nf

/-- **Lemma 4.2, first identity**: `∫_ℝ Y(β)^{−2} e(−nβ) dβ = n e^{−νn}` (`n ≥ 1`), `0` (`n ≤ 0`). -/
theorem laplace_Yb_sq {N : ℝ} (hN : 0 < lam * N) (n : ℤ) :
    ∫ β : ℝ, (Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β) =
      if 1 ≤ n then (((n : ℝ) * Real.exp (-(nu N * n)) : ℝ) : ℂ) else 0 := by
  have hinv := congrFun (Continuous.fourierInv_fourier_eq (continuous_gL N) (integrable_gL hN)
    (integrable_fourier_gL hN)) (n : ℝ)
  rw [Real.fourierInv_eq'] at hinv
  simp_rw [fourier_gL hN] at hinv
  have hR : (fun β : ℝ => (Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β)) =
      fun β => (fun ξ : ℝ => cexp (↑(2 * Real.pi * inner ℝ ξ (n : ℝ)) * I) •
        (1 / ((nu N : ℂ) + 2 * Real.pi * I * ξ) ^ 2)) (-β) := by
    funext β
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
    unfold Yb eAdd
    rw [mul_comm]
    congr 1
    · congr 1; push_cast; simp; ring
    · rw [one_div, ← inv_pow]; congr 2; push_cast; ring
  rw [hR, integral_neg_eq_self (fun ξ : ℝ => cexp (↑(2 * Real.pi * inner ℝ ξ (n : ℝ)) * I) •
    (1 / ((nu N : ℂ) + 2 * Real.pi * I * ξ) ^ 2)) volume, hinv]
  split_ifs with h
  · rw [max_eq_left (by exact_mod_cast (by omega : (0 : ℤ) ≤ n))]
  · rw [max_eq_right (by exact_mod_cast (by omega : n ≤ 0))]; simp

end

end Goldbach.Analytic.Farey
