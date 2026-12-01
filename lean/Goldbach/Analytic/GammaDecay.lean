/-
Faz 5 M1 (library module; migrated from `Goldbach/Pilot/GammaDecay.lean`, results/faz5_pilot/20261127-142242).
Lemma G of `code/notes/lemmas_4c_part1.md`:
  G1 rotated Gamma integral `∫_0^∞ e^{-xW} x^{s-1} dx = Γ(s) W^{-s}` (Re W > 0, Re s > 0);
  G2 vertical decay `‖Γ(σ+it)‖ ≤ Γ(σ) (1/cos φ)^σ e^{-φ t}` (|φ| < π/2);
  G3 `‖Γ(1/2+iy)‖² = π / cosh(π y)`.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds


open Complex Set MeasureTheory Filter Topology

namespace Goldbach.Analytic

noncomputable section

/-- The rotated Gamma integral. -/
def rotInt (s W : ℂ) : ℂ := ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (s - 1) * exp (-(W * x))

lemma norm_rotIntegrand (s W : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s - 1) * exp (-(W * x))‖ = x ^ (s.re - 1) * Real.exp (-(W.re * x)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx, norm_exp]
  simp

lemma integrableOn_rpow_exp (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * Real.exp (-(b * x))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := b)
    (by linarith) one_pos hb
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [Real.rpow_one, neg_mul]

lemma continuousAt_ofReal_cpow (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun x : ℝ => (x : ℂ) ^ (s - 1)) x := by
  have : ContinuousAt (fun z : ℂ => z ^ (s - 1)) ↑x :=
    continuousAt_cpow_const <| ofReal_mem_slitPlane.2 hx
  exact ContinuousAt.comp this continuous_ofReal.continuousAt

lemma continuousOn_rotIntegrand (s W : ℂ) :
    ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * exp (-(W * x))) (Ioi 0) := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.mul ?_ (by fun_prop)
  exact continuousAt_ofReal_cpow s hx

lemma integrableOn_rotIntegrand {s W : ℂ} (hs : 0 < s.re) (hW : 0 < W.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * exp (-(W * x))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_rpow_exp s.re W.re hs hW)
    ((continuousOn_rotIntegrand s W).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_rotIntegrand s W hx]

/-- `rotInt s` is complex differentiable on the right half-plane. -/
lemma differentiableOn_rotInt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableOn ℂ (rotInt s) {W : ℂ | 0 < W.re} := by
  intro W₀ hW₀
  have hW₀' : 0 < W₀.re := hW₀
  set c : ℝ := W₀.re / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  -- derivative of the integrand in `W`
  set F' : ℂ → ℝ → ℂ := fun W x => (x : ℂ) ^ (s - 1) * (exp (-(W * x)) * (-(x : ℂ))) with hF'
  have hball : ∀ W ∈ Metric.ball W₀ c, c < W.re := by
    intro W hW
    have h1 : |W.re - W₀.re| < c := by
      have := abs_re_le_norm (W - W₀)
      rw [Metric.mem_ball, dist_eq_norm] at hW
      simp only [sub_re] at this; linarith
    rw [abs_lt] at h1; rw [hc] at h1 ⊢; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun W x => (x : ℂ) ^ (s - 1) * exp (-(W * x))) (F' := F')
    (bound := fun x : ℝ => x ^ ((s.re + 1) - 1) * Real.exp (-(c * x)))
    (x₀ := W₀) (Metric.ball_mem_nhds W₀ hcpos)
    (Eventually.of_forall fun W =>
      (continuousOn_rotIntegrand s W).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_rotIntegrand hs hW₀')
    (by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro x hx
      exact ((continuousAt_ofReal_cpow s hx).mul (by fun_prop)).continuousWithinAt)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx W hW
      have hx' : (0 : ℝ) < x := hx
      have e1 : ‖F' W x‖ = x ^ (s.re - 1) * Real.exp (-(W.re * x)) * x := by
        simp only [hF', norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx', norm_exp,
          norm_real, Real.norm_eq_abs, abs_of_pos hx']
        simp only [neg_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, one_re]
        ring
      rw [e1, show s.re + 1 - 1 = (s.re - 1) + 1 by ring, Real.rpow_add_one hx'.ne']
      have : Real.exp (-(W.re * x)) ≤ Real.exp (-(c * x)) := by
        apply Real.exp_le_exp.2
        have := hball W hW
        nlinarith
      have hp : 0 ≤ x ^ (s.re - 1) := Real.rpow_nonneg hx'.le _
      calc x ^ (s.re - 1) * Real.exp (-(W.re * x)) * x
          = (x ^ (s.re - 1) * x) * Real.exp (-(W.re * x)) := by ring
        _ ≤ (x ^ (s.re - 1) * x) * Real.exp (-(c * x)) :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hp hx'.le))
    (integrableOn_rpow_exp (s.re + 1) c (by linarith) hcpos)
    (by
      refine Eventually.of_forall fun x W _ => ?_
      have h1 : HasDerivAt (fun W : ℂ => -(W * x)) (-(x : ℂ)) W := by
        have := (hasDerivAt_id W).const_mul (-(x : ℂ))
        convert this using 1
        · ext y; simp only [id]; ring
        · simp
      exact h1.cexp.const_mul _)
  exact key.2.differentiableAt.differentiableWithinAt

lemma cpow_neg_ofReal_eq {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (1 / (r : ℂ)) ^ s = (r : ℂ) ^ (-s) := by
  rw [one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm),
    cpow_neg]

/-- **G1.** Rotated Gamma integral — paper Lemma 5.3(1) (`lem:G`), notes part 1 Lemma G.1:
`∫_0^∞ e^{-xW} x^{s-1} dx = Γ(s) W^{-s}` for `Re W > 0`, `Re s > 0`. -/
theorem rotInt_eq {s W : ℂ} (hs : 0 < s.re) (hW : 0 < W.re) :
    rotInt s W = Gamma s * W ^ (-s) := by
  set U : Set ℂ := {W : ℂ | 0 < W.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : AnalyticOnNhd ℂ (rotInt s) U := (differentiableOn_rotInt hs).analyticOnNhd hUo
  have hG : AnalyticOnNhd ℂ (fun W => Gamma s * W ^ (-s)) U := by
    refine DifferentiableOn.analyticOnNhd (fun W hW => ?_) hUo
    exact ((differentiableAt_id.cpow_const (Or.inl hW)).const_mul _).differentiableWithinAt
  have hreal : ∀ r : ℝ, 0 < r → rotInt s r = Gamma s * (r : ℂ) ^ (-s) := by
    intro r hr
    rw [rotInt, integral_cpow_mul_exp_neg_mul_Ioi hs hr, cpow_neg_ofReal_eq hr, mul_comm]
  -- the points `1 + 1/(n+1)` accumulate at `1`
  set u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) with hu
  have hu_tend : Tendsto u atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using h0.const_add 1
      have := (continuous_ofReal.tendsto 1).comp h1
      simpa [hu, Function.comp_def] using this
    · simp only [hu, mem_compl_iff, mem_singleton_iff]
      intro h
      have h' : (1 + 1 / ((n : ℝ) + 1)) = 1 := by exact_mod_cast h
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), rotInt s z = Gamma s * z ^ (-s) := by
    refine hu_tend.frequently (Frequently.of_forall fun n => ?_)
    exact hreal _ (by positivity)
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  exact hF.eqOn_of_preconnected_of_frequently_eq hG
    ((convex_halfSpace_re_gt 0).isPreconnected) h1U hfreq hW

/-- **G2** — paper Lemma 5.3(2), notes Lemma G.2 (with `φ = sgn(t)(π/2 - δ)`). Vertical decay of Γ: for `σ > 0` and `|φ| < π/2`,
`‖Γ(σ + it)‖ ≤ Γ(σ) (1/cos φ)^σ e^{-φ t}`. -/
theorem norm_Gamma_le (σ t φ : ℝ) (hσ : 0 < σ) (hφ : |φ| < Real.pi / 2) :
    ‖Gamma (σ + t * I)‖ ≤
      Real.Gamma σ * (1 / Real.cos φ) ^ σ * Real.exp (-(φ * t)) := by
  set s : ℂ := σ + t * I with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.1 hφ)
  set W : ℂ := cos (φ : ℂ) + sin (φ : ℂ) * I with hWdef
  have hWre : W.re = Real.cos φ := by simp [hWdef, cos_ofReal_re]
  have hWne : W ≠ 0 := fun h => by
    have := congrArg re h; rw [hWre] at this; simp at this; linarith
  have hG1 := rotInt_eq (s := s) (W := W) (by rw [hsre]; exact hσ) (by rw [hWre]; exact hcos)
  -- norm of `W^{-s}`
  have hWnorm : ‖W‖ = 1 := by
    rw [hWdef]; exact norm_cos_add_sin_mul_I φ
  have hWarg : arg W = φ := by
    rw [hWdef]
    refine arg_cos_add_sin_mul_I ⟨?_, ?_⟩ <;>
      · have := abs_lt.1 hφ; have := Real.pi_pos; linarith
  have hpow : ‖W ^ (-s)‖ = Real.exp (φ * t) := by
    rw [norm_cpow_of_ne_zero hWne, hWnorm, hWarg]
    simp [hsim, Real.exp_neg]
  -- bound of the integral
  have hint : ‖rotInt s W‖ ≤ Real.Gamma σ * (1 / Real.cos φ) ^ σ := by
    calc ‖rotInt s W‖ ≤ ∫ x : ℝ in Ioi 0, ‖(x : ℂ) ^ (s - 1) * exp (-(W * x))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x : ℝ in Ioi 0, x ^ (σ - 1) * Real.exp (-(Real.cos φ * x)) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
          rw [norm_rotIntegrand s W hx, hsre, hWre]
      _ = (1 / Real.cos φ) ^ σ * Real.Gamma σ := Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hcos
      _ = Real.Gamma σ * (1 / Real.cos φ) ^ σ := mul_comm _ _
  rw [hG1, norm_mul, hpow] at hint
  have hexp : 0 < Real.exp (φ * t) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ hexp]
  exact hint

/-- **G3** — paper Lemma 5.3(3), first identity; notes Lemma G.3. `‖Γ(1/2 + iy)‖² = π / cosh(π y)`. -/
theorem norm_Gamma_half_sq (y : ℝ) :
    ‖Gamma (1 / 2 + y * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * y) := by
  set z : ℂ := 1 / 2 + y * I with hz
  have h1 : 1 - z = (starRingEnd ℂ) z := by
    apply Complex.ext <;> norm_num [hz]
  have hrefl := Gamma_mul_Gamma_one_sub z
  rw [h1, Gamma_conj, mul_conj] at hrefl
  have hsin : sin (Real.pi * z) = Real.cosh (Real.pi * y) := by
    rw [hz, mul_add, sin_add, ofReal_cosh]
    have e1 : (Real.pi : ℂ) * (1 / 2) = (Real.pi / 2 : ℂ) := by ring
    rw [e1, sin_pi_div_two, cos_pi_div_two]
    have e2 : (Real.pi : ℂ) * (y * I) = ((Real.pi * y : ℝ) : ℂ) * I := by push_cast; ring
    rw [e2, cos_mul_I]
    ring
  rw [hsin] at hrefl
  rw [normSq_eq_norm_sq] at hrefl
  exact_mod_cast hrefl

/-! ### G5: the strip `-1/2 ≤ σ ≤ 2`, `|t| ≥ 1` -/

/-- `M_Γ := max_{[1/2,2]} Γ ≤ √π` (convexity of Γ, Γ(1/2) = √π, Γ(2) = 1). -/
lemma Gamma_le_sqrt_pi {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2) : Real.Gamma σ ≤ √Real.pi := by
  have hseg : σ ∈ segment ℝ (1 / 2 : ℝ) 2 := by
    rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩
  have := Real.convexOn_Gamma.le_on_segment (by norm_num : (1 / 2 : ℝ) ∈ Ioi 0)
    (by norm_num : (2 : ℝ) ∈ Ioi 0) hseg
  rw [Real.Gamma_one_half_eq, Real.Gamma_two] at this
  have hpi : (1 : ℝ) ≤ √Real.pi := by
    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
  simpa [max_eq_left hpi] using this

/-- G5 for `1/2 ≤ σ ≤ 2`, `t ≥ 1`. -/
lemma norm_Gamma_strip_pos (σ t : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2) (ht : 1 ≤ t) :
    ‖Gamma (σ + t * I)‖ ≤
      Real.exp 1 * √Real.pi * (Real.pi * t / 2) ^ 2 * Real.exp (-(Real.pi * t / 2)) := by
  have hpi := Real.pi_gt_three
  have htpos : 0 < t := by linarith
  set δ : ℝ := 1 / t with hδ
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ 1 := by rw [hδ, div_le_one htpos]; exact ht
  set φ : ℝ := Real.pi / 2 - δ with hφ
  have hφabs : |φ| < Real.pi / 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hG := norm_Gamma_le σ t φ (by linarith) hφabs
  have hcos : Real.cos φ = Real.sin δ := Real.cos_pi_div_two_sub δ
  have hsin : 2 / Real.pi * δ ≤ Real.sin δ := Real.mul_le_sin hδpos.le (by linarith)
  have hsinpos : 0 < Real.sin δ := lt_of_lt_of_le (by positivity) hsin
  -- `1 / cos φ ≤ π t / 2`
  have hinv : 1 / Real.cos φ ≤ Real.pi * t / 2 := by
    rw [hcos, div_le_iff₀ hsinpos]
    calc (1 : ℝ) = Real.pi * t / 2 * (2 / Real.pi * δ) := by
          rw [hδ]; field_simp
      _ ≤ Real.pi * t / 2 * Real.sin δ := by
          apply mul_le_mul_of_nonneg_left hsin; positivity
  have hbase : 1 ≤ Real.pi * t / 2 := by nlinarith
  have hpow : (1 / Real.cos φ) ^ σ ≤ (Real.pi * t / 2) ^ 2 := by
    calc (1 / Real.cos φ) ^ σ ≤ (Real.pi * t / 2) ^ σ :=
          Real.rpow_le_rpow (by rw [hcos]; positivity) hinv (by linarith)
      _ ≤ (Real.pi * t / 2) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hbase h2
      _ = (Real.pi * t / 2) ^ 2 := by norm_cast
  have hexp : Real.exp (-(φ * t)) = Real.exp 1 * Real.exp (-(Real.pi * t / 2)) := by
    rw [← Real.exp_add]; congr 1; rw [hφ, hδ]; field_simp; ring
  have hΓ := Gamma_le_sqrt_pi h1 h2
  have hΓpos : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos (by linarith)
  calc ‖Gamma (σ + t * I)‖ ≤ Real.Gamma σ * (1 / Real.cos φ) ^ σ * Real.exp (-(φ * t)) := hG
    _ ≤ √Real.pi * (Real.pi * t / 2) ^ 2 * (Real.exp 1 * Real.exp (-(Real.pi * t / 2))) := by
        rw [hexp]
        have hnn : 0 ≤ (1 / Real.cos φ) ^ σ := Real.rpow_nonneg (by rw [hcos]; positivity) _
        gcongr
    _ = _ := by ring

/-- G5 for `1/2 ≤ σ ≤ 2`, `|t| ≥ 1` (conjugation symmetry for `t ≤ -1`). -/
lemma norm_Gamma_strip_upper (σ t : ℝ) (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 2) (ht : 1 ≤ |t|) :
    ‖Gamma (σ + t * I)‖ ≤
      Real.exp 1 * √Real.pi * (Real.pi * |t| / 2) ^ 2 * Real.exp (-(Real.pi * |t| / 2)) := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢; exact norm_Gamma_strip_pos σ t h1 h2 ht
  · rw [abs_of_neg h] at ht ⊢
    have hc : Gamma (σ + t * I) = (starRingEnd ℂ) (Gamma (σ + (-t : ℝ) * I)) := by
      rw [← Gamma_conj]; congr 1; apply Complex.ext <;> simp
    rw [hc, Complex.norm_conj]
    exact norm_Gamma_strip_pos σ (-t) h1 h2 ht

/-- **G5** — paper Lemma 5.3(5), notes Lemma G.5. For `-1/2 ≤ σ ≤ 2` and `|t| ≥ 1`:
`‖Γ(σ+it)‖ ≤ e √π (π|t|/2)² e^{-π|t|/2}` (Lemma G.5 with `M_Γ ≤ √π`). -/
theorem norm_Gamma_strip (σ t : ℝ) (h1 : -1 / 2 ≤ σ) (h2 : σ ≤ 2) (ht : 1 ≤ |t|) :
    ‖Gamma (σ + t * I)‖ ≤
      Real.exp 1 * √Real.pi * (Real.pi * |t| / 2) ^ 2 * Real.exp (-(Real.pi * |t| / 2)) := by
  rcases le_or_gt (1 / 2) σ with h | h
  · exact norm_Gamma_strip_upper σ t h h2 ht
  · set s : ℂ := σ + t * I with hs
    have hsne : s ≠ 0 := by
      intro h0; have := congrArg im h0; simp [hs] at this
      rw [this] at ht; simp at ht; linarith
    have hsnorm : 1 ≤ ‖s‖ := by
      calc (1 : ℝ) ≤ |t| := ht
        _ = |s.im| := by simp [hs]
        _ ≤ ‖s‖ := abs_im_le_norm s
    have hrec : Gamma (s + 1) = s * Gamma s := Gamma_add_one s hsne
    have hs1 : s + 1 = ((σ + 1 : ℝ) : ℂ) + t * I := by rw [hs]; push_cast; ring
    have hup := norm_Gamma_strip_upper (σ + 1) t (by linarith) (by linarith) ht
    rw [← hs1, hrec, norm_mul] at hup
    have hΓ : ‖Gamma s‖ ≤ ‖s‖ * ‖Gamma s‖ := le_mul_of_one_le_left (norm_nonneg _) hsnorm
    exact hΓ.trans hup

end

end Goldbach.Analytic

