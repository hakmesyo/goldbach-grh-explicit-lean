/-
Faz 5 M3. Paper Lemma 5.8 (`lem:P3c`) part (3) and proof step "Vertical edges", left edge
(notes `lemmas_4c_part1.md` P3c step 6): assuming the bound of Lemma L11 (`lem:L11`) in the form
`|L'/L(-1/2+it, χ)| ≤ log(q(|t|+2)) + c` for all `t` (the paper's `c = c_{L11}`; Lemma L11 itself
is not yet in Lean — M3b), the function `t ↦ F(-1/2+it)` is integrable and
`|J(χ,Y)| ≤ |Y|^{1/2} 𝒥_q(|θ|)`, with
`𝒥_q(ϑ) = (1/√π) ∫_0^∞ (log(q(t+2)) + c) cosh(ϑt) / (√(cosh πt) √(1/4+t²)) dt` (`Jcal`).
Inputs: Lemma G(3) for `Γ(-1/2+it)` (`norm_Gamma_neg_half_sq`, `inv_cosh_le`), (eq:Ys), and
the pairing `t ↔ -t` (`integral_neg_eq_self`, `integral_comp_abs`).
-/
import Goldbach.Analytic.ExplicitFormulaGRH

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-- `𝒥_q(ϑ)` of paper Lemma 5.8(3), with the constant `c` (paper: `c = c_{L11}`). -/
def Jcal (q c ϑ : ℝ) : ℝ :=
  1 / √Real.pi * ∫ t in Ioi (0 : ℝ), (Real.log (q * (t + 2)) + c) * Real.cosh (ϑ * t) /
    (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))

variable {q : ℕ} [NeZero q]

/-- `J(χ,Y) = (1/2π) ∫_ℝ F(-1/2+it) dt` (paper Lemma 5.8(3)). -/
def Jfun (χ : DirichletCharacter ℂ q) (Y : ℂ) : ℂ :=
  1 / (2 * Real.pi) * ∫ t : ℝ, explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I)

/-- The integrand of `J` is the paper's `(-L'/L)(-1/2+it) Γ(-1/2+it) Y^{1/2-it}`. -/
lemma explicitIntegrand_left (χ : DirichletCharacter ℂ q) (Y : ℂ) (t : ℝ) :
    explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I) =
      -(deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) / LFunction χ ((-1 / 2 : ℂ) + t * I)) *
        Gamma ((-1 / 2 : ℂ) + t * I) * Y ^ ((1 / 2 : ℂ) - t * I) := by
  simp only [explicitIntegrand]
  congr 2
  ring

/-- `‖Γ(-1/2+it)‖ = √π / (√(cosh πt) √(1/4+t²))` (Lemma G(3)). -/
lemma norm_Gamma_neg_half_eq (t : ℝ) :
    ‖Gamma ((-1 / 2 : ℂ) + t * I)‖ =
      √Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2)) := by
  have h := norm_Gamma_neg_half_sq t
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have h4 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
  rw [← Real.sqrt_sq (norm_nonneg _), h, Real.sqrt_div' _ (by positivity),
    Real.sqrt_mul h4.le, mul_comm (√(1 / 4 + t ^ 2))]

/-- `‖Y^{-(-1/2+it)}‖ = ‖Y‖^{1/2} e^{t arg Y}` (eq:Ys). -/
lemma norm_cpow_left {Y : ℂ} (hY : Y ≠ 0) (t : ℝ) :
    ‖Y ^ (-((-1 / 2 : ℂ) + t * I))‖ = ‖Y‖ ^ (1 / 2 : ℝ) * Real.exp (t * arg Y) := by
  rw [norm_cpow_of_ne_zero hY]
  have hre : (-((-1 / 2 : ℂ) + t * I)).re = 1 / 2 := by simp; norm_num
  have him : (-((-1 / 2 : ℂ) + t * I)).im = -t := by simp
  rw [hre, him, div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  ring

/-- The (real) majorant `g(t) = (log(q(t+2)) + c) √π / (√(cosh πt) √(1/4+t²))`. -/
def gL (q c t : ℝ) : ℝ :=
  (Real.log (q * (t + 2)) + c) * (√Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2)))

lemma gL_abs (q c t : ℝ) :
    gL q c |t| = (Real.log (q * (|t| + 2)) + c) *
      (√Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))) := by
  have hpi := Real.pi_pos
  have e1 : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi * t) := by
    rw [show Real.pi * |t| = |Real.pi * t| by rw [abs_mul, abs_of_pos hpi], Real.cosh_abs]
  rw [gL, e1, sq_abs]

lemma continuous_gL_abs (c : ℝ) : Continuous fun t : ℝ => gL q c |t| := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  simp_rw [gL_abs]
  refine Continuous.mul ?_ ?_
  · refine (Continuous.log (by fun_prop) fun t => ?_).add continuous_const
    have : (0 : ℝ) < q * (|t| + 2) := by positivity
    exact this.ne'
  · refine continuous_const.div (by fun_prop) fun t => ?_
    have : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
    have h4 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
    positivity

/-- Exponential majorant of `g(|t|) e^{θt}`: `≤ B e^{-(ε/2)|t|}`, `ε = π/2 - |θ|`. -/
lemma gL_bound (c : ℝ) {θ : ℝ} (hθ : |θ| < Real.pi / 2) (t : ℝ) :
    |gL q c |t| * Real.exp (θ * t)| ≤
      2 * √(2 * Real.pi) * (q * (2 / (Real.pi / 2 - |θ|)) + 2 * q + |c|) *
        Real.exp (-((Real.pi / 2 - |θ|) / 2 * |t|)) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hpi := Real.pi_pos
  set ε := Real.pi / 2 - |θ| with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have h4 : (0 : ℝ) < 1 / 4 + t ^ 2 := by positivity
  -- the logarithmic factor
  have hlogpos : 0 ≤ Real.log (q * (|t| + 2)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg t])
  have hlog : |Real.log (q * (|t| + 2)) + c| ≤ q * |t| + 2 * q + |c| := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q * (|t| + 2) by positivity)
    calc |Real.log (q * (|t| + 2)) + c| ≤ |Real.log (q * (|t| + 2))| + |c| := abs_add_le _ _
      _ ≤ q * |t| + 2 * q + |c| := by rw [abs_of_nonneg hlogpos]; nlinarith
  -- the Gamma factor
  have hsq : √(1 / 4 + t ^ 2) ≥ 1 / 2 := by
    rw [ge_iff_le, Real.le_sqrt (by norm_num) h4.le]; nlinarith [sq_nonneg t]
  have hcosh : 1 / √(Real.cosh (Real.pi * t)) ≤ √2 * Real.exp (-(Real.pi * |t|) / 2) := by
    have h := inv_cosh_le t
    have hs : √(1 / Real.cosh (Real.pi * t)) ≤ √(2 * Real.exp (-(Real.pi * |t|))) :=
      Real.sqrt_le_sqrt h
    rw [Real.sqrt_div' _ hc.le, Real.sqrt_one, Real.sqrt_mul (by norm_num)] at hs
    have he : √(Real.exp (-(Real.pi * |t|))) = Real.exp (-(Real.pi * |t|) / 2) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      ring_nf
    rwa [he] at hs
  have hG : √Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2)) ≤
      2 * √(2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2) := by
    have hsc : 0 < √(Real.cosh (Real.pi * t)) := Real.sqrt_pos.2 hc
    rw [div_mul_eq_div_div, div_le_iff₀ (by linarith)]
    calc √Real.pi / √(Real.cosh (Real.pi * t)) = √Real.pi * (1 / √(Real.cosh (Real.pi * t))) := by
          ring
      _ ≤ √Real.pi * (√2 * Real.exp (-(Real.pi * |t|) / 2)) :=
          mul_le_mul_of_nonneg_left hcosh (Real.sqrt_nonneg _)
      _ = 2 * √(2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2) * (1 / 2) := by
          rw [Real.sqrt_mul (by norm_num)]; ring
      _ ≤ 2 * √(2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2) * √(1 / 4 + t ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have hGpos : 0 ≤ √Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2)) := by positivity
  -- the exponential factor
  have hexp : Real.exp (θ * t) ≤ Real.exp (|θ| * |t|) := by
    apply Real.exp_le_exp.2
    rw [← abs_mul]; exact le_abs_self _
  -- |t| e^{-ε|t|/2} ≤ 2/ε
  have htt : |t| * Real.exp (-(ε / 2 * |t|)) ≤ 2 / ε := by
    have h := Real.add_one_le_exp (ε / 2 * |t|)
    rw [le_div_iff₀ hε0]
    have hpos := Real.exp_pos (ε / 2 * |t|)
    have e : Real.exp (-(ε / 2 * |t|)) * Real.exp (ε / 2 * |t|) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [abs_nonneg t, Real.exp_pos (-(ε / 2 * |t|))]
  rw [gL_abs, abs_mul, abs_mul, abs_of_nonneg hGpos, abs_of_pos (Real.exp_pos _)]
  have hprod : Real.exp (-(Real.pi * |t|) / 2) * Real.exp (|θ| * |t|) =
      Real.exp (-(ε / 2 * |t|)) * Real.exp (-(ε / 2 * |t|)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hε]; ring
  have hE1 : Real.exp (-(ε / 2 * |t|)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := abs_nonneg t; nlinarith
  calc |Real.log (q * (|t| + 2)) + c| *
        (√Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))) * Real.exp (θ * t)
      ≤ (q * |t| + 2 * q + |c|) * (2 * √(2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2)) *
          Real.exp (|θ| * |t|) := by
        apply mul_le_mul (mul_le_mul hlog hG hGpos (by positivity)) hexp (by positivity)
        positivity
    _ = 2 * √(2 * Real.pi) * ((q * (|t| * Real.exp (-(ε / 2 * |t|))) +
          (2 * q + |c|) * Real.exp (-(ε / 2 * |t|))) * Real.exp (-(ε / 2 * |t|))) := by
        linear_combination (↑q * |t| + 2 * ↑q + |c|) * (2 * √(2 * Real.pi)) * hprod
    _ ≤ 2 * √(2 * Real.pi) * ((q * (2 / ε) + (2 * q + |c|) * 1) *
          Real.exp (-(ε / 2 * |t|))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have h1 := mul_le_mul_of_nonneg_left htt (show (0 : ℝ) ≤ q by linarith)
        have h2 := mul_le_mul_of_nonneg_left hE1 (show (0 : ℝ) ≤ 2 * q + |c| by positivity)
        linarith
    _ = _ := by ring

/-- **Left edge, given L11** (paper Lemma 5.8(3) and proof "Vertical edges"): if
`|L'/L(-1/2+it,χ)| ≤ log(q(|t|+2)) + c` for all real `t` (Lemma L11 with `c = c_{L11}`), then for
`Re Y > 0` the function `t ↦ F(-1/2+it)` is integrable and `|J(χ,Y)| ≤ |Y|^{1/2} 𝒥_q(|θ|)`,
`θ = arg Y`. -/
theorem left_edge_of_L11 {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {Y : ℂ}
    (hYre : 0 < Y.re) {c : ℝ}
    (hL11 : ∀ t : ℝ, ‖deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) /
      LFunction χ ((-1 / 2 : ℂ) + t * I)‖ ≤ Real.log (q * (|t| + 2)) + c) :
    Integrable (fun t : ℝ => explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I)) ∧
      ‖Jfun χ Y‖ ≤ ‖Y‖ ^ (1 / 2 : ℝ) * Jcal q c |arg Y| := by
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  have harg : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYre)
  set θ := arg Y with hθ
  set ε := Real.pi / 2 - |θ| with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hpi := Real.pi_pos
  set H : ℝ → ℝ := fun t => gL q c |t| * Real.exp (θ * t) with hH
  have hHc : Continuous H := (continuous_gL_abs c).mul (by fun_prop)
  have hHi : Integrable H := by
    refine ((integrable_exp_neg_mul_abs (show 0 < ε / 2 by linarith)).const_mul
      (2 * √(2 * Real.pi) * (q * (2 / ε) + 2 * q + |c|))).mono' hHc.aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact gL_bound c harg t
  -- pointwise bound of the integrand of `J`
  have hpt : ∀ t : ℝ, ‖explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I)‖ ≤ ‖Y‖ ^ (1 / 2 : ℝ) * H t := by
    intro t
    unfold explicitIntegrand
    rw [norm_mul, norm_mul, norm_neg, norm_Gamma_neg_half_eq, norm_cpow_left hY]
    simp only [hH]
    rw [gL_abs]
    have hGpos : 0 ≤ √Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2)) := by positivity
    calc ‖deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) / LFunction χ ((-1 / 2 : ℂ) + t * I)‖ *
          (√Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))) *
            (‖Y‖ ^ (1 / 2 : ℝ) * Real.exp (t * θ))
        ≤ (Real.log (q * (|t| + 2)) + c) *
          (√Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))) *
            (‖Y‖ ^ (1 / 2 : ℝ) * Real.exp (t * θ)) := by
          gcongr
          exact hL11 t
      _ = _ := by rw [mul_comm t θ]; ring
  -- continuity of the integrand
  have hFc : Continuous fun t : ℝ => explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I) := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hre : ((-1 / 2 : ℂ) + t * I).re = -1 / 2 := by simp
    have hL : LFunction χ ((-1 / 2 : ℂ) + t * I) ≠ 0 := by
      intro h0
      have := (lemmaZ_2_zeros hχ (by rw [hre]) (by rw [hre]; norm_num)).1 h0
      have := congrArg re this.2.2
      rw [hre] at this; norm_num at this
    have hd := lemmaZ_4_differentiableAt_wide hχ hY (s := (-1 / 2 : ℂ) + t * I)
      (by rw [hre]; norm_num)
      (fun h => by have := congrArg re h; rw [hre] at this; norm_num at this)
      (fun _ h => by have := congrArg re h; rw [hre] at this; norm_num at this) hL
    exact ContinuousAt.comp (g := explicitIntegrand χ Y) hd.continuousAt
      (by fun_prop : ContinuousAt (fun t : ℝ => (-1 / 2 : ℂ) + (t : ℂ) * I) t)
  have hFi : Integrable fun t : ℝ => explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I) :=
    (hHi.const_mul (‖Y‖ ^ (1 / 2 : ℝ))).mono' hFc.aestronglyMeasurable
      (Eventually.of_forall hpt)
  refine ⟨hFi, ?_⟩
  -- the integral of the majorant: pairing `t ↔ -t`
  have hpair : ∫ t, H t = 2 * ∫ t in Ioi (0 : ℝ), gL q c t * Real.cosh (θ * t) := by
    have hneg : ∫ t, H (-t) = ∫ t, H t := integral_neg_eq_self H volume
    have hsum : ∫ t, H t = (1 / 2) * ∫ t, (H t + H (-t)) := by
      rw [integral_add hHi hHi.comp_neg, hneg]; ring
    have hsym : ∀ t, H t + H (-t) = 2 * (gL q c |t| * Real.cosh (θ * |t|)) := by
      intro t
      simp only [hH, abs_neg]
      have hc : Real.cosh (θ * |t|) = Real.cosh (θ * t) := by
        rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]
        · rw [h, mul_neg, Real.cosh_neg]
      rw [hc, Real.cosh_eq]
      have e : θ * -t = -(θ * t) := by ring
      rw [e]; ring
    rw [hsum]
    simp_rw [hsym]
    rw [integral_const_mul, integral_comp_abs (f := fun t => gL q c t * Real.cosh (θ * t))]
    ring
  have hJcal : 1 / (2 * Real.pi) * (2 * ∫ t in Ioi (0 : ℝ), gL q c t * Real.cosh (θ * t)) =
      Jcal q c |θ| := by
    have hc : ∀ t, Real.cosh (|θ| * t) = Real.cosh (θ * t) := by
      intro t
      rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
      · rw [h, neg_mul, Real.cosh_neg]
    simp only [Jcal, hc, gL]
    have e : ∀ t : ℝ, (Real.log (q * (t + 2)) + c) *
        (√Real.pi / (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))) * Real.cosh (θ * t) =
        √Real.pi * ((Real.log (q * (t + 2)) + c) * Real.cosh (θ * t) /
          (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))) := fun t => by ring
    simp_rw [e]
    rw [integral_const_mul]
    have key : ∀ x : ℝ, 1 / (2 * Real.pi) * (2 * (√Real.pi * x)) = 1 / √Real.pi * x := by
      intro x
      have hsp : 0 < √Real.pi := Real.sqrt_pos.2 hpi
      have hss : Real.pi = √Real.pi * √Real.pi := (Real.mul_self_sqrt hpi.le).symm
      set r := √Real.pi with hr
      rw [hss]
      field_simp
    exact key _
  -- conclusion
  unfold Jfun
  rw [norm_mul]
  have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hpi]
  rw [hn]
  have hI := norm_integral_le_of_norm_le (hHi.const_mul (‖Y‖ ^ (1 / 2 : ℝ)))
    (Eventually.of_forall hpt)
  rw [integral_const_mul, hpair] at hI
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I)‖
      ≤ 1 / (2 * Real.pi) * (‖Y‖ ^ (1 / 2 : ℝ) *
          (2 * ∫ t in Ioi (0 : ℝ), gL q c t * Real.cosh (θ * t))) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = ‖Y‖ ^ (1 / 2 : ℝ) * (1 / (2 * Real.pi) *
          (2 * ∫ t in Ioi (0 : ℝ), gL q c t * Real.cosh (θ * t))) := by ring
    _ = ‖Y‖ ^ (1 / 2 : ℝ) * Jcal q c |θ| := by rw [hJcal]

/-- **Lemma 5.8 (P3c), assembled modulo L11**: GRH, (D1), (D2) and the L11 bound (with any
constant `c`) give, for χ primitive and `Re Y > 0`,
`f_χ(Y) = 𝟙_{q=1}/Y - ∑_ρ m_ρ Γ(ρ) Y^{-ρ} + R₀(χ,Y) + J(χ,Y)` and
`|J(χ,Y)| ≤ |Y|^{1/2} 𝒥_q(|θ|)`. -/
theorem explicit_formula_of_L11 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used)
    (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {Y : ℂ}
    (hYre : 0 < Y.re) {c : ℝ}
    (hL11 : ∀ t : ℝ, ‖deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) /
      LFunction χ ((-1 / 2 : ℂ) + t * I)‖ ≤ Real.log (q * (|t| + 2)) + c) :
    fchi χ Y = (if q = 1 then Y⁻¹ else 0) - ∑' ρ, zeroTerm χ Y ρ + R0 χ Y + Jfun χ Y ∧
      ‖Jfun χ Y‖ ≤ ‖Y‖ ^ (1 / 2 : ℝ) * Jcal q c |arg Y| := by
  obtain ⟨hint, hJ⟩ := left_edge_of_L11 hχ hYre hL11
  exact ⟨explicit_formula hGRH hD1 hD2 hχ hYre hint, hJ⟩

/-! ### Lemma 5.9 (P3c*), parts (3)–(4) -/

/-- `c_e = ∑_{n≥1} Λ(n) e^{-n}` (paper Lemma 5.9). -/
def ce : ℝ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Real.exp (-(n : ℝ))

lemma summable_ce : Summable fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℝ) *
    Real.exp (-(n : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.exp_pos _).le) (fun n => ?_) (Real.summable_pow_mul_exp_neg_nat_mul 1 one_pos)
  have h1 : (ArithmeticFunction.vonMangoldt n : ℝ) ≤ (n : ℝ) ^ 1 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by exact_mod_cast h)
      have := ArithmeticFunction.vonMangoldt_le_log (n := n)
      simp only [pow_one]; linarith
  have e : Real.exp (-(n : ℝ)) = Real.exp (-1 * (n : ℝ)) := by ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

lemma ce_nonneg : 0 ≤ ce :=
  tsum_nonneg fun _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le

/-- `|f_χ(1) - 𝟙_{q=1}| ≤ 𝖿₁ = max(1, c_e)` (paper Lemma 5.9, proof of (3)). -/
lemma norm_fchi_one_sub_le (χ : DirichletCharacter ℂ q) :
    ‖fchi χ 1 - (if q = 1 then 1 else 0)‖ ≤ max 1 ce := by
  have hterm : ∀ n : ℕ, ‖χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * exp (-((n : ℂ) * 1))‖ ≤
      (ArithmeticFunction.vonMangoldt n : ℝ) * Real.exp (-(n : ℝ)) := by
    intro n
    rw [norm_mul, norm_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← ofReal_natCast, ← ofReal_neg,
      ← ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have h0 : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * Real.exp (-(n : ℝ)) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
    nlinarith [Real.exp_pos (-(n : ℝ)), ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  have hsn : Summable fun n : ℕ =>
      ‖χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * exp (-((n : ℂ) * 1))‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm summable_ce
  have hf : ‖fchi χ 1‖ ≤ ce :=
    (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hterm summable_ce)
  split_ifs with hq
  · subst hq
    -- `χ` is trivial: `f_χ(1) = c_e`
    have hχ1 : χ = 1 := DirichletCharacter.level_one χ
    have hval : fchi χ 1 = (ce : ℂ) := by
      rw [fchi, ce, ofReal_tsum]
      congr 1; funext n
      rw [hχ1, MulChar.one_apply (isUnit_of_subsingleton _), one_mul, mul_one]
      push_cast; ring_nf
    rw [hval, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := ce_nonneg
    rcases le_total ce 1 with h | h
    · rw [abs_of_nonpos (by linarith)]; have := le_max_left 1 ce; linarith
    · rw [abs_of_nonneg (by linarith)]; have := le_max_right 1 ce; linarith
  · rw [sub_zero]; exact hf.trans (le_max_right _ _)

/-- `Z_χ(0) = ∑_ρ m_ρ |Γ(ρ)|` (the zero sum at `Y = 1`; paper: `Z_χ(0) ≤ Ẑ_q(0)` by Lemma 5.10,
P3d; in Lean `Goldbach.Analytic.Zchi_le_Zhat` with `Zchi0_eq_Zchi`, M4). -/
def Zchi0 (χ : DirichletCharacter ℂ q) : ℝ := ∑' ρ, ‖zeroTerm χ 1 ρ‖

/-- **Lemma 5.9(3) (P3c*(3)), first inequality**, modulo L11: under GRH, (D1), (D2) and the L11
bound with constant `c`, `|R₀(χ,1)| ≤ 𝖿₁ + Z_χ(0) + 𝒥_q(0)`, `𝖿₁ = max(1, c_e)`. (The second
inequality `Z_χ(0) + 𝒥_q(0) ≤ Ẑ_{q'}(0) + 𝒥_{q'}(0)` is `Goldbach.Analytic.norm_R0_one_le_Rcal`,
`ZeroSums.lean`, M4; the L11 bound is `Goldbach.Analytic.L11_statement_holds`, M3b.) -/
theorem norm_R0_one_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {c : ℝ}
    (hL11 : ∀ t : ℝ, ‖deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) /
      LFunction χ ((-1 / 2 : ℂ) + t * I)‖ ≤ Real.log (q * (|t| + 2)) + c) :
    ‖R0 χ 1‖ ≤ max 1 ce + Zchi0 χ + Jcal q c 0 := by
  obtain ⟨hF, hJ⟩ := explicit_formula_of_L11 hGRH hD1 hD2 hχ (Y := 1) (by simp) hL11
  have hR : R0 χ 1 = (fchi χ 1 - (if q = 1 then 1 else 0)) + ∑' ρ, zeroTerm χ 1 ρ -
      Jfun χ 1 := by
    rw [hF]; split_ifs <;> simp <;> ring
  rw [norm_one, Real.one_rpow, one_mul, arg_one, abs_zero] at hJ
  have hZ : ‖∑' ρ, zeroTerm χ 1 ρ‖ ≤ Zchi0 χ :=
    norm_tsum_le_tsum_norm (summable_zeroTerm hGRH hD1 hD2 hχ (Y := 1) (by simp))
  rw [hR]
  calc ‖fchi χ 1 - (if q = 1 then 1 else 0) + ∑' ρ, zeroTerm χ 1 ρ - Jfun χ 1‖
      ≤ ‖fchi χ 1 - (if q = 1 then 1 else 0)‖ + ‖∑' ρ, zeroTerm χ 1 ρ‖ + ‖Jfun χ 1‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ max 1 ce + Zchi0 χ + Jcal q c 0 :=
        add_le_add (add_le_add (norm_fchi_one_sub_le χ) hZ) hJ

/-- `|log Y| ≤ |log |Y|| + |arg Y|`. -/
lemma norm_log_le (Y : ℂ) : ‖log Y‖ ≤ |Real.log ‖Y‖| + |arg Y| := by
  have := Complex.norm_le_abs_re_add_abs_im (log Y)
  rwa [log_re, log_im] at this

/-- **Lemma 5.9(3) (P3c*(3)), second inequality**, modulo L11: for `Re Y > 0`,
`|R₀(χ,Y)| ≤ (𝖿₁ + Z_χ(0) + 𝒥_q(0)) + m (|log|Y|| + |θ|)`, `m = 𝟙^ev(χ)` (`ordZero`). -/
theorem norm_R0_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {c : ℝ}
    (hL11 : ∀ t : ℝ, ‖deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) /
      LFunction χ ((-1 / 2 : ℂ) + t * I)‖ ≤ Real.log (q * (|t| + 2)) + c)
    {Y : ℂ} (hYre : 0 < Y.re) :
    ‖R0 χ Y‖ ≤ (max 1 ce + Zchi0 χ + Jcal q c 0) +
      (ordZero χ : ℝ) * (|Real.log ‖Y‖| + |arg Y|) := by
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  rw [R0_eq_R0_one_add hχ hY]
  refine (norm_add_le _ _).trans (add_le_add (norm_R0_one_le hGRH hD1 hD2 hχ hL11) ?_)
  rw [norm_mul, norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_log_le Y) (Nat.cast_nonneg _)

end

end Goldbach.Analytic
