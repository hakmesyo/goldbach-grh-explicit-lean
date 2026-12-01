/-
Faz 5, small Lean round after M3 (`reviews/20261127-1915-critic.md` T1, T2).

* T1: `R0_one_eq_of_L11` — Lemma 5.9(2) (P3c*(2)) with the L11 bound as hypothesis instead of the
  left-edge integrability hypothesis `hleft` of `R0_one_eq` (discharged by `left_edge_of_L11`).
  So 5.9(2) is proved in Lean conditional on Lemma L11 (as a hypothesis), as is 5.8.
* T2: the integrand of `𝒥_q(ϑ)` (`Jcal`) is integrable on `(0, ∞)` for every real `c` and every
  `|ϑ| < π/2` (`integrableOn_Jcal_integrand`); hence `Jcal` is the value of a convergent integral
  (not the junk value `0` of a non-integrable Bochner integrand). Monotonicity:
  `Jcal_mono_q` (`q₁ ≤ q₂`, any `c`), `Jcal_mono_theta` (`0 ≤ ϑ₁ ≤ ϑ₂ < π/2`, `c ≥ 0`), and
  `Jcal_nonneg` (`c ≥ 0`).
-/
import Goldbach.Analytic.LeftEdge

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- **Lemma 5.9(2) (P3c*(2)), conditional on L11** (critic M3, T1): under GRH, (D1), (D2) and the
L11 bound `|L'/L(-1/2+it,χ)| ≤ log(q(|t|+2)) + c`,
`R₀(χ,1) = f_χ(1) - 𝟙_{q=1} + ∑_ρ m_ρ Γ(ρ) - J(χ,1)`. The left-edge integrability hypothesis of
`R0_one_eq` is discharged by `left_edge_of_L11`. -/
theorem R0_one_eq_of_L11 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used)
    (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {c : ℝ}
    (hL11 : ∀ t : ℝ, ‖deriv (LFunction χ) ((-1 / 2 : ℂ) + t * I) /
      LFunction χ ((-1 / 2 : ℂ) + t * I)‖ ≤ Real.log (q * (|t| + 2)) + c) :
    R0 χ 1 = fchi χ 1 - (if q = 1 then 1 else 0) +
      ∑' ρ, (analyticOrderNatAt (LFunction χ) ρ : ℂ) * (if 0 < ρ.re ∧ ρ.re < 1 then Gamma ρ else 0) -
        Jfun χ 1 :=
  R0_one_eq hGRH hD1 hD2 hχ (left_edge_of_L11 hχ (Y := 1) (by simp) hL11).1

/-- The integrand of `Jcal` (paper's `𝒥_q(ϑ)`, Lemma 5.8(3)). -/
def JcalInt (q c ϑ t : ℝ) : ℝ :=
  (Real.log (q * (t + 2)) + c) * Real.cosh (ϑ * t) /
    (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))

lemma Jcal_eq_JcalInt (q c ϑ : ℝ) :
    Jcal q c ϑ = 1 / √Real.pi * ∫ t in Ioi (0 : ℝ), JcalInt q c ϑ t := rfl

/-- `g(|t|) cosh(ϑt)` is integrable on `ℝ` for `|ϑ| < π/2` (from `gL_bound` at `±ϑ`). -/
lemma integrable_gL_cosh (c : ℝ) {ϑ : ℝ} (hϑ : |ϑ| < Real.pi / 2) :
    Integrable (fun t : ℝ => gL q c |t| * Real.cosh (ϑ * t)) := by
  set ε := Real.pi / 2 - |ϑ| with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set B := 2 * √(2 * Real.pi) * (q * (2 / ε) + 2 * q + |c|) with hB
  have hc : Continuous fun t : ℝ => gL q c |t| * Real.cosh (ϑ * t) :=
    (continuous_gL_abs c).mul (by fun_prop)
  refine ((integrable_exp_neg_mul_abs (show 0 < ε / 2 by linarith)).const_mul B).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have h1 := gL_bound (q := q) c hϑ t
  have hϑ' : |(-ϑ)| < Real.pi / 2 := by rwa [abs_neg]
  have h2 := gL_bound (q := q) c hϑ' t
  rw [abs_neg] at h2
  rw [← hε, ← hB] at h1 h2
  have e2 : Real.exp (-ϑ * t) = Real.exp (-(ϑ * t)) := by ring_nf
  rw [e2] at h2
  rw [Real.norm_eq_abs, Real.cosh_eq]
  have key : gL q c |t| * ((Real.exp (ϑ * t) + Real.exp (-(ϑ * t))) / 2) =
      (gL q c |t| * Real.exp (ϑ * t) + gL q c |t| * Real.exp (-(ϑ * t))) / 2 := by ring
  rw [key, abs_div, abs_two]
  have := abs_add_le (gL q c |t| * Real.exp (ϑ * t)) (gL q c |t| * Real.exp (-(ϑ * t)))
  linarith

omit [NeZero q] in
/-- On `(0, ∞)` the integrand of `Jcal` is `π^{-1/2} g(|t|) cosh(ϑt)`. -/
lemma JcalInt_eq_gL {c ϑ t : ℝ} (ht : 0 < t) :
    JcalInt q c ϑ t = 1 / √Real.pi * (gL q c |t| * Real.cosh (ϑ * t)) := by
  have hsp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hc : 0 < √(Real.cosh (Real.pi * t)) := Real.sqrt_pos.2 (Real.cosh_pos _)
  have h4 : 0 < √(1 / 4 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [JcalInt, gL, abs_of_pos ht]
  field_simp

/-- **Lemma 5.8(3), finiteness of `𝒥_q(ϑ)`** (critic M3, T2): for every real `c` and `|ϑ| < π/2`,
the integrand of `𝒥_q(ϑ)` is integrable on `(0, ∞)`. -/
theorem integrableOn_Jcal_integrand (c : ℝ) {ϑ : ℝ} (hϑ : |ϑ| < Real.pi / 2) :
    IntegrableOn (fun t : ℝ => JcalInt q c ϑ t) (Ioi 0) := by
  refine IntegrableOn.congr_fun
    (((integrable_gL_cosh (q := q) c hϑ).const_mul (1 / √Real.pi)).integrableOn) ?_
    measurableSet_Ioi
  intro t ht
  exact (JcalInt_eq_gL (q := q) ht).symm

/-- The same statement in the literal form of the integrand in `Jcal`'s definition. -/
theorem integrableOn_Jcal_integrand' (c : ℝ) {ϑ : ℝ} (hϑ : |ϑ| < Real.pi / 2) :
    IntegrableOn (fun t : ℝ => (Real.log (q * (t + 2)) + c) * Real.cosh (ϑ * t) /
      (√(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2))) (Ioi 0) :=
  integrableOn_Jcal_integrand c hϑ

/-- `log(q(t+2)) > 0` for `q ≥ 1`, `t > 0`. -/
lemma log_q_pos {q' : ℝ} (hq : 1 ≤ q') {t : ℝ} (ht : 0 < t) : 0 < Real.log (q' * (t + 2)) :=
  Real.log_pos (by nlinarith)

/-- `𝒥_q(ϑ) ≥ 0` for `c ≥ 0`. -/
theorem Jcal_nonneg {c : ℝ} (hc : 0 ≤ c) (ϑ : ℝ) : 0 ≤ Jcal q c ϑ := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  rw [Jcal_eq_JcalInt]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  have := log_q_pos hq (show 0 < t from ht)
  have hcp : 0 < Real.cosh (ϑ * t) := Real.cosh_pos _
  unfold JcalInt
  positivity

/-- **`𝒥_q(ϑ)` is increasing in `q`** (Lemma 5.8(3)): `q₁ ≤ q₂` (both `≥ 1`) and `|ϑ| < π/2`
give `𝒥_{q₁}(ϑ) ≤ 𝒥_{q₂}(ϑ)`, for every real `c`. -/
theorem Jcal_mono_q {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (h12 : q₁ ≤ q₂) (c : ℝ) {ϑ : ℝ}
    (hϑ : |ϑ| < Real.pi / 2) : Jcal q₁ c ϑ ≤ Jcal q₂ c ϑ := by
  have hq1 : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
  have h12' : (q₁ : ℝ) ≤ q₂ := by exact_mod_cast h12
  rw [Jcal_eq_JcalInt, Jcal_eq_JcalInt]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_Jcal_integrand (q := q₁) c hϑ)
    (integrableOn_Jcal_integrand (q := q₂) c hϑ) measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have hD : 0 < √(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2) :=
    mul_pos (Real.sqrt_pos.2 (Real.cosh_pos _)) (Real.sqrt_pos.2 (by positivity))
  have hlog : Real.log (q₁ * (t + 2)) ≤ Real.log (q₂ * (t + 2)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  unfold JcalInt
  apply div_le_div_of_nonneg_right _ hD.le
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.cosh_pos _).le

/-- **`𝒥_q(ϑ)` is increasing in `ϑ ∈ [0, π/2)`** (Lemma 5.8(3)), for `c ≥ 0`. -/
theorem Jcal_mono_theta {c : ℝ} (hc : 0 ≤ c) {ϑ₁ ϑ₂ : ℝ} (h0 : 0 ≤ ϑ₁) (h12 : ϑ₁ ≤ ϑ₂)
    (h2 : ϑ₂ < Real.pi / 2) : Jcal q c ϑ₁ ≤ Jcal q c ϑ₂ := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have ha1 : |ϑ₁| < Real.pi / 2 := by rw [abs_of_nonneg h0]; linarith
  have ha2 : |ϑ₂| < Real.pi / 2 := by rw [abs_of_nonneg (h0.trans h12)]; exact h2
  rw [Jcal_eq_JcalInt, Jcal_eq_JcalInt]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_Jcal_integrand (q := q) c ha1)
    (integrableOn_Jcal_integrand (q := q) c ha2) measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have hD : 0 < √(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2) :=
    mul_pos (Real.sqrt_pos.2 (Real.cosh_pos _)) (Real.sqrt_pos.2 (by positivity))
  have hL : 0 ≤ Real.log (q * (t + 2)) + c := by
    have := log_q_pos hq ht'; linarith
  have hcosh : Real.cosh (ϑ₁ * t) ≤ Real.cosh (ϑ₂ * t) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by nlinarith)]
    nlinarith
  unfold JcalInt
  apply div_le_div_of_nonneg_right _ hD.le
  exact mul_le_mul_of_nonneg_left hcosh hL

end

end Goldbach.Analytic
