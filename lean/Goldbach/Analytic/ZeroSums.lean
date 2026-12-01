/-
Faz 5 M4 (part 2). Paper §6 (`sec:zeros`): the weights `w_θ`, `W_ϑ`, the majorants `Z⁺_q`, `Z⁺_ζ`, `Ẑ_q`, Lemma 6.1
(`lem:S`, Stieltjes) in the inequality direction, Lemma 6.2 (`lem:P3d`) (1), (3), (4), (5), and the step
`Z_χ(0) ≤ Ẑ_{q′}(0)` of Lemma 5.9(3) (`lem:P3cstar`); notes `lemmas_4c_part1.md` P3d.

Route (differs from the paper in one place). The paper proves the Stieltjes **identity**
`∑_ρ V(|γ|) = ∫₀^∞ (−V′) N(t,χ) dt` by Tonelli over the countable multiset of zeros. Lean proves only the
**inequality** that is used, `∑_ρ W_ϑ(|γ|) ≤ ∫₀^∞ (−W′_ϑ) N⁺(t) dt`, through finite partial sums: for a finite set `S`
of zeros, `W_ϑ(|γ|) = ∫_{|γ|}^∞ (−W′_ϑ)` (FTC on `(|γ|,∞)`), the finite sum is exchanged with the integral, and
`∑_{ρ∈S, |γ|<t} m_ρ ≤ N(t,χ) ≤ N⁺(t)` pointwise. The tsum over `ρ : ℂ` is then bounded by `Real.tsum_le_of_sum_le`
(nonnegative terms), which also gives its summability. No countability/Tonelli argument and no GRH are needed for (4).

The majorants are the certificate's `Cert.Box.NplusD1`, `Cert.Box.NplusZeta`; `Z⁺_ζ(0)` is `Cert.Box.z0`
(`ZplusZeta_zero_eq_z0`), and for `q = 1` the bound of Lemma 5.9(3) is exactly the certificate's
`ℛ₁ = Cert.Sharp.R1 Cert.Estar.Ifin` (`norm_R0_one_le_R1`), conditional on `L11_statement` (M3b).
-/
import Goldbach.Analytic.ZeroMajorants
import Goldbach.Analytic.CertBridges

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-! ## The weights `w_θ`, `W_θ` -/

/-- `w_θ(t) = √π (cosh πt)^{−1/2} e^{θt}` (paper §6). -/
def wTh (θ t : ℝ) : ℝ := √Real.pi * Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.exp (θ * t)

/-- `W_θ(t) = √π (cosh πt)^{−1/2} cosh(θt)` (paper §6). -/
def WTh (θ t : ℝ) : ℝ := √Real.pi * Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) * Real.cosh (θ * t)

lemma cosh_pi_neg (t : ℝ) : Real.cosh (Real.pi * -t) = Real.cosh (Real.pi * t) := by
  rw [mul_neg, Real.cosh_neg]

/-- `W_θ(t) = ½(w_θ(t) + w_θ(−t))` (paper §6). -/
theorem WTh_eq_avg (θ t : ℝ) : WTh θ t = (wTh θ t + wTh θ (-t)) / 2 := by
  unfold WTh wTh
  rw [cosh_pi_neg, Real.cosh_eq (θ * t), mul_neg]
  ring

/-- `w_θ(−t) = w_{−θ}(t)`. -/
theorem wTh_neg (θ t : ℝ) : wTh θ (-t) = wTh (-θ) t := by
  unfold wTh; rw [cosh_pi_neg, mul_neg, neg_mul]

theorem WTh_neg_theta (θ t : ℝ) : WTh (-θ) t = WTh θ t := by
  unfold WTh; rw [neg_mul, Real.cosh_neg]

theorem WTh_neg_t (θ t : ℝ) : WTh θ (-t) = WTh θ t := by
  unfold WTh; rw [cosh_pi_neg, mul_neg, Real.cosh_neg]

/-- `W_θ(t) = W_{|θ|}(|t|)`. -/
theorem WTh_abs (θ t : ℝ) : WTh θ t = WTh |θ| |t| := by
  rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩ <;> rcases abs_cases t with ⟨h', -⟩ | ⟨h', -⟩ <;>
    rw [h, h'] <;> simp only [WTh_neg_theta, WTh_neg_t]

theorem wTh_nonneg (θ t : ℝ) : 0 ≤ wTh θ t := by
  unfold wTh
  have := Real.rpow_nonneg (Real.cosh_pos (Real.pi * t)).le (-(1 / 2 : ℝ))
  positivity

theorem WTh_nonneg (θ t : ℝ) : 0 ≤ WTh θ t := by
  unfold WTh
  have := Real.rpow_nonneg (Real.cosh_pos (Real.pi * t)).le (-(1 / 2 : ℝ))
  have := Real.cosh_pos (θ * t)
  positivity

/-- `W₀ = w₀ = Cert.Box.W0` (the `W₀` of the certificate's `𝗓₀`). -/
theorem WTh_zero : WTh 0 = Cert.Box.W0 := by
  funext t; unfold WTh Cert.Box.W0; rw [zero_mul, Real.cosh_zero, mul_one]

theorem wTh_zero_eq_WTh_zero (t : ℝ) : wTh 0 t = WTh 0 t := by
  unfold wTh WTh; rw [zero_mul, Real.exp_zero, Real.cosh_zero]

/-! ## The derivative of `W_θ` -/

/-- `W′_θ(t)`, in the raw form produced by the product and chain rules. -/
def dWTh (θ t : ℝ) : ℝ :=
  √Real.pi * (Real.sinh (Real.pi * t) * (Real.pi * 1) * (-(1 / 2 : ℝ)) *
      Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ) - 1) * Real.cosh (θ * t) +
    Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) * (Real.sinh (θ * t) * (θ * 1)))

/-- `−W′_θ(t)`. -/
def mWp (θ t : ℝ) : ℝ := -dWTh θ t

theorem hasDerivAt_WTh (θ t : ℝ) : HasDerivAt (WTh θ) (dWTh θ t) t := by
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have h1 : HasDerivAt (fun x => Real.cosh (Real.pi * x)) (Real.sinh (Real.pi * t) * (Real.pi * 1)) t :=
    ((hasDerivAt_id' t).const_mul Real.pi).cosh
  have hf := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hc.ne')
  have hg : HasDerivAt (fun x => Real.cosh (θ * x)) (Real.sinh (θ * t) * (θ * 1)) t :=
    ((hasDerivAt_id' t).const_mul θ).cosh
  have h := (hf.mul hg).const_mul √Real.pi
  convert h using 1
  · funext x; simp only [WTh, Pi.mul_apply]; ring
  · unfold dWTh; ring

/-- The bracket of `W′_θ`: for `t ≥ 0`, `|θ| ≤ π/2`,
`θ sinh(θt) cosh(πt) − (π/2) sinh(πt) cosh(θt) ≤ −(π/2) sinh((π−|θ|)t)`. -/
lemma bracket_le {θ t : ℝ} (ht : 0 ≤ t) (hθ : |θ| ≤ Real.pi / 2) :
    θ * Real.sinh (θ * t) * Real.cosh (Real.pi * t) -
        Real.pi / 2 * Real.sinh (Real.pi * t) * Real.cosh (θ * t) ≤
      -(Real.pi / 2 * Real.sinh ((Real.pi - |θ|) * t)) := by
  have hpi := Real.pi_pos
  set a := |θ| with ha
  have ha0 : 0 ≤ a := abs_nonneg θ
  have e1 : θ * Real.sinh (θ * t) = a * Real.sinh (a * t) := by
    rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [ha, h]
    · rw [ha, h, show -θ * t = -(θ * t) by ring, Real.sinh_neg]; ring
  have e2 : Real.cosh (θ * t) = Real.cosh (a * t) := by
    rcases abs_cases θ with ⟨h, -⟩ | ⟨h, -⟩
    · rw [ha, h]
    · rw [ha, h, show -θ * t = -(θ * t) by ring, Real.cosh_neg]
  have e3 : Real.sinh ((Real.pi - a) * t) =
      Real.sinh (Real.pi * t) * Real.cosh (a * t) - Real.cosh (Real.pi * t) * Real.sinh (a * t) := by
    rw [sub_mul, Real.sinh_sub]
  have hs : 0 ≤ Real.sinh (a * t) := Real.sinh_nonneg_iff.2 (mul_nonneg ha0 ht)
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hp : 0 ≤ (Real.pi / 2 - a) * Real.cosh (Real.pi * t) * Real.sinh (a * t) :=
    mul_nonneg (mul_nonneg (by linarith) hc.le) hs
  rw [e1, e2]
  nlinarith [e3]

/-- `W′_θ(t) = √π (cosh πt)^{−1/2} / cosh(πt) · [θ sinh(θt) cosh(πt) − (π/2) sinh(πt) cosh(θt)]`. -/
lemma dWTh_eq (θ t : ℝ) :
    dWTh θ t = √Real.pi * Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) / Real.cosh (Real.pi * t) *
      (θ * Real.sinh (θ * t) * Real.cosh (Real.pi * t) -
        Real.pi / 2 * Real.sinh (Real.pi * t) * Real.cosh (θ * t)) := by
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  unfold dWTh
  rw [Real.rpow_sub_one hc.ne']
  field_simp
  ring

/-- **Lemma 6.2(3), sign of `W′`**: for `t > 0` and `|θ| ≤ π/2`, `W′_θ(t) < 0`. -/
theorem dWTh_neg {θ t : ℝ} (ht : 0 < t) (hθ : |θ| ≤ Real.pi / 2) : dWTh θ t < 0 := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hP : 0 < Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc _
  have hK : 0 < √Real.pi * Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) / Real.cosh (Real.pi * t) := by
    have := Real.sqrt_pos.2 hpi; positivity
  have hB := bracket_le ht.le hθ
  have hs : 0 < Real.sinh ((Real.pi - |θ|) * t) :=
    Real.sinh_pos_iff.2 (mul_pos (by linarith) ht)
  rw [dWTh_eq]
  exact mul_neg_of_pos_of_neg hK (by nlinarith)

theorem mWp_nonneg {θ t : ℝ} (ht : 0 ≤ t) (hθ : |θ| ≤ Real.pi / 2) : 0 ≤ mWp θ t := by
  unfold mWp
  rcases ht.eq_or_lt with h | h
  · subst h; simp [dWTh]
  · linarith [dWTh_neg h hθ]

/-- **Lemma 6.2(3)**: `W_θ` is strictly decreasing on `[0, ∞)` for `|θ| < π/2` (indeed `|θ| ≤ π/2`). -/
theorem WTh_strictAntiOn {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) : StrictAntiOn (WTh θ) (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · exact fun x _ => (hasDerivAt_WTh θ x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_WTh θ x).deriv]
    exact dWTh_neg hx hθ

/-- `cosh x ≤ e^{|x|}`. -/
lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.2 (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.2 (neg_le_abs x)
  linarith

/-- `W_θ(t) ≤ √π √2 e^{−(π/2−|θ|)t}` for `t ≥ 0`. -/
theorem WTh_le_exp {θ t : ℝ} (ht : 0 ≤ t) :
    WTh θ t ≤ √Real.pi * √2 * Real.exp (-((Real.pi / 2 - |θ|) * t)) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hr : Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) = 1 / √(Real.cosh (Real.pi * t)) := by
    rw [Real.rpow_neg hc.le, Real.sqrt_eq_rpow, inv_eq_one_div]
  have h1 := Cert.Box.inv_sqrt_cosh_le (Real.pi * t)
  have h2 : Real.cosh (θ * t) ≤ Real.exp (|θ| * t) := by
    have := cosh_le_exp_abs (θ * t); rwa [abs_mul, abs_of_nonneg ht] at this
  have hP : 0 ≤ 1 / √(Real.cosh (Real.pi * t)) := by positivity
  unfold WTh
  rw [hr]
  calc √Real.pi * (1 / √(Real.cosh (Real.pi * t))) * Real.cosh (θ * t)
      ≤ √Real.pi * (√2 * Real.exp (-(Real.pi * t / 2))) * Real.exp (|θ| * t) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) h2
          (Real.cosh_pos _).le (by positivity)
    _ = √Real.pi * √2 * Real.exp (-((Real.pi / 2 - |θ|) * t)) := by
        rw [mul_assoc (√Real.pi) (√2), mul_assoc, mul_assoc, ← Real.exp_add]
        ring_nf

/-- **Lemma 6.2(3)**: `W_θ(t) → 0` as `t → ∞`, `|θ| < π/2`. -/
theorem tendsto_WTh {θ : ℝ} (hθ : |θ| < Real.pi / 2) : Tendsto (WTh θ) atTop (𝓝 0) := by
  have hε : 0 < Real.pi / 2 - |θ| := by linarith
  have hlim : Tendsto (fun t => √Real.pi * √2 * Real.exp (-((Real.pi / 2 - |θ|) * t))) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hε)
    simpa using this.const_mul (√Real.pi * √2)
  refine squeeze_zero' (Eventually.of_forall fun t => WTh_nonneg θ t) ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact WTh_le_exp ht

/-- `−W′_θ(t) ≤ (π/2) W_θ(t)` for `t ≥ 0` (every real `θ`). -/
theorem mWp_le {θ t : ℝ} (ht : 0 ≤ t) :
    mWp θ t ≤ Real.pi / 2 * WTh θ t := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hP : 0 < Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hc _
  have hK : 0 < √Real.pi * Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) / Real.cosh (Real.pi * t) := by
    have := Real.sqrt_pos.2 hpi; positivity
  -- `θ sinh(θt) ≥ 0` and `sinh(πt) ≤ cosh(πt)`
  have hts : 0 ≤ θ * Real.sinh (θ * t) := by
    rcases le_total 0 θ with h | h
    · exact mul_nonneg h (Real.sinh_nonneg_iff.2 (mul_nonneg h ht))
    · exact mul_nonneg_of_nonpos_of_nonpos h
        (by have := Real.sinh_nonneg_iff.2 (mul_nonneg (neg_nonneg.2 h) ht)
            rw [neg_mul, Real.sinh_neg] at this; linarith)
  have hsc : Real.sinh (Real.pi * t) ≤ Real.cosh (Real.pi * t) := (Real.sinh_lt_cosh _).le
  have hcθ : 0 < Real.cosh (θ * t) := Real.cosh_pos _
  have hB : -(θ * Real.sinh (θ * t) * Real.cosh (Real.pi * t) -
      Real.pi / 2 * Real.sinh (Real.pi * t) * Real.cosh (θ * t)) ≤
      Real.pi / 2 * Real.cosh (Real.pi * t) * Real.cosh (θ * t) := by
    have := mul_nonneg hts hc.le
    have := mul_le_mul_of_nonneg_right hsc hcθ.le
    nlinarith
  unfold mWp
  rw [dWTh_eq, ← mul_neg]
  calc √Real.pi * Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) / Real.cosh (Real.pi * t) *
        -(θ * Real.sinh (θ * t) * Real.cosh (Real.pi * t) -
          Real.pi / 2 * Real.sinh (Real.pi * t) * Real.cosh (θ * t))
      ≤ √Real.pi * Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) / Real.cosh (Real.pi * t) *
          (Real.pi / 2 * Real.cosh (Real.pi * t) * Real.cosh (θ * t)) :=
        mul_le_mul_of_nonneg_left hB hK.le
    _ = Real.pi / 2 * WTh θ t := by unfold WTh; field_simp

/-- **FTC on `(s,∞)`**: `∫_s^∞ (−W′_θ) = W_θ(s)` for `s ≥ 0`, `|θ| < π/2`, with integrability. -/
theorem integral_mWp {θ s : ℝ} (hs : 0 ≤ s) (hθ : |θ| < Real.pi / 2) :
    IntegrableOn (mWp θ) (Ioi s) ∧ ∫ t in Ioi s, mWp θ t = WTh θ s := by
  have hd : ∀ x ∈ Ici s, HasDerivAt (fun t => -WTh θ t) (mWp θ x) x :=
    fun x _ => (hasDerivAt_WTh θ x).neg
  have hpos : ∀ x ∈ Ioi s, 0 ≤ mWp θ x := fun x hx =>
    mWp_nonneg (hs.trans (le_of_lt hx)) hθ.le
  have hlim : Tendsto (fun t => -WTh θ t) atTop (𝓝 (-0)) := (tendsto_WTh hθ).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hpos hlim]
  ring

theorem measurable_mWp (θ : ℝ) : Measurable (mWp θ) := by
  unfold mWp dWTh
  fun_prop

/-- `−W′_θ(t) ≤ (π/2)√π√2 e^{−(π/2−|θ|)t}` for `t ≥ 0`. -/
theorem mWp_le_exp {θ t : ℝ} (ht : 0 ≤ t) :
    mWp θ t ≤ Real.pi / 2 * (√Real.pi * √2) * Real.exp (-((Real.pi / 2 - |θ|) * t)) := by
  have h0 : (0 : ℝ) ≤ Real.pi / 2 := by have := Real.pi_pos; positivity
  have := mul_le_mul_of_nonneg_left (WTh_le_exp (θ := θ) ht) h0
  rw [← mul_assoc] at this
  exact (mWp_le ht).trans this

/-! ## Multiplicities and the zero sums `a_χ`, `Z_χ` -/

variable {q : ℕ} [NeZero q]

/-- `m_ρ` as a real function on `ℂ`: the multiplicity of `ρ` as a zero of `L(s,χ)` if `0 < Re ρ < 1`, else `0`
(the summand of `sum_mult_le_windowCount`). -/
def zeroMult (χ : DirichletCharacter ℂ q) (ρ : ℂ) : ℝ :=
  if 0 < ρ.re ∧ ρ.re < 1 ∧ LFunction χ ρ = 0 then (analyticOrderNatAt (LFunction χ) ρ : ℝ) else 0

theorem zeroMult_nonneg (χ : DirichletCharacter ℂ q) (ρ : ℂ) : 0 ≤ zeroMult χ ρ := by
  unfold zeroMult; split_ifs <;> positivity

/-- `a_χ(θ) = ∑_{ρ∈𝒵(χ)} w_θ(γ)` (paper Lemma 6.2; with multiplicity). -/
def achi (χ : DirichletCharacter ℂ q) (θ : ℝ) : ℝ := ∑' ρ, zeroMult χ ρ * wTh θ ρ.im

/-- `Z_χ(θ) = ∑_{ρ∈𝒵(χ)} W_θ(γ)` (paper Lemma 6.2; with multiplicity). -/
def Zchi (χ : DirichletCharacter ℂ q) (θ : ℝ) : ℝ := ∑' ρ, zeroMult χ ρ * WTh θ ρ.im

/-- `Z_χ(−θ) = Z_χ(θ)` (Lemma 6.2(2), last identity). -/
theorem Zchi_neg (χ : DirichletCharacter ℂ q) (θ : ℝ) : Zchi χ (-θ) = Zchi χ θ := by
  unfold Zchi; simp only [WTh_neg_theta]

/-- Under GRH, `|m_ρ Γ(ρ) Y^{−ρ}| = |Y|^{−1/2} m_ρ w_θ(γ)`, `θ = arg Y` (P3c(1) with multiplicity). -/
theorem norm_zeroTerm_eq_mult (hGRH : Goldbach.GRHHyp) {χ : DirichletCharacter ℂ q} {Y : ℂ}
    (hY : Y ≠ 0) (ρ : ℂ) :
    ‖zeroTerm χ Y ρ‖ = ‖Y‖ ^ (-(1 / 2 : ℝ)) * (zeroMult χ ρ * wTh (arg Y) ρ.im) := by
  by_cases hs : 0 < ρ.re ∧ ρ.re < 1
  · by_cases hz : LFunction χ ρ = 0
    · have hhalf := re_eq_half_of_GRH hGRH hs.1 hs.2 hz
      have hρ' : (1 / 2 : ℂ) + (ρ.im : ℂ) * I = ρ := by
        apply Complex.ext <;> simp [hhalf]
      have hn := norm_zeroTerm_eq hY ρ.im
      rw [hρ'] at hn
      simp only [zeroTerm, zeroMult, hs, hz, and_self, ↓reduceIte]
      rw [mul_assoc, norm_mul, norm_natCast, hn, wTh, mul_comm (arg Y) ρ.im]
      ring
    · rw [zeroTerm_eq_zero_of_ne hz, norm_zero]
      simp [zeroMult, hz]
  · have hs' : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ LFunction χ ρ = 0) := fun h => hs ⟨h.1, h.2.1⟩
    simp only [zeroTerm, zeroMult, hs, hs', ↓reduceIte, norm_zero]
    ring

/-- **Lemma 6.2(1)**: under GRH, (D1), (D2), for χ primitive and `Re Y > 0`,
`|∑_ρ Γ(ρ) Y^{−ρ}| ≤ |Y|^{−1/2} a_χ(arg Y)` (the zero series of Lemma 5.8, with multiplicity). -/
theorem norm_zeroSum_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {Y : ℂ} (hYre : 0 < Y.re) :
    ‖∑' ρ, zeroTerm χ Y ρ‖ ≤ ‖Y‖ ^ (-(1 / 2 : ℝ)) * achi χ (arg Y) := by
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  refine (norm_tsum_le_tsum_norm (summable_zeroTerm hGRH hD1 hD2 hχ hYre)).trans (le_of_eq ?_)
  simp only [norm_zeroTerm_eq_mult hGRH hY]
  rw [tsum_mul_left]
  rfl

/-- At `Y = 1`, under GRH: `Z_χ(0)` of Lemma 5.9 (`Zchi0 = ∑_ρ m_ρ|Γ(ρ)|`, M3) is `Z_χ(0)` of Lemma 6.2. -/
theorem Zchi0_eq_Zchi (hGRH : Goldbach.GRHHyp) (χ : DirichletCharacter ℂ q) : Zchi0 χ = Zchi χ 0 := by
  unfold Zchi0 Zchi
  congr 1; funext ρ
  rw [norm_zeroTerm_eq_mult hGRH one_ne_zero, norm_one, Real.one_rpow, one_mul, arg_one,
    wTh_zero_eq_WTh_zero]

/-! ## Counting zeros in a finite set -/

/-- For a finite set `S` and real `t`: `∑_{ρ∈S, |γ|<t} m_ρ ≤ N(t,χ)`. -/
theorem sum_mult_lt_le_zeroCountL {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (S : Finset ℂ)
    (t : ℝ) :
    ∑ ρ ∈ S, zeroMult χ ρ * (if |ρ.im| < t then 1 else 0) ≤ (Goldbach.zeroCountL χ t : ℝ) := by
  classical
  have e : ∑ ρ ∈ S, zeroMult χ ρ * (if |ρ.im| < t then 1 else 0) =
      ∑ ρ ∈ S.filter (fun ρ => |ρ.im| < t), zeroMult χ ρ := by
    rw [Finset.sum_filter]; congr 1; funext ρ; split_ifs <;> simp
  rw [e]
  refine (sum_mult_le_windowCount hχ (a := -t) (b := t) _ fun ρ hρ => ?_).trans ?_
  · have := (Finset.mem_filter.1 hρ).2
    exact ⟨by linarith [neg_abs_le ρ.im], by linarith [le_abs_self ρ.im]⟩
  · exact_mod_cast windowCount_le_zeroCountL hχ fun s h1 h2 => abs_le.2 ⟨h1, h2⟩

/-! ## The Stieltjes inequality (Lemma 6.1, direction used) -/

/-- **Stieltjes inequality** (finite form). Let `|θ| < π/2`, `S` finite, `m ≥ 0`, and `Nb` a function with
`∑_{ρ∈S, |γ|<t} m_ρ ≤ Nb(t)` for `t > 0` and `(−W′_θ)·Nb` integrable on `(0,∞)`. Then
`∑_{ρ∈S} m_ρ W_θ(|γ|) ≤ ∫₀^∞ (−W′_θ(t)) Nb(t) dt`. -/
theorem stieltjes_finset_le {θ : ℝ} (hθ : |θ| < Real.pi / 2) (S : Finset ℂ) (m : ℂ → ℝ)
    (Nb : ℝ → ℝ)
    (hN : ∀ t, 0 < t → ∑ ρ ∈ S, m ρ * (if |ρ.im| < t then 1 else 0) ≤ Nb t)
    (hint : IntegrableOn (fun t => mWp θ t * Nb t) (Ioi 0)) :
    ∑ ρ ∈ S, m ρ * WTh θ |ρ.im| ≤ ∫ t in Ioi 0, mWp θ t * Nb t := by
  obtain ⟨hI0, -⟩ := integral_mWp (θ := θ) le_rfl hθ
  have hterm : ∀ ρ ∈ S, m ρ * WTh θ |ρ.im| =
      ∫ t in Ioi 0, m ρ * (Ioi |ρ.im|).indicator (mWp θ) t := by
    intro ρ _
    rw [integral_const_mul, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right (abs_nonneg _), (integral_mWp (abs_nonneg ρ.im) hθ).2]
  have hintT : ∀ ρ ∈ S, Integrable (fun t => m ρ * (Ioi |ρ.im|).indicator (mWp θ) t)
      (volume.restrict (Ioi 0)) := fun ρ _ =>
    (hI0.indicator measurableSet_Ioi).const_mul (m ρ)
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum S hintT]
  refine setIntegral_mono_on (integrable_finsetSum S hintT) hint measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) < t := ht
  have e : ∑ ρ ∈ S, m ρ * (Ioi |ρ.im|).indicator (mWp θ) t =
      mWp θ t * ∑ ρ ∈ S, m ρ * (if |ρ.im| < t then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Set.indicator_apply, Set.mem_Ioi]
    split_ifs <;> ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (hN t ht0) (mWp_nonneg ht0.le hθ.le)

/-- Partial sums of the zero sum `Z_χ(θ)` are bounded by `∫₀^∞ (−W′_{|θ|}) Nb` when `N(t,χ) ≤ Nb(t)`. -/
theorem sum_Zchi_le_of_count {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {θ : ℝ}
    (hθ : |θ| < Real.pi / 2) (Nb : ℝ → ℝ) (hN : ∀ t, 0 < t → (Goldbach.zeroCountL χ t : ℝ) ≤ Nb t)
    (hint : IntegrableOn (fun t => mWp |θ| t * Nb t) (Ioi 0)) (S : Finset ℂ) :
    ∑ ρ ∈ S, zeroMult χ ρ * WTh θ ρ.im ≤ ∫ t in Ioi 0, mWp |θ| t * Nb t := by
  have hθ' : |(|θ|)| < Real.pi / 2 := by rwa [abs_abs]
  have h := stieltjes_finset_le hθ' S (zeroMult χ) Nb
    (fun t ht => (sum_mult_lt_le_zeroCountL hχ S t).trans (hN t ht)) hint
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ρ _ => ?_)) h
  rw [WTh_abs θ ρ.im]

/-- **Lemma 6.1 (direction used) + summability**: if `N(t,χ) ≤ Nb(t)` for `t > 0` and `(−W′_{|θ|})·Nb` is
integrable, then `Z_χ(θ)` is a convergent sum and `Z_χ(θ) ≤ ∫₀^∞ (−W′_{|θ|}) Nb`. -/
theorem Zchi_le_of_count {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {θ : ℝ}
    (hθ : |θ| < Real.pi / 2) (Nb : ℝ → ℝ) (hN : ∀ t, 0 < t → (Goldbach.zeroCountL χ t : ℝ) ≤ Nb t)
    (hint : IntegrableOn (fun t => mWp |θ| t * Nb t) (Ioi 0)) :
    (Summable fun ρ => zeroMult χ ρ * WTh θ ρ.im) ∧ Zchi χ θ ≤ ∫ t in Ioi 0, mWp |θ| t * Nb t := by
  have h0 : 0 ≤ fun ρ => zeroMult χ ρ * WTh θ ρ.im := fun ρ =>
    mul_nonneg (zeroMult_nonneg χ ρ) (WTh_nonneg _ _)
  exact ⟨summable_of_sum_le h0 (sum_Zchi_le_of_count hχ hθ Nb hN hint),
    Real.tsum_le_of_sum_le h0 (sum_Zchi_le_of_count hχ hθ Nb hN hint)⟩

/-! ## Integrability of `(−W′_ϑ) N⁺` -/

theorem measurable_NplusD1 (q' : ℝ) : Measurable (Cert.Box.NplusD1 q') := by
  unfold Cert.Box.NplusD1 Cert.Box.PD1 Cert.Box.MD1 Cert.Box.ED1
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  unfold Cert.Box.ellD1; fun_prop

/-- `N⁺_q(t) ≤ 3q + 4q t + q t²` for `q ≥ 3`, `t ≥ 0` (crude, from (G_{D1})). -/
theorem NplusD1_le_quad {q' t : ℝ} (hq : 3 ≤ q') (ht : 0 ≤ t) :
    Cert.Box.NplusD1 q' t ≤ 3 * q' + 4 * q' * t + q' * t ^ 2 := by
  have hpi := Real.pi_gt_three
  have he := Cert.Box.e_lt_28
  have he0 := Real.exp_pos 1
  have hG := Cert.Box.G_D1 hq ht
  have hlog : Real.log (q' * (t + Real.exp 1)) ≤ q' * t + 3 * q' := by
    have := Real.log_le_sub_one_of_pos (show 0 < q' * (t + Real.exp 1) by positivity)
    nlinarith
  have he27 := Cert.Box.e_gt_27
  have hlog0 : 0 ≤ Real.log (q' * (t + Real.exp 1)) := Real.log_nonneg (by nlinarith)
  have h1 : t / Real.pi + Cert.Box.n0D1 ≤ t + 1 := by
    have : t / Real.pi ≤ t := div_le_self ht (by linarith)
    unfold Cert.Box.n0D1; linarith
  calc Cert.Box.NplusD1 q' t ≤ (t / Real.pi + Cert.Box.n0D1) * Real.log (q' * (t + Real.exp 1)) := hG
    _ ≤ (t + 1) * (q' * t + 3 * q') := mul_le_mul h1 hlog hlog0 (by linarith)
    _ = 3 * q' + 4 * q' * t + q' * t ^ 2 := by ring

/-- Generic integrability: `(−W′_ϑ)·f` is integrable on `(0,∞)` if `f` is measurable and
`0 ≤ f(t) ≤ A + Bt + Ct²` there, `|ϑ| < π/2`. -/
theorem integrableOn_mWp_mul {ϑ : ℝ} (hϑ : |ϑ| < Real.pi / 2) {f : ℝ → ℝ} (hf : Measurable f)
    {A B C : ℝ} (hb : ∀ t, 0 ≤ t → 0 ≤ f t ∧ f t ≤ A + B * t + C * t ^ 2) :
    IntegrableOn (fun t => mWp ϑ t * f t) (Ioi 0) := by
  have hε : 0 < Real.pi / 2 - |ϑ| := by linarith
  set K := Real.pi / 2 * (√Real.pi * √2) with hK
  have hK0 : 0 ≤ K := by have := Real.pi_pos; positivity
  obtain ⟨hg, -⟩ := Cert.Box.quadExp (A := A) (B := B) (C := C) hε
  refine Integrable.mono' (hg.const_mul K) ((measurable_mWp ϑ).mul hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  have hm0 := mWp_nonneg ht0 hϑ.le
  have hm1 := mWp_le_exp (θ := ϑ) ht0
  obtain ⟨hf0, hf1⟩ := hb t ht0
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm0 hf0)]
  have hE := Real.exp_pos (-((Real.pi / 2 - |ϑ|) * t))
  calc mWp ϑ t * f t ≤ (K * Real.exp (-((Real.pi / 2 - |ϑ|) * t))) * (A + B * t + C * t ^ 2) :=
        mul_le_mul hm1 hf1 hf0 (by positivity)
    _ = K * (A * (t ^ 0 * Real.exp (-((Real.pi / 2 - |ϑ|) * t))) +
          B * (t ^ 1 * Real.exp (-((Real.pi / 2 - |ϑ|) * t))) +
          C * (t ^ 2 * Real.exp (-((Real.pi / 2 - |ϑ|) * t)))) := by ring

theorem integrableOn_mWp_NplusD1 {q' ϑ : ℝ} (hq : 3 ≤ q') (hϑ : |ϑ| < Real.pi / 2) :
    IntegrableOn (fun t => mWp ϑ t * Cert.Box.NplusD1 q' t) (Ioi 0) :=
  integrableOn_mWp_mul hϑ (measurable_NplusD1 q') fun t ht =>
    ⟨NplusD1_nonneg q' t, NplusD1_le_quad hq ht⟩

theorem integrableOn_mWp_NplusZeta {ϑ : ℝ} (hϑ : |ϑ| < Real.pi / 2) :
    IntegrableOn (fun t => mWp ϑ t * (2 * Cert.Box.NplusZeta t)) (Ioi 0) :=
  integrableOn_mWp_mul hϑ (measurable_const.mul Cert.Box.measurable_NplusZeta)
    (A := 2 * (377417 / 100000)) (B := 2 * (23767 / 270000)) (C := 2 * (1 / 97)) fun t ht =>
    ⟨by have := Cert.Box.NplusZeta_nonneg t; positivity,
     by have := Cert.Box.NplusZeta_le ht; linarith⟩

/-! ## The majorants `Z⁺_q`, `Z⁺_ζ`, `Ẑ_q` (paper §6) -/

/-- `∫₀^∞ (−W′_ϑ(t)) N⁺_q(t) dt` (the integral of `Z⁺_q(ϑ)`, `q ≥ 3`). -/
def ZplusD1 (q' ϑ : ℝ) : ℝ := ∫ t in Ioi 0, mWp ϑ t * Cert.Box.NplusD1 q' t

/-- `Z⁺_q(ϑ)`: the integral for `q ≥ 3`, and `0` for `q < 3` (paper §6, `Z⁺_q := 0` for `1 ≤ q < 3`). -/
def Zplusq (q' ϑ : ℝ) : ℝ := if 3 ≤ q' then ZplusD1 q' ϑ else 0

/-- `Z⁺_ζ(ϑ) = ∫₀^∞ (−W′_ϑ(t)) 2N⁺_ζ(t) dt` (paper §6). -/
def ZplusZeta (ϑ : ℝ) : ℝ := ∫ t in Ioi 0, mWp ϑ t * (2 * Cert.Box.NplusZeta t)

/-- `Ẑ_q(ϑ) = max(Z⁺_ζ(ϑ), Z⁺_q(ϑ))` (paper §6). -/
def Zhat (q' ϑ : ℝ) : ℝ := max (ZplusZeta ϑ) (Zplusq q' ϑ)

theorem ZplusD1_nonneg {q' ϑ : ℝ} (hϑ : |ϑ| ≤ Real.pi / 2) : 0 ≤ ZplusD1 q' ϑ :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (mWp_nonneg (le_of_lt ht) hϑ) (NplusD1_nonneg q' t)

theorem Zplusq_nonneg {q' ϑ : ℝ} (hϑ : |ϑ| ≤ Real.pi / 2) : 0 ≤ Zplusq q' ϑ := by
  unfold Zplusq; split_ifs
  · exact ZplusD1_nonneg hϑ
  · exact le_rfl

/-- `−W′₀ = Cert.Box.mW0p` (uniqueness of the derivative of `W₀ = Cert.Box.W0`). -/
theorem mWp_zero_eq (t : ℝ) : mWp 0 t = Cert.Box.mW0p t := by
  have h1 := hasDerivAt_WTh 0 t
  rw [WTh_zero] at h1
  have := h1.unique (Cert.Box.hasDerivAt_W0 t)
  unfold mWp; rw [this, neg_neg]

/-- **Bridge**: `Z⁺_ζ(0) = 𝗓₀ = Cert.Box.z0` (the certificate's quadrature object). -/
theorem ZplusZeta_zero_eq_z0 : ZplusZeta 0 = Cert.Box.z0 := by
  unfold ZplusZeta Cert.Box.z0
  congr 1; funext t; rw [mWp_zero_eq]

/-! ## Lemma 6.2 (4), (5) -/

/-- **Lemma 6.2(4), `q > 1`**: (D1) gives `Z_χ(θ) ≤ Z⁺_q(|θ|)` for χ primitive mod `q > 1`, `|θ| < π/2`
(no GRH needed). -/
theorem Zchi_le_Zplusq (hD1 : Goldbach.D1_used) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hq : 1 < q) {θ : ℝ} (hθ : |θ| < Real.pi / 2) : Zchi χ θ ≤ Zplusq q |θ| := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast three_le_of_isPrimitive hχ hq
  have hθ' : |(|θ|)| < Real.pi / 2 := by rwa [abs_abs]
  unfold Zplusq ZplusD1
  simp only [h3, ↓reduceIte]
  exact (Zchi_le_of_count hχ hθ _ (fun t _ => zeroCountL_le_NplusD1 hD1 hχ hq t)
    (integrableOn_mWp_NplusD1 h3 hθ')).2

/-- **Lemma 6.2(4), `q = 1`**: (D2) gives `Z_𝟏(θ) ≤ Z⁺_ζ(|θ|)`, `|θ| < π/2` (no GRH needed). -/
theorem Zchi_one_le_ZplusZeta (hD2 : Goldbach.D2_BW) (χ : DirichletCharacter ℂ 1) {θ : ℝ}
    (hθ : |θ| < Real.pi / 2) : Zchi χ θ ≤ ZplusZeta |θ| := by
  have hθ' : |(|θ|)| < Real.pi / 2 := by rwa [abs_abs]
  have hχ : χ.IsPrimitive := by
    rw [DirichletCharacter.level_one χ]; exact DirichletCharacter.isPrimitive_one_level_one
  exact (Zchi_le_of_count hχ hθ _ (fun t _ => zeroCountL_one_le hD2 χ t)
    (integrableOn_mWp_NplusZeta hθ')).2

/-- **Lemma 6.2(5)**: `q ↦ Z⁺_q(ϑ)` is nondecreasing (every real `q₁ ≤ q₂`), `|ϑ| < π/2`. -/
theorem Zplusq_mono {q₁ q₂ ϑ : ℝ} (h : q₁ ≤ q₂) (hϑ : |ϑ| < Real.pi / 2) :
    Zplusq q₁ ϑ ≤ Zplusq q₂ ϑ := by
  by_cases h1 : 3 ≤ q₁
  · have h2 : 3 ≤ q₂ := h1.trans h
    unfold Zplusq ZplusD1
    simp only [h1, h2, ↓reduceIte]
    refine setIntegral_mono_on (integrableOn_mWp_NplusD1 h1 hϑ) (integrableOn_mWp_NplusD1 h2 hϑ)
      measurableSet_Ioi fun t ht => ?_
    exact mul_le_mul_of_nonneg_left (NplusD1_mono_q h1 h t)
      (mWp_nonneg (le_of_lt ht) hϑ.le)
  · have e : Zplusq q₁ ϑ = 0 := by unfold Zplusq; simp only [h1, ↓reduceIte]
    rw [e]
    exact Zplusq_nonneg hϑ.le

/-- **Lemma 6.2(5)**: `q ↦ Ẑ_q(ϑ)` is nondecreasing. -/
theorem Zhat_mono {q₁ q₂ ϑ : ℝ} (h : q₁ ≤ q₂) (hϑ : |ϑ| < Real.pi / 2) :
    Zhat q₁ ϑ ≤ Zhat q₂ ϑ :=
  max_le_max le_rfl (Zplusq_mono h hϑ)

/-- **Lemma 6.2(5), last clause**: `Z_χ(θ) ≤ Ẑ_{q′}(|θ|)` for χ primitive mod `q` and every real `q′ ≥ q`,
`|θ| < π/2` ((D1), (D2); no GRH). -/
theorem Zchi_le_Zhat (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') {θ : ℝ}
    (hθ : |θ| < Real.pi / 2) : Zchi χ θ ≤ Zhat q' |θ| := by
  have hθ' : |(|θ|)| < Real.pi / 2 := by rwa [abs_abs]
  rcases Nat.lt_or_ge 1 q with hq | hq
  · exact (Zchi_le_Zplusq hD1 hχ hq hθ).trans ((Zplusq_mono hq' hθ').trans (le_max_right _ _))
  · have h1 : q = 1 := by have := NeZero.ne q; omega
    subst h1
    exact (Zchi_one_le_ZplusZeta hD2 χ hθ).trans (le_max_left _ _)

/-! ## Lemma 5.9(3), second inequality -/

/-- **Lemma 5.9(3)** (P3c*(3)), `|R₀(χ,1)| ≤ 𝖿₁ + Ẑ_{q′}(0) + 𝒥_q(0)` for every real `q′ ≥ q`, conditional on
`L11_statement` (M3b); with the certificate's `𝖿₁ = Sharp.f1` and `c_{L11} = Sharp.cL11`. -/
theorem norm_R0_one_le_Zhat (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') :
    ‖R0 χ 1‖ ≤ Cert.Sharp.f1 + Zhat q' 0 + Jcal q Cert.Sharp.cL11 0 := by
  have h := norm_R0_one_le_cert hL hGRH hD1 hD2 hχ
  have hZ : Zchi0 χ ≤ Zhat q' 0 := by
    rw [Zchi0_eq_Zchi hGRH]
    have := Zchi_le_Zhat hD1 hD2 hχ hq' (θ := 0) (by rw [abs_zero]; exact Real.pi_div_two_pos)
    rwa [abs_zero] at this
  linarith

/-! ### `𝒥_q(ϑ)` for real `q ≥ 1` (the paper's `𝒥_{q′}`, `q′` real) -/

/-- The integrand of `𝒥_{q′}(ϑ)` is integrable on `(0,∞)` for every real `q′ ≥ 1` (domination by the integrand
at the natural number `⌈q′⌉` with constant `|c|`, `integrableOn_Jcal_integrand`). -/
theorem integrableOn_Jcal_integrand_real {q' : ℝ} (hq : 1 ≤ q') (c : ℝ) {ϑ : ℝ}
    (hϑ : |ϑ| < Real.pi / 2) : IntegrableOn (fun t : ℝ => JcalInt q' c ϑ t) (Ioi 0) := by
  set N : ℕ := ⌈q'⌉₊ with hNdef
  have hN : q' ≤ (N : ℝ) := Nat.le_ceil q'
  have : NeZero N := ⟨by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this.ne'⟩
  refine Integrable.mono' (integrableOn_Jcal_integrand (q := N) |c| hϑ)
    ((by unfold JcalInt; fun_prop : Measurable fun t : ℝ => JcalInt q' c ϑ t).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have hD : 0 < √(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2) :=
    mul_pos (Real.sqrt_pos.2 (Real.cosh_pos _)) (Real.sqrt_pos.2 (by positivity))
  have hch := Real.cosh_pos (ϑ * t)
  have hL0 : 0 < Real.log (q' * (t + 2)) := Real.log_pos (by nlinarith)
  have hL1 : Real.log (q' * (t + 2)) ≤ Real.log (N * (t + 2)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have habs : |Real.log (q' * (t + 2)) + c| ≤ Real.log (N * (t + 2)) + |c| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hL0]; linarith
  unfold JcalInt
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hch, abs_of_pos hD]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right habs hch.le) hD.le

/-- **`𝒥_{q′}(ϑ)` is increasing in real `q′ ≥ 1`** (Lemma 5.8(3) / 5.9(4); `Jcal_mono_q` is the natural-number
case), every real `c`, `|ϑ| < π/2`. -/
theorem Jcal_mono_real {q₁ q₂ : ℝ} (h1 : 1 ≤ q₁) (h12 : q₁ ≤ q₂) (c : ℝ) {ϑ : ℝ}
    (hϑ : |ϑ| < Real.pi / 2) : Jcal q₁ c ϑ ≤ Jcal q₂ c ϑ := by
  rw [Jcal_eq_JcalInt, Jcal_eq_JcalInt]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_on (integrableOn_Jcal_integrand_real h1 c hϑ)
    (integrableOn_Jcal_integrand_real (h1.trans h12) c hϑ) measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := ht
  have hD : 0 < √(Real.cosh (Real.pi * t)) * √(1 / 4 + t ^ 2) :=
    mul_pos (Real.sqrt_pos.2 (Real.cosh_pos _)) (Real.sqrt_pos.2 (by positivity))
  have hlog : Real.log (q₁ * (t + 2)) ≤ Real.log (q₂ * (t + 2)) :=
    Real.log_le_log (by nlinarith) (by nlinarith)
  unfold JcalInt
  apply div_le_div_of_nonneg_right _ hD.le
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.cosh_pos _).le

/-- `ℛ_{q′} = 𝖿₁ + Ẑ_{q′}(0) + 𝒥_{q′}(0)` (paper Lemma 5.9), with the certificate's `𝖿₁` and `c_{L11}`. -/
def Rcal (q' : ℝ) : ℝ := Cert.Sharp.f1 + Zhat q' 0 + Jcal q' Cert.Sharp.cL11 0

/-- **Lemma 5.9(4), first clause**: `q′ ↦ ℛ_{q′}` is nondecreasing on `[1, ∞)`. -/
theorem Rcal_mono {q₁ q₂ : ℝ} (h1 : 1 ≤ q₁) (h12 : q₁ ≤ q₂) : Rcal q₁ ≤ Rcal q₂ := by
  have h0 : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; exact Real.pi_div_two_pos
  unfold Rcal
  have := Zhat_mono h12 h0
  have := Jcal_mono_real h1 h12 Cert.Sharp.cL11 h0
  linarith

/-- **Lemma 5.9(3)**, `|R₀(χ,1)| ≤ ℛ_{q′} = 𝖿₁ + Ẑ_{q′}(0) + 𝒥_{q′}(0)` for every real `q′ ≥ q` (as in the paper),
conditional on `L11_statement` (M3b). -/
theorem norm_R0_one_le_Rcal (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') : ‖R0 χ 1‖ ≤ Rcal q' := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h := norm_R0_one_le_Zhat hL hGRH hD1 hD2 hχ hq'
  have hJ := Jcal_mono_real hq1 hq' Cert.Sharp.cL11 (ϑ := 0)
    (by rw [abs_zero]; exact Real.pi_div_two_pos)
  unfold Rcal
  linarith

/-- **Lemma 5.9(3), second bound with `ℛ_{q′}`**: for `Re Y > 0`, real `q′ ≥ q`,
`|R₀(χ,Y)| ≤ ℛ_{q′} + 𝟙^{ev}(χ)(|log|Y|| + |θ|)`, conditional on `L11_statement`. -/
theorem norm_R0_le_Rcal (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') {Y : ℂ} (hYre : 0 < Y.re) :
    ‖R0 χ Y‖ ≤ Rcal q' + (ordZero χ : ℝ) * (|Real.log ‖Y‖| + |arg Y|) := by
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  rw [R0_eq_R0_one_add hχ hY]
  refine (norm_add_le _ _).trans (add_le_add (norm_R0_one_le_Rcal hL hGRH hD1 hD2 hχ hq') ?_)
  rw [norm_mul, norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_log_le Y) (Nat.cast_nonneg _)

/-- **Lemma 5.9(3) for `q = 1` with the certificate's `ℛ₁`**: `|R₀(χ,1)| ≤ Cert.Sharp.R1 Cert.Estar.Ifin =
𝖿₁ + 𝗓₀ + 𝒥₁(0)`, conditional on `L11_statement` (M3b). -/
theorem norm_R0_one_le_R1 (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) (χ : DirichletCharacter ℂ 1) :
    ‖R0 χ 1‖ ≤ Cert.Sharp.R1 Cert.Estar.Ifin := by
  have hχ : χ.IsPrimitive := by
    rw [DirichletCharacter.level_one χ]; exact DirichletCharacter.isPrimitive_one_level_one
  have h := norm_R0_one_le_Zhat hL hGRH hD1 hD2 hχ (q' := 1) (by norm_num)
  have hZ : Zhat 1 0 = Cert.Box.z0 := by
    have h3 : ¬ (3 : ℝ) ≤ 1 := by norm_num
    unfold Zhat Zplusq
    simp only [h3, ↓reduceIte]
    rw [ZplusZeta_zero_eq_z0]
    exact max_eq_left Cert.Sharp.z0_nonneg
  rw [hZ, Nat.cast_one, Jcal_one_zero] at h
  exact h

/-- **Lemma 5.9(3), second bound**: for `Re Y > 0` and real `q′ ≥ q`,
`|R₀(χ,Y)| ≤ 𝖿₁ + Ẑ_{q′}(0) + 𝒥_q(0) + 𝟙^{ev}(χ)(|log|Y|| + |θ|)`, conditional on `L11_statement`. -/
theorem norm_R0_le_Zhat (hL : L11_statement) (hGRH : Goldbach.GRHHyp)
    (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {q' : ℝ} (hq' : (q : ℝ) ≤ q') {Y : ℂ} (hYre : 0 < Y.re) :
    ‖R0 χ Y‖ ≤ (Cert.Sharp.f1 + Zhat q' 0 + Jcal q Cert.Sharp.cL11 0) +
      (ordZero χ : ℝ) * (|Real.log ‖Y‖| + |arg Y|) := by
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  rw [R0_eq_R0_one_add hχ hY]
  refine (norm_add_le _ _).trans (add_le_add (norm_R0_one_le_Zhat hL hGRH hD1 hD2 hχ hq') ?_)
  rw [norm_mul, norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_log_le Y) (Nat.cast_nonneg _)

end

end Goldbach.Analytic
