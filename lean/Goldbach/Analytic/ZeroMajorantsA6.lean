/-
Faz 5 M5a. Paper §6 Lemma 6.5 (`lem:A6`, "Majorants of zero sums") (a), (b), (d), and the zero-sum bound used at
s8:133 (proof of Lemma 8.6(2)).

Route (as in the paper, two local differences, both noted at the lemma):
* integration by parts `∫₀^∞ (−W′_θ) 𝔤 = W_θ(0) 𝔤(0) + ∫₀^∞ W_θ 𝔤′` is an equality here (the paper writes `≤`); the
  boundary term at `∞` is shown to vanish from the integrability of `(W_θ 𝔤)′` and `W_θ 𝔤`;
* the paper's Jensen step `∫ e^{−σt} log(q(t+e)) dt ≤ σ⁻¹ log(q(σ⁻¹+e))` is proved with the tangent line of `log` at
  `q(σ⁻¹+e)` (the same inequality; Jensen for a concave function is the integrated tangent line).
Lemma 6.4 (Lemma E) is `Goldbach.Analytic.lemmaE` (const44). The growth conditions (G_{D1}), (G_ζ) are the
certificate's hypothesis-free `Cert.Box.G_D1`, `Cert.Box.G_zeta` with `n₀^{D1} = Cert.Box.n0D1`,
`n₀^ζ = Cert.Box.n0Zeta`; `n₁ = Cert.Sharp.n1`; `𝔡_n = Cert.Box.dN`; `𝔞_{1,n} = Cert.Sharp.a1n`;
`𝔷_{1,n} = Cert.Sharp.z1n`; `b_A^ζ = 𝔞♮_{1,n₀^ζ} = Cert.Box.bAzN`. No new constants are defined; the paper's
functions `Ξ♮_{q,n}`, `𝔩♮_q`, `𝔩_{q,n}` appear written out in the statements.
-/
import Goldbach.Analytic.ZetaConj
import Goldbach.Analytic.LemmaEK

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-! ## s8:133: the zero sum of `ζ` -/

/-- **s8:133** (proof of Lemma 8.6(2), `q = 1`): under GRH, (D1′), (D2), for `Re Y > 0`,
`|∑_ρ Γ(ρ) Y^{−ρ}| ≤ |Y|^{−1/2} Z⁺_ζ(|arg Y|)` for the character mod 1 (Lemma 6.2(1), `a_𝟏 = Z_𝟏`, Lemma 6.2(4)). -/
theorem norm_zeroSum_one_le_ZplusZeta (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used)
    (hD2 : Goldbach.D2_BW) (χ : DirichletCharacter ℂ 1) {Y : ℂ} (hYre : 0 < Y.re) :
    ‖∑' ρ, zeroTerm χ Y ρ‖ ≤ ‖Y‖ ^ (-(1 / 2 : ℝ)) * ZplusZeta |arg Y| := by
  have hχ : χ.IsPrimitive := by
    rw [DirichletCharacter.level_one χ]; exact DirichletCharacter.isPrimitive_one_level_one
  have harg : |arg Y| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hYre)
  refine (norm_zeroSum_le hGRH hD1 hD2 hχ hYre).trans ?_
  rw [achi_one_eq_Zchi]
  exact mul_le_mul_of_nonneg_left (Zchi_one_le_ZplusZeta hD2 χ harg)
    (Real.rpow_nonneg (norm_nonneg _) _)

/-! ## Auxiliary bounds -/

theorem measurable_WTh (θ : ℝ) : Measurable (WTh θ) := by
  unfold WTh; fun_prop

/-- Generic integrability: `W_ϑ · f` is integrable on `(0,∞)` if `f` is measurable and `|f(t)| ≤ A + Bt + Ct²`
there, `|ϑ| < π/2`. -/
theorem integrableOn_WTh_mul {ϑ : ℝ} (hϑ : |ϑ| < Real.pi / 2) {f : ℝ → ℝ} (hf : Measurable f)
    {A B C : ℝ} (hb : ∀ t, 0 ≤ t → |f t| ≤ A + B * t + C * t ^ 2) :
    IntegrableOn (fun t => WTh ϑ t * f t) (Ioi 0) := by
  have hε : 0 < Real.pi / 2 - |ϑ| := by linarith
  set K := √Real.pi * √2 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨hg, -⟩ := Cert.Box.quadExp (A := A) (B := B) (C := C) hε
  refine Integrable.mono' (hg.const_mul K) ((measurable_WTh ϑ).mul hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  have hW0 := WTh_nonneg ϑ t
  have hW1 := WTh_le_exp (θ := ϑ) ht0
  have hf1 := hb t ht0
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW0]
  have hE := Real.exp_pos (-((Real.pi / 2 - |ϑ|) * t))
  calc WTh ϑ t * |f t| ≤ (K * Real.exp (-((Real.pi / 2 - |ϑ|) * t))) * (A + B * t + C * t ^ 2) :=
        mul_le_mul hW1 hf1 (abs_nonneg _) (by positivity)
    _ = K * (A * (t ^ 0 * Real.exp (-((Real.pi / 2 - |ϑ|) * t))) +
          B * (t ^ 1 * Real.exp (-((Real.pi / 2 - |ϑ|) * t))) +
          C * (t ^ 2 * Real.exp (-((Real.pi / 2 - |ϑ|) * t)))) := by ring

/-- `√(π/2) · 2 = √π · √2`. -/
lemma sqrt_pi_div_two_mul_two : √(Real.pi / 2) * 2 = √Real.pi * √2 := by
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h2p : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  rw [Real.sqrt_div Real.pi_pos.le, div_mul_eq_mul_div, div_eq_iff h2p.ne', mul_assoc, h2]

/-- `√(π/2)·(2/π) = √(2/π)`. -/
lemma sqrt_pi_div_two_mul_two_div_pi : √(Real.pi / 2) * (2 / Real.pi) = √(2 / Real.pi) := by
  have hpi := Real.pi_pos
  have h1 : (2 : ℝ) / Real.pi = Real.pi / 2 * (2 / Real.pi) ^ 2 := by field_simp
  conv_rhs => rw [h1]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- `W_θ(t) ≤ √(π/2) (e^{−εt} + e^{−πt/2})`, `ε = π/2 − |θ|`, `t ≥ 0` (proof of Lemma 6.5). -/
theorem WTh_le_two_exp {θ t : ℝ} (ht : 0 ≤ t) :
    WTh θ t ≤ √(Real.pi / 2) *
      (Real.exp (-((Real.pi / 2 - |θ|) * t)) + Real.exp (-(Real.pi / 2 * t))) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hr : Real.cosh (Real.pi * t) ^ (-(1 / 2 : ℝ)) = 1 / √(Real.cosh (Real.pi * t)) := by
    rw [Real.rpow_neg hc.le, Real.sqrt_eq_rpow, inv_eq_one_div]
  have h1 := Cert.Box.inv_sqrt_cosh_le (Real.pi * t)
  have h2 : Real.cosh (θ * t) ≤ (Real.exp (|θ| * t) + 1) / 2 := by
    rw [← Real.cosh_abs, abs_mul, abs_of_nonneg ht, Real.cosh_eq]
    have : Real.exp (-(|θ| * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := mul_nonneg (abs_nonneg θ) ht; linarith)
    linarith
  have hP : 0 ≤ 1 / √(Real.cosh (Real.pi * t)) := by positivity
  have hs := sqrt_pi_div_two_mul_two
  unfold WTh
  rw [hr]
  calc √Real.pi * (1 / √(Real.cosh (Real.pi * t))) * Real.cosh (θ * t)
      ≤ √Real.pi * (√2 * Real.exp (-(Real.pi * t / 2))) * ((Real.exp (|θ| * t) + 1) / 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)) h2
          (Real.cosh_pos _).le (by positivity)
    _ = (√Real.pi * √2) / 2 * (Real.exp (-(Real.pi * t / 2)) * Real.exp (|θ| * t) +
          Real.exp (-(Real.pi * t / 2))) := by ring
    _ = √(Real.pi / 2) *
        (Real.exp (-((Real.pi / 2 - |θ|) * t)) + Real.exp (-(Real.pi / 2 * t))) := by
        rw [← Real.exp_add, ← hs]
        have e1 : -(Real.pi * t / 2) + |θ| * t = -((Real.pi / 2 - |θ|) * t) := by ring
        have e2 : -(Real.pi * t / 2) = -(Real.pi / 2 * t) := by ring
        rw [e1, e2]; ring

/-- `log(q(t+e)) ≥ 1` for `q ≥ 1`, `t ≥ 0`. -/
lemma one_le_log_q {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) : 1 ≤ Real.log (q * (t + Real.exp 1)) := by
  have he := Real.exp_pos 1
  have h : Real.exp 1 ≤ q * (t + Real.exp 1) := by nlinarith
  have := Real.log_le_log he h
  rwa [Real.log_exp] at this

/-- `log(q(t+e)) ≤ qt + 3q` for `q ≥ 1`, `t ≥ 0` (crude). -/
lemma log_q_le_lin {q t : ℝ} (hq : 1 ≤ q) (ht : 0 ≤ t) : Real.log (q * (t + Real.exp 1)) ≤ q * t + 3 * q := by
  have he := Cert.Box.e_lt_28
  have he0 := Real.exp_pos 1
  have := Real.log_le_sub_one_of_pos (show 0 < q * (t + Real.exp 1) by positivity)
  nlinarith

/-! ## The ζ-part `∫ e^{−σt} (n₁ log(q(t+e)) + n₁ + n/(t+e)) dt ≤ Ξ♮_{q,n}(1/σ)` -/

/-- **Proof of Lemma 6.5(d), integral step.** For `σ > 0`, `q ≥ 1`, `n ≥ 0`:
`∫₀^∞ e^{−σt}(n₁ log(q(t+e)) + n₁ + n/(t+e)) dt ≤ Ξ♮_{q,n}(1/σ) = σ⁻¹(n₁ log(q(e+σ⁻¹)) + n₁) + n log(1 + σ⁻¹/e)`
(tangent line of `log` at `q(e+σ⁻¹)` for the first term — the paper's Jensen step — and Lemma 6.4 (E) for the last). -/
theorem int_exp_h_le {σ q n : ℝ} (hσ : 0 < σ) (hq : 1 ≤ q) (hn : 0 ≤ n) :
    IntegrableOn (fun t => Real.exp (-(σ * t)) * (Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) +
      Cert.Sharp.n1 + n / (t + Real.exp 1))) (Ioi 0) ∧
    ∫ t in Ioi 0, Real.exp (-(σ * t)) * (Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) +
      Cert.Sharp.n1 + n / (t + Real.exp 1)) ≤
      1 / σ * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 / σ)) + Cert.Sharp.n1) +
        n * Real.log (1 + 1 / σ / Real.exp 1) := by
  have he := Real.exp_pos 1
  have hpi := Real.pi_pos
  have hn1 : 0 ≤ Cert.Sharp.n1 := by unfold Cert.Sharp.n1; positivity
  set s := 1 / σ with hs
  have hs0 : 0 < s := by positivity
  have hes : 0 < Real.exp 1 + s := by positivity
  set k := q * (Real.exp 1 + s) with hk
  have hk0 : 0 < k := by positivity
  set A := Cert.Sharp.n1 * (Real.exp 1 / (Real.exp 1 + s) + Real.log k) with hA
  set B := Cert.Sharp.n1 / (Real.exp 1 + s) with hB
  obtain ⟨hMi, hMv⟩ := Cert.Box.quadExp (A := A) (B := B) (C := 0) hσ
  set F1 : ℝ → ℝ := fun t => Real.exp (-(σ * t)) *
    (Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) + Cert.Sharp.n1) with hF1
  set F2 : ℝ → ℝ := fun t => n * (Real.exp (-(σ * t)) / (t + Real.exp 1)) with hF2
  have hF2i : IntegrableOn F2 (Ioi 0) := (LemmaEK.lemmaE hσ).1.const_mul n
  -- pointwise tangent bound
  have hpt : ∀ t ∈ Ioi (0 : ℝ), F1 t ≤ A * (t ^ 0 * Real.exp (-(σ * t))) + B * (t ^ 1 * Real.exp (-(σ * t))) +
      0 * (t ^ 2 * Real.exp (-(σ * t))) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have htan := Cert.Box.log_le_tangent (show 0 < q * (t + Real.exp 1) by positivity) hk0
    have hdiv : q * (t + Real.exp 1) / k = (t + Real.exp 1) / (Real.exp 1 + s) := by
      rw [hk]; field_simp
    rw [hdiv] at htan
    have hE := Real.exp_pos (-(σ * t))
    have h1 : Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) + Cert.Sharp.n1 ≤ A + B * t := by
      have := mul_le_mul_of_nonneg_left htan hn1
      rw [hA, hB]
      have e : Cert.Sharp.n1 * ((t + Real.exp 1) / (Real.exp 1 + s) + Real.log k - 1) + Cert.Sharp.n1 =
          Cert.Sharp.n1 * (Real.exp 1 / (Real.exp 1 + s) + Real.log k) +
            Cert.Sharp.n1 / (Real.exp 1 + s) * t := by
        field_simp; ring
      linarith
    simp only [hF1, pow_zero, pow_one, one_mul, zero_mul, add_zero]
    calc Real.exp (-(σ * t)) * (Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) + Cert.Sharp.n1)
        ≤ Real.exp (-(σ * t)) * (A + B * t) := mul_le_mul_of_nonneg_left h1 hE.le
      _ = A * Real.exp (-(σ * t)) + B * (t * Real.exp (-(σ * t))) := by ring
  have hF1nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ F1 t := by
    intro t ht
    have := one_le_log_q hq (le_of_lt ht)
    simp only [hF1]
    have : 0 ≤ Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) + Cert.Sharp.n1 := by positivity
    positivity
  have hF1i : IntegrableOn F1 (Ioi 0) := by
    refine Integrable.mono' hMi ?_ ?_
    · exact (by simp only [hF1]; fun_prop : Measurable F1).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (hF1nn t ht)]
      exact hpt t ht
  have hsplit : (fun t => Real.exp (-(σ * t)) * (Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) +
      Cert.Sharp.n1 + n / (t + Real.exp 1))) = fun t => F1 t + F2 t := by
    funext t; simp only [hF1, hF2]; ring
  rw [hsplit]
  refine ⟨hF1i.add hF2i, ?_⟩
  rw [integral_add hF1i hF2i]
  have hI1 : ∫ t in Ioi 0, F1 t ≤ 1 / σ * (Cert.Sharp.n1 * Real.log k + Cert.Sharp.n1) := by
    refine (setIntegral_mono_on hF1i hMi measurableSet_Ioi hpt).trans (le_of_eq ?_)
    rw [hMv, hA, hB, hs]
    field_simp
    ring
  have hI2 : ∫ t in Ioi 0, F2 t ≤ n * Real.log (1 + 1 / σ / Real.exp 1) := by
    simp only [hF2]
    rw [integral_const_mul]
    have h := (LemmaEK.lemmaE hσ).2
    have e : 1 / (σ * Real.exp 1) = 1 / σ / Real.exp 1 := by rw [div_div]
    rw [e] at h
    exact mul_le_mul_of_nonneg_left h hn
  have : k = q * (Real.exp 1 + 1 / σ) := by rw [hk, hs]
  rw [this] at hI1
  linarith

/-! ## Lemma 6.5: the core bound -/

/-- **Proof of Lemma 6.5, core bound.** For `|θ| < π/2`, `q ≥ 1`, `n ≥ 0`, with `𝔤(t) = (n₁t + n) log(q(t+e))` and
`ε = π/2 − |θ|`:
`∫₀^∞ (−W′_θ) 𝔤 ≤ √π n log(qe) + √(π/2) [Ξ♮_{q,n}(1/ε) + Ξ♮_{q,n}(2/π)]`,
`Ξ♮_{q,n}(s) = s(n₁ log(q(e+s)) + n₁) + n log(1 + s/e)`. -/
theorem A6_core {θ q n : ℝ} (hθ : |θ| < Real.pi / 2) (hq : 1 ≤ q) (hn : 0 ≤ n) :
    IntegrableOn (fun t => mWp θ t * ((Cert.Sharp.n1 * t + n) * Real.log (q * (t + Real.exp 1)))) (Ioi 0) ∧
    ∫ t in Ioi 0, mWp θ t * ((Cert.Sharp.n1 * t + n) * Real.log (q * (t + Real.exp 1))) ≤
      √Real.pi * n * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
        ((1 / (Real.pi / 2 - |θ|) * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 / (Real.pi / 2 - |θ|))) +
            Cert.Sharp.n1) + n * Real.log (1 + 1 / (Real.pi / 2 - |θ|) / Real.exp 1)) +
         (2 / Real.pi * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1) +
            n * Real.log (1 + 2 / Real.pi / Real.exp 1))) := by
  have he := Real.exp_pos 1
  have he28 := Cert.Box.e_lt_28
  have he27 := Cert.Box.e_gt_27
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hn1 : 0 ≤ Cert.Sharp.n1 := by unfold Cert.Sharp.n1; positivity
  have hn1le : Cert.Sharp.n1 ≤ 1 := by
    unfold Cert.Sharp.n1; rw [div_le_one hpi]; linarith
  have hε : 0 < Real.pi / 2 - |θ| := by linarith
  set g : ℝ → ℝ := fun t => (Cert.Sharp.n1 * t + n) * Real.log (q * (t + Real.exp 1)) with hg
  set g' : ℝ → ℝ := fun t => Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) +
    (Cert.Sharp.n1 * t + n) / (t + Real.exp 1) with hg'
  set h : ℝ → ℝ := fun t => Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) + Cert.Sharp.n1 +
    n / (t + Real.exp 1) with hh
  -- derivative of `𝔤`
  have hgd : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g' x) x := by
    intro x hx
    have hpos : q * (x + Real.exp 1) ≠ 0 := by positivity
    have h1 : HasDerivAt (fun t => Cert.Sharp.n1 * t + n) (Cert.Sharp.n1) x := by
      simpa using ((hasDerivAt_id x).const_mul Cert.Sharp.n1).add_const n
    have h2 : HasDerivAt (fun t => Real.log (q * (t + Real.exp 1))) (1 / (x + Real.exp 1)) x := by
      have := (((hasDerivAt_id x).add_const (Real.exp 1)).const_mul q).log hpos
      refine this.congr_deriv ?_
      simp only [id, mul_one]
      field_simp
    refine (h1.mul h2).congr_deriv ?_
    simp only [hg']; field_simp
  -- bounds on `𝔤`, `𝔤′`
  have hg_nn : ∀ t, 0 ≤ t → 0 ≤ g t := fun t ht => by
    have := one_le_log_q hq ht; simp only [hg]; positivity
  have hg_le : ∀ t, 0 ≤ t → |g t| ≤ 3 * n * q + (3 * q + n * q) * t + q * t ^ 2 := by
    intro t ht
    rw [abs_of_nonneg (hg_nn t ht)]
    have hl := log_q_le_lin hq ht
    have hl0 : 0 ≤ Real.log (q * (t + Real.exp 1)) := by linarith [one_le_log_q hq ht]
    have hlin : Cert.Sharp.n1 * t + n ≤ t + n := by nlinarith
    simp only [hg]
    calc (Cert.Sharp.n1 * t + n) * Real.log (q * (t + Real.exp 1)) ≤ (t + n) * (q * t + 3 * q) :=
          mul_le_mul hlin hl hl0 (by positivity)
      _ = 3 * n * q + (3 * q + n * q) * t + q * t ^ 2 := by ring
  have hg'_nn : ∀ t, 0 ≤ t → 0 ≤ g' t := fun t ht => by
    have := one_le_log_q hq ht; simp only [hg']; positivity
  have hg'_le_h : ∀ t, 0 ≤ t → g' t ≤ h t := by
    intro t ht
    simp only [hg', hh]
    have hte : 0 < t + Real.exp 1 := by positivity
    have : (Cert.Sharp.n1 * t + n) / (t + Real.exp 1) ≤ Cert.Sharp.n1 + n / (t + Real.exp 1) := by
      rw [div_le_iff₀ hte, add_mul, div_mul_cancel₀ _ hte.ne']
      nlinarith
    linarith
  have hg'_le : ∀ t, 0 ≤ t → |g' t| ≤ (3 * q + 1 + n) + q * t + 0 * t ^ 2 := by
    intro t ht
    rw [abs_of_nonneg (hg'_nn t ht)]
    have hl := log_q_le_lin hq ht
    have hl0 : 0 ≤ Real.log (q * (t + Real.exp 1)) := by linarith [one_le_log_q hq ht]
    have hte : 1 ≤ t + Real.exp 1 := by linarith
    have h3 : Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) ≤ q * t + 3 * q := by nlinarith
    have h4 : (Cert.Sharp.n1 * t + n) / (t + Real.exp 1) ≤ 1 + n := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    simp only [hg']; linarith
  have hgm : Measurable g := by simp only [hg]; fun_prop
  have hg'm : Measurable g' := by simp only [hg']; fun_prop
  -- integrabilities
  have hI_mWg : IntegrableOn (fun t => mWp θ t * g t) (Ioi 0) :=
    integrableOn_mWp_mul hθ hgm (A := 3 * n * q) (B := 3 * q + n * q) (C := q) fun t ht =>
      ⟨hg_nn t ht, by have := hg_le t ht; rwa [abs_of_nonneg (hg_nn t ht)] at this⟩
  have hI_Wg' : IntegrableOn (fun t => WTh θ t * g' t) (Ioi 0) := integrableOn_WTh_mul hθ hg'm hg'_le
  have hI_Wg : IntegrableOn (fun t => WTh θ t * g t) (Ioi 0) := integrableOn_WTh_mul hθ hgm hg_le
  have huv' : IntegrableOn (fun t => g t * mWp θ t) (Ioi 0) :=
    hI_mWg.congr_fun (fun t _ => mul_comm _ _) measurableSet_Ioi
  have hu'v : IntegrableOn (fun t => g' t * -WTh θ t) (Ioi 0) :=
    hI_Wg'.neg.congr_fun (fun t _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  have huv : IntegrableOn (fun t => g t * -WTh θ t) (Ioi 0) :=
    hI_Wg.neg.congr_fun (fun t _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ioi
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t => -WTh θ t) (mWp θ x) x :=
    fun x _ => (hasDerivAt_WTh θ x).neg
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt g (g' x) x := fun x hx => hgd x (le_of_lt hx)
  have h_zero : Tendsto (fun t => g t * -WTh θ t) (𝓝[>] 0) (𝓝 (g 0 * -WTh θ 0)) := by
    have hc : ContinuousAt (fun t => g t * -WTh θ t) 0 :=
      (hgd 0 le_rfl).continuousAt.mul (hasDerivAt_WTh θ 0).continuousAt.neg
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have h_infty : Tendsto (fun t => g t * -WTh θ t) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (f' := fun t => g' t * -WTh θ t + g t * mWp θ t) (fun x hx => ?_) (hu'v.add huv') huv
    exact (hu x hx).mul (hv x hx)
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h_zero h_infty
  -- `∫ (−W′) 𝔤 = W(0)𝔤(0) + ∫ W 𝔤′`
  have hIBP : ∫ t in Ioi 0, mWp θ t * g t = g 0 * WTh θ 0 + ∫ t in Ioi 0, WTh θ t * g' t := by
    have e1 : ∫ t in Ioi 0, mWp θ t * g t = ∫ t in Ioi 0, g t * mWp θ t := by
      congr 1; funext t; ring
    have e2 : ∫ t in Ioi 0, g' t * -WTh θ t = -∫ t in Ioi 0, WTh θ t * g' t := by
      rw [← integral_neg]; congr 1; funext t; ring
    rw [e1, key, e2]; ring
  have hW0 : WTh θ 0 = √Real.pi := by simp [WTh]
  have hg0 : g 0 = n * Real.log (q * Real.exp 1) := by simp [hg]
  -- the two exponential integrals
  obtain ⟨hIe1, hVe1⟩ := int_exp_h_le hε hq hn
  obtain ⟨hIe2, hVe2⟩ := int_exp_h_le (σ := Real.pi / 2) (by positivity) hq hn
  have e2pi : 1 / (Real.pi / 2) = 2 / Real.pi := by rw [one_div_div]
  rw [e2pi] at hVe2
  set E1 : ℝ → ℝ := fun t => Real.exp (-((Real.pi / 2 - |θ|) * t)) * h t with hE1
  set E2 : ℝ → ℝ := fun t => Real.exp (-(Real.pi / 2 * t)) * h t with hE2
  have hRi : IntegrableOn (fun t => √(Real.pi / 2) * (E1 t + E2 t)) (Ioi 0) :=
    ((hIe1.add hIe2).const_mul (√(Real.pi / 2)))
  have hpt : ∀ t ∈ Ioi (0 : ℝ), WTh θ t * g' t ≤ √(Real.pi / 2) * (E1 t + E2 t) := by
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have hh0 : 0 ≤ h t := (hg'_nn t ht0).trans (hg'_le_h t ht0)
    calc WTh θ t * g' t ≤ (√(Real.pi / 2) *
          (Real.exp (-((Real.pi / 2 - |θ|) * t)) + Real.exp (-(Real.pi / 2 * t)))) * h t :=
          mul_le_mul (WTh_le_two_exp ht0) (hg'_le_h t ht0) (hg'_nn t ht0) (by positivity)
      _ = √(Real.pi / 2) * (E1 t + E2 t) := by simp only [hE1, hE2]; ring
  have hint : ∫ t in Ioi 0, WTh θ t * g' t ≤ √(Real.pi / 2) * ((∫ t in Ioi 0, E1 t) + ∫ t in Ioi 0, E2 t) := by
    refine (setIntegral_mono_on hI_Wg' hRi measurableSet_Ioi hpt).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add hIe1 hIe2]
  refine ⟨hI_mWg, ?_⟩
  rw [hIBP, hW0, hg0]
  have hsp : 0 ≤ √(Real.pi / 2) := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left (add_le_add hVe1 hVe2) hsp
  have hE1v : ∫ t in Ioi 0, E1 t = ∫ t in Ioi 0, Real.exp (-((Real.pi / 2 - |θ|) * t)) *
      (Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) + Cert.Sharp.n1 + n / (t + Real.exp 1)) := rfl
  have hE2v : ∫ t in Ioi 0, E2 t = ∫ t in Ioi 0, Real.exp (-(Real.pi / 2 * t)) *
      (Cert.Sharp.n1 * Real.log (q * (t + Real.exp 1)) + Cert.Sharp.n1 + n / (t + Real.exp 1)) := rfl
  rw [← hE1v, ← hE2v] at this
  nlinarith [hint, this]

/-! ## `Z⁺` below the core integral -/

/-- `Z⁺_ζ(ϑ) ≤ ∫₀^∞ (−W′_ϑ) 𝔤` with `q = 1`, `n = n₀^ζ` ((G_ζ), `Cert.Box.G_zeta`). -/
theorem ZplusZeta_le_core {ϑ : ℝ} (hϑ : |ϑ| < Real.pi / 2) :
    ZplusZeta ϑ ≤ ∫ t in Ioi 0, mWp ϑ t *
      ((Cert.Sharp.n1 * t + Cert.Box.n0Zeta) * Real.log (1 * (t + Real.exp 1))) := by
  have hn : (0 : ℝ) ≤ Cert.Box.n0Zeta := by unfold Cert.Box.n0Zeta; norm_num
  refine setIntegral_mono_on (integrableOn_mWp_NplusZeta hϑ) (A6_core hϑ le_rfl hn).1 measurableSet_Ioi ?_
  intro t ht
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  refine mul_le_mul_of_nonneg_left ?_ (mWp_nonneg ht0 hϑ.le)
  calc 2 * Cert.Box.NplusZeta t ≤ (t / Real.pi + Cert.Box.n0Zeta) * Real.log (t + Real.exp 1) :=
        Cert.Box.G_zeta ht0
    _ = (Cert.Sharp.n1 * t + Cert.Box.n0Zeta) * Real.log (1 * (t + Real.exp 1)) := by
        rw [one_mul]; unfold Cert.Sharp.n1; ring

/-- `Z⁺_q(ϑ) ≤ ∫₀^∞ (−W′_ϑ) 𝔤` with `n = n₀^{D1}`, every real `q ≥ 1` ((G_{D1}), `Cert.Box.G_D1`, for `q ≥ 3`;
`Z⁺_q = 0` for `q < 3`). -/
theorem Zplusq_le_core {q ϑ : ℝ} (hq : 1 ≤ q) (hϑ : |ϑ| < Real.pi / 2) :
    Zplusq q ϑ ≤ ∫ t in Ioi 0, mWp ϑ t *
      ((Cert.Sharp.n1 * t + Cert.Box.n0D1) * Real.log (q * (t + Real.exp 1))) := by
  have hn : (0 : ℝ) ≤ Cert.Box.n0D1 := by unfold Cert.Box.n0D1; norm_num
  obtain ⟨hIc, -⟩ := A6_core hϑ hq hn
  unfold Zplusq
  split_ifs with h3
  · unfold ZplusD1
    refine setIntegral_mono_on (integrableOn_mWp_NplusD1 h3 hϑ) hIc measurableSet_Ioi ?_
    intro t ht
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    refine mul_le_mul_of_nonneg_left ?_ (mWp_nonneg ht0 hϑ.le)
    calc Cert.Box.NplusD1 q t ≤ (t / Real.pi + Cert.Box.n0D1) * Real.log (q * (t + Real.exp 1)) :=
          Cert.Box.G_D1 h3 ht0
      _ = (Cert.Sharp.n1 * t + Cert.Box.n0D1) * Real.log (q * (t + Real.exp 1)) := by
          unfold Cert.Sharp.n1; ring
  · refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
    have := one_le_log_q hq ht0
    have hn1 : 0 ≤ Cert.Sharp.n1 := by unfold Cert.Sharp.n1; positivity
    exact mul_nonneg (mWp_nonneg ht0 hϑ.le) (by positivity)

/-! ## `ε = π/2 − arctan u ≥ 1/(1+u)` and monotonicity of `Ξ♮` -/

/-- `x/(1+x) ≤ arctan x` for `x ≥ 0`. -/
lemma div_one_add_le_arctan {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ Real.arctan x := by
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsx : √(1 + x ^ 2) ≤ 1 + x := (Real.sqrt_le_left (by linarith)).2 (by nlinarith)
  have hxs : x ≤ √(1 + x ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  set y := x / √(1 + x ^ 2) with hy
  have hy0 : 0 ≤ y := div_nonneg hx hs.le
  have hy1 : y ≤ 1 := (div_le_one hs).2 hxs
  have h1 : x / (1 + x) ≤ y := div_le_div_of_nonneg_left hx hs hsx
  have h2 : y ≤ Real.arcsin y := by
    have := Real.sin_le (Real.arcsin_nonneg.2 hy0)
    rwa [Real.sin_arcsin (by linarith) hy1] at this
  rw [Real.arctan_eq_arcsin]
  exact h1.trans h2

/-- For `u ≥ 0`, `ε := π/2 − |arctan u| ≥ 1/(1+u)`; equivalently `1/ε ≤ 1+u` (proof of Lemma 6.5). -/
theorem one_div_eps_le {u : ℝ} (hu : 0 ≤ u) :
    0 < Real.pi / 2 - |Real.arctan u| ∧ 1 / (Real.pi / 2 - |Real.arctan u|) ≤ 1 + u := by
  rw [abs_of_nonneg (Real.arctan_nonneg.2 hu)]
  have hge : 1 / (1 + u) ≤ Real.pi / 2 - Real.arctan u := by
    rcases hu.eq_or_lt with h | h
    · subst h; simp; linarith [Real.pi_gt_three]
    · rw [← Real.arctan_inv_of_pos h]
      have := div_one_add_le_arctan (inv_nonneg.2 hu)
      have e : u⁻¹ / (1 + u⁻¹) = 1 / (1 + u) := by field_simp; ring
      rwa [e] at this
  have hpos : 0 < 1 / (1 + u) := by positivity
  refine ⟨hpos.trans_le hge, ?_⟩
  have := one_div_le_one_div_of_le hpos hge
  rwa [one_div_one_div] at this

/-- `Ξ♮_{q,n}` is nondecreasing on `(0,∞)` (`q ≥ 1`, `n ≥ 0`). -/
theorem Xinat_mono {q n s s' : ℝ} (hq : 1 ≤ q) (hn : 0 ≤ n) (hs : 0 < s) (hss : s ≤ s') :
    s * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + s)) + Cert.Sharp.n1) + n * Real.log (1 + s / Real.exp 1) ≤
      s' * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + s')) + Cert.Sharp.n1) +
        n * Real.log (1 + s' / Real.exp 1) := by
  have he := Real.exp_pos 1
  have hn1 : 0 ≤ Cert.Sharp.n1 := by unfold Cert.Sharp.n1; have := Real.pi_pos; positivity
  have hl0 : 0 ≤ Real.log (q * (Real.exp 1 + s)) := by
    have := one_le_log_q hq hs.le; rw [add_comm] at this; linarith
  have hl : Real.log (q * (Real.exp 1 + s)) ≤ Real.log (q * (Real.exp 1 + s')) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hl2 : Real.log (1 + s / Real.exp 1) ≤ Real.log (1 + s' / Real.exp 1) :=
    Real.log_le_log (by positivity) (by gcongr)
  have h1 : s * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + s)) + Cert.Sharp.n1) ≤
      s' * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + s')) + Cert.Sharp.n1) := by
    apply mul_le_mul hss _ (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left hl hn1; linarith
  have h2 := mul_le_mul_of_nonneg_left hl2 hn
  linarith

/-- `Ξ♮_{q,n}(s) ≤ Ξ_{q,n}(s) = s(n₁ log(q(e+s)) + n₁ + n/e)` (`log(1+y) ≤ y`; end of the proof of Lemma 6.5). -/
theorem Xinat_le_Xi {q n s : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s) :
    s * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + s)) + Cert.Sharp.n1) + n * Real.log (1 + s / Real.exp 1) ≤
      s * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + s)) + Cert.Sharp.n1 + n / Real.exp 1) := by
  have he := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + s / Real.exp 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left h hn
  have e : n * (1 + s / Real.exp 1 - 1) = s * (n / Real.exp 1) := by ring
  rw [e] at h2
  linarith

/-! ## Lemma 6.5 (d), (a), (b) -/

/-- The right side of `A6_core` at `θ = arctan u` is at most
`𝔞♮_{q,n} + √(π/2)(1+u)𝔩♮_q(u) + 𝔡_n(u)` (`1/ε ≤ 1+u`, monotonicity of `Ξ♮`). -/
theorem core_rhs_le_nat {q n u : ℝ} (hq : 1 ≤ q) (hn : 0 ≤ n) (hu : 0 ≤ u) :
    √Real.pi * n * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
        ((1 / (Real.pi / 2 - |Real.arctan u|) * (Cert.Sharp.n1 *
            Real.log (q * (Real.exp 1 + 1 / (Real.pi / 2 - |Real.arctan u|))) + Cert.Sharp.n1) +
          n * Real.log (1 + 1 / (Real.pi / 2 - |Real.arctan u|) / Real.exp 1)) +
         (2 / Real.pi * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1) +
            n * Real.log (1 + 2 / Real.pi / Real.exp 1))) ≤
      (√Real.pi * n * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
          (2 / Real.pi * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1) +
            n * Real.log (1 + 2 / Real.pi / Real.exp 1))) +
        √(Real.pi / 2) * (1 + u) * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Cert.Sharp.n1) +
        Cert.Box.dN n u := by
  obtain ⟨hε, hεu⟩ := one_div_eps_le hu
  have hX := Xinat_mono hq hn (by positivity) hεu
  have e1 : Real.exp 1 + (1 + u) = Real.exp 1 + 1 + u := by ring
  rw [e1] at hX
  have hsp : 0 ≤ √(Real.pi / 2) := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left hX hsp
  unfold Cert.Box.dN
  have e2 : Real.sqrt (Real.pi / 2) = √(Real.pi / 2) := rfl
  nlinarith [this]

/-- **Lemma 6.5(d), ζ part**: `Z⁺_ζ(arctan u) ≤ 𝔞♮_{1,n₀^ζ} + √(π/2)(1+u)𝔩♮_1(u) + 𝔡_{n₀^ζ}(u)`, `u ≥ 0`, with
`𝔞♮_{1,n₀^ζ} = b_A^ζ = Cert.Box.bAzN` (the certificate's constant of Lemma 7.4). -/
theorem A6d_zeta {u : ℝ} (hu : 0 ≤ u) :
    ZplusZeta (Real.arctan u) ≤ Cert.Box.bAzN +
      √(Real.pi / 2) * (1 + u) * (Cert.Sharp.n1 * Real.log (Real.exp 1 + 1 + u) + Cert.Sharp.n1) +
      Cert.Box.dN Cert.Box.n0Zeta u := by
  have hn : (0 : ℝ) ≤ Cert.Box.n0Zeta := by unfold Cert.Box.n0Zeta; norm_num
  have harg : |Real.arctan u| < Real.pi / 2 := by
    rw [abs_lt]; exact ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩
  have h1 := ZplusZeta_le_core harg
  have h2 := (A6_core harg (le_refl (1 : ℝ)) hn).2
  have h3 := core_rhs_le_nat (le_refl (1 : ℝ)) hn hu
  have hb : √Real.pi * Cert.Box.n0Zeta * Real.log (1 * Real.exp 1) + √(Real.pi / 2) *
      (2 / Real.pi * (Cert.Sharp.n1 * Real.log (1 * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1) +
        Cert.Box.n0Zeta * Real.log (1 + 2 / Real.pi / Real.exp 1)) = Cert.Box.bAzN := by
    have hpi := Real.pi_pos
    have hs := sqrt_pi_div_two_mul_two_div_pi
    unfold Cert.Box.bAzN Cert.Sharp.n1
    simp only [one_mul, Real.log_exp, mul_one]
    have e3 : 2 / Real.pi / Real.exp 1 = 2 / (Real.pi * Real.exp 1) := by rw [div_div]
    rw [e3, ← hs]
    ring
  rw [hb] at h3
  simp only [one_mul] at h1 h2 h3
  linarith

/-- **Lemma 6.5(d), D1 part**: for every real `q ≥ 1` and `u ≥ 0`,
`Z⁺_q(arctan u) ≤ 𝔞♮_{q,n₀^{D1}} + √(π/2)(1+u)𝔩♮_q(u) + 𝔡_{n₀^{D1}}(u)`,
`𝔞♮_{q,n} = √π n log(qe) + √(π/2) Ξ♮_{q,n}(2/π)`. -/
theorem A6d_q {q u : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u) :
    Zplusq q (Real.arctan u) ≤
      (√Real.pi * Cert.Box.n0D1 * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
          (2 / Real.pi * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1) +
            Cert.Box.n0D1 * Real.log (1 + 2 / Real.pi / Real.exp 1))) +
        √(Real.pi / 2) * (1 + u) * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Cert.Sharp.n1) +
        Cert.Box.dN Cert.Box.n0D1 u := by
  have hn : (0 : ℝ) ≤ Cert.Box.n0D1 := by unfold Cert.Box.n0D1; norm_num
  have harg : |Real.arctan u| < Real.pi / 2 := by
    rw [abs_lt]; exact ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩
  exact ((Zplusq_le_core hq harg).trans (A6_core harg hq hn).2).trans (core_rhs_le_nat hq hn hu)

/-- `Ξ_{q,n}`-form of the core bound at `θ = arctan u`: at most `𝔞_{q,n} + √(π/2)(1+u)𝔩_{q,n}(u)`
(Lemma 6.5(a), (b): `Ξ♮ ≤ Ξ` and `1/ε ≤ 1+u`). -/
theorem core_rhs_le_Xi {q n u : ℝ} (hq : 1 ≤ q) (hn : 0 ≤ n) (hu : 0 ≤ u) :
    √Real.pi * n * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
        ((1 / (Real.pi / 2 - |Real.arctan u|) * (Cert.Sharp.n1 *
            Real.log (q * (Real.exp 1 + 1 / (Real.pi / 2 - |Real.arctan u|))) + Cert.Sharp.n1) +
          n * Real.log (1 + 1 / (Real.pi / 2 - |Real.arctan u|) / Real.exp 1)) +
         (2 / Real.pi * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1) +
            n * Real.log (1 + 2 / Real.pi / Real.exp 1))) ≤
      (√Real.pi * n * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
          (2 / Real.pi * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1 +
            n / Real.exp 1))) +
        √(Real.pi / 2) * (1 + u) *
          (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Cert.Sharp.n1 + n / Real.exp 1) := by
  obtain ⟨hε, hεu⟩ := one_div_eps_le hu
  have hX := Xinat_mono hq hn (by positivity) hεu
  have hX2 := Xinat_le_Xi (q := q) hn (show (0 : ℝ) ≤ 1 + u by linarith)
  have hX3 := Xinat_le_Xi (q := q) hn (show (0 : ℝ) ≤ 2 / Real.pi by have := Real.pi_pos; positivity)
  have e1 : Real.exp 1 + (1 + u) = Real.exp 1 + 1 + u := by ring
  rw [e1] at hX hX2
  have hsp : 0 ≤ √(Real.pi / 2) := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left (add_le_add (hX.trans hX2) hX3) hsp
  nlinarith [this]

/-- `𝔞_{q,n} = c_A(n) log q + 𝔞_{1,n}` with the certificate's `Cert.Sharp.cAf`, `Cert.Sharp.a1n`
(the identity before Lemma 6.5(c)). -/
theorem frak_a_eq {q n : ℝ} (hq : 0 < q) :
    √Real.pi * n * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
      (2 / Real.pi * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1 + n / Real.exp 1)) =
      Cert.Sharp.cAf n * Real.log q + Cert.Sharp.a1n n := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  rw [Real.log_mul hq.ne' he.ne', Real.log_exp, Real.log_mul hq.ne' (show (0:ℝ) < Real.exp 1 + 2 / Real.pi by positivity).ne']
  unfold Cert.Sharp.cAf Cert.Sharp.a1n Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Sharp.lep
  rw [← sqrt_pi_div_two_mul_two_div_pi]
  ring

/-- **Lemma 6.5(a)**: `Z⁺_ζ(arctan u) ≤ 𝔞_{1,n₀^ζ} + √(π/2)(1+u)𝔩_{1,n₀^ζ}(u)` (`u ≥ 0`), with the certificate's
`𝔞_{1,n} = Cert.Sharp.a1n`. -/
theorem A6a_zeta {u : ℝ} (hu : 0 ≤ u) :
    ZplusZeta (Real.arctan u) ≤ Cert.Sharp.a1n Cert.Box.n0Zeta + √(Real.pi / 2) * (1 + u) *
      (Cert.Sharp.n1 * Real.log (Real.exp 1 + 1 + u) + Cert.Sharp.n1 + Cert.Box.n0Zeta / Real.exp 1) := by
  have hn : (0 : ℝ) ≤ Cert.Box.n0Zeta := by unfold Cert.Box.n0Zeta; norm_num
  have harg : |Real.arctan u| < Real.pi / 2 := by
    rw [abs_lt]; exact ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩
  have h := ((ZplusZeta_le_core harg).trans (A6_core harg (le_refl (1 : ℝ)) hn).2).trans
    (core_rhs_le_Xi (le_refl (1 : ℝ)) hn hu)
  rw [frak_a_eq one_pos, Real.log_one, mul_zero, zero_add] at h
  simpa only [one_mul] using h

/-- **Lemma 6.5(b)**: for every real `q ≥ 1`, `u ≥ 0`:
`Z⁺_q(arctan u) ≤ 𝔞_{q,n₀^{D1}} + √(π/2)(1+u)𝔩_{q,n₀^{D1}}(u)`, with `𝔞_{q,n} = c_A(n) log q + 𝔞_{1,n}`
(`Cert.Sharp.cAf`, `Cert.Sharp.a1n`). -/
theorem A6b_q {q u : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u) :
    Zplusq q (Real.arctan u) ≤ Cert.Sharp.cAf Cert.Box.n0D1 * Real.log q + Cert.Sharp.a1n Cert.Box.n0D1 +
      √(Real.pi / 2) * (1 + u) *
        (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Cert.Sharp.n1 + Cert.Box.n0D1 / Real.exp 1) := by
  have hn : (0 : ℝ) ≤ Cert.Box.n0D1 := by unfold Cert.Box.n0D1; norm_num
  have harg : |Real.arctan u| < Real.pi / 2 := by
    rw [abs_lt]; exact ⟨Real.neg_pi_div_two_lt_arctan u, Real.arctan_lt_pi_div_two u⟩
  have h := ((Zplusq_le_core hq harg).trans (A6_core harg hq hn).2).trans (core_rhs_le_Xi hq hn hu)
  rwa [frak_a_eq (by linarith)] at h

/-- The core bound at `θ = 0`: at most `𝔷_{q,n} = √π n log(qe) + 2√(π/2) Ξ_{q,n}(2/π)`. -/
theorem core_zero_le {q n : ℝ} (hq : 1 ≤ q) (hn : 0 ≤ n) :
    ∫ t in Ioi 0, mWp 0 t * ((Cert.Sharp.n1 * t + n) * Real.log (q * (t + Real.exp 1))) ≤
      √Real.pi * n * Real.log (q * Real.exp 1) + 2 * √(Real.pi / 2) *
        (2 / Real.pi * (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Cert.Sharp.n1 +
          n / Real.exp 1)) := by
  have hpi := Real.pi_pos
  have h0 : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; positivity
  have h := (A6_core h0 hq hn).2
  have e : 1 / (Real.pi / 2 - |(0 : ℝ)|) = 2 / Real.pi := by rw [abs_zero, sub_zero, one_div_div]
  rw [e] at h
  have hX3 := Xinat_le_Xi (q := q) hn (show (0 : ℝ) ≤ 2 / Real.pi by positivity)
  have hsp : 0 ≤ √(Real.pi / 2) := Real.sqrt_nonneg _
  have := mul_le_mul_of_nonneg_left (add_le_add hX3 hX3) hsp
  nlinarith [this]

/-- **Lemma 6.5(a), second bound**: `Z⁺_ζ(0) = 𝗓₀ ≤ 𝔷_{1,n₀^ζ}` (`Cert.Sharp.z1n`). -/
theorem A6a_zeta_zero : ZplusZeta 0 ≤ Cert.Sharp.z1n Cert.Box.n0Zeta := by
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) ≤ Cert.Box.n0Zeta := by unfold Cert.Box.n0Zeta; norm_num
  have h0 : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; positivity
  have h := (ZplusZeta_le_core h0).trans (core_zero_le (le_refl (1 : ℝ)) hn)
  refine h.trans (le_of_eq ?_)
  unfold Cert.Sharp.z1n Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Sharp.lep
  simp only [one_mul, Real.log_exp, mul_one]
  rw [← sqrt_pi_div_two_mul_two_div_pi]
  ring

/-- **Lemma 6.5(b), second bound**: `Z⁺_q(0) ≤ 𝔷_{q,n₀^{D1}} = (√π n + 2√(2/π) n₁) log q + 𝔷_{1,n₀^{D1}}`,
every real `q ≥ 1`. -/
theorem A6b_q_zero {q : ℝ} (hq : 1 ≤ q) :
    Zplusq q 0 ≤ (Cert.Sharp.sqpi * Cert.Box.n0D1 + 2 * Cert.Sharp.s2p * Cert.Sharp.n1) * Real.log q +
      Cert.Sharp.z1n Cert.Box.n0D1 := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  have hq0 : 0 < q := by linarith
  have hn : (0 : ℝ) ≤ Cert.Box.n0D1 := by unfold Cert.Box.n0D1; norm_num
  have h0 : |(0 : ℝ)| < Real.pi / 2 := by rw [abs_zero]; positivity
  have h := (Zplusq_le_core hq h0).trans (core_zero_le hq hn)
  refine h.trans (le_of_eq ?_)
  rw [Real.log_mul hq0.ne' he.ne', Real.log_exp, Real.log_mul hq0.ne' (show (0:ℝ) < Real.exp 1 + 2 / Real.pi by positivity).ne']
  unfold Cert.Sharp.z1n Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Sharp.lep
  rw [← sqrt_pi_div_two_mul_two_div_pi]
  ring

/-! ## Lemma 6.5 (c) -/

/-- `n ↦ 𝔞_{1,n}` (`Cert.Sharp.a1n`) is nondecreasing. -/
lemma a1n_mono {n n' : ℝ} (h : n ≤ n') : Cert.Sharp.a1n n ≤ Cert.Sharp.a1n n' := by
  have he := Real.exp_pos 1
  unfold Cert.Sharp.a1n
  have h1 : Cert.Sharp.sqpi * n ≤ Cert.Sharp.sqpi * n' :=
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  have h2 : n / Real.exp 1 ≤ n' / Real.exp 1 := div_le_div_of_nonneg_right h he.le
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left h2 (Cert.Sharp.n1 * Cert.Sharp.lep + Cert.Sharp.n1))
    (Real.sqrt_nonneg (2 / Real.pi))
  unfold Cert.Sharp.s2p at *
  linarith

/-- `n ↦ 𝔷_{1,n}` (`Cert.Sharp.z1n`) is nondecreasing. -/
lemma z1n_mono {n n' : ℝ} (h : n ≤ n') : Cert.Sharp.z1n n ≤ Cert.Sharp.z1n n' := by
  have he := Real.exp_pos 1
  unfold Cert.Sharp.z1n
  have h1 : Cert.Sharp.sqpi * n ≤ Cert.Sharp.sqpi * n' :=
    mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
  have h2 : n / Real.exp 1 ≤ n' / Real.exp 1 := div_le_div_of_nonneg_right h he.le
  have h0 : (0 : ℝ) ≤ 2 * Cert.Sharp.s2p := by unfold Cert.Sharp.s2p; positivity
  have h3 := mul_le_mul_of_nonneg_left (add_le_add_left h2 (Cert.Sharp.n1 * Cert.Sharp.lep + Cert.Sharp.n1)) h0
  linarith

/-- **Lemma 6.5(c), first bound**: for every real `q ≥ 1`, `u ≥ 0`, with `n₀^∨ = max(n₀^{D1}, n₀^ζ)`:
`Ẑ_q(arctan u) ≤ c_A log q + 𝔞_{1,n₀^∨} + √(π/2)(1+u)𝔩_{q,n₀^∨}(u)`, `c_A = Cert.Sharp.cAf n₀^{D1}`. -/
theorem A6c {q u : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u) :
    Zhat q (Real.arctan u) ≤ Cert.Sharp.cAf Cert.Box.n0D1 * Real.log q +
      Cert.Sharp.a1n (max Cert.Box.n0D1 Cert.Box.n0Zeta) + √(Real.pi / 2) * (1 + u) *
        (Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Cert.Sharp.n1 +
          max Cert.Box.n0D1 Cert.Box.n0Zeta / Real.exp 1) := by
  have he := Real.exp_pos 1
  have hpi := Real.pi_pos
  have hn1 : 0 ≤ Cert.Sharp.n1 := by unfold Cert.Sharp.n1; positivity
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hcA : 0 ≤ Cert.Sharp.cAf Cert.Box.n0D1 := by
    unfold Cert.Sharp.cAf Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Box.n0D1; positivity
  have hsp : 0 ≤ √(Real.pi / 2) * (1 + u) := by positivity
  have hlog : Real.log (Real.exp 1 + 1 + u) ≤ Real.log (q * (Real.exp 1 + 1 + u)) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hZ := A6a_zeta hu
  have hD := A6b_q hq hu
  have hmZ : Cert.Box.n0Zeta ≤ max Cert.Box.n0D1 Cert.Box.n0Zeta := le_max_right _ _
  have hmD : Cert.Box.n0D1 ≤ max Cert.Box.n0D1 Cert.Box.n0Zeta := le_max_left _ _
  have hBZ : Cert.Sharp.n1 * Real.log (Real.exp 1 + 1 + u) + Cert.Sharp.n1 + Cert.Box.n0Zeta / Real.exp 1 ≤
      Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Cert.Sharp.n1 +
        max Cert.Box.n0D1 Cert.Box.n0Zeta / Real.exp 1 := by
    have := mul_le_mul_of_nonneg_left hlog hn1
    have := div_le_div_of_nonneg_right hmZ he.le
    linarith
  have hBD : Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Cert.Sharp.n1 + Cert.Box.n0D1 / Real.exp 1 ≤
      Cert.Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Cert.Sharp.n1 +
        max Cert.Box.n0D1 Cert.Box.n0Zeta / Real.exp 1 := by
    have := div_le_div_of_nonneg_right hmD he.le
    linarith
  have h1 := mul_le_mul_of_nonneg_left hBZ hsp
  have h2 := mul_le_mul_of_nonneg_left hBD hsp
  have ha1 := a1n_mono hmZ
  have ha2 := a1n_mono hmD
  have hcl := mul_nonneg hcA hlq
  unfold Zhat
  refine max_le ?_ ?_ <;> nlinarith

/-- **Lemma 6.5(c), second bound**: `Ẑ_q(0) ≤ c_Z log q + 𝔷_{1,n₀^∨}`, `c_Z = √π n₀^{D1} + 2√(2/π) n₁`
(as `Cert.Sharp.cZ`), every real `q ≥ 1`. -/
theorem A6c_zero {q : ℝ} (hq : 1 ≤ q) :
    Zhat q 0 ≤ (Cert.Sharp.sqpi * Cert.Box.n0D1 + 2 * Cert.Sharp.s2p * Cert.Sharp.n1) * Real.log q +
      Cert.Sharp.z1n (max Cert.Box.n0D1 Cert.Box.n0Zeta) := by
  have hpi := Real.pi_pos
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hcZ : 0 ≤ Cert.Sharp.sqpi * Cert.Box.n0D1 + 2 * Cert.Sharp.s2p * Cert.Sharp.n1 := by
    unfold Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Sharp.n1 Cert.Box.n0D1; positivity
  have h1 := A6a_zeta_zero
  have h2 := A6b_q_zero hq
  have hz1 := z1n_mono (le_max_right Cert.Box.n0D1 Cert.Box.n0Zeta)
  have hz2 := z1n_mono (le_max_left Cert.Box.n0D1 Cert.Box.n0Zeta)
  have hcl := mul_nonneg hcZ hlq
  unfold Zhat
  refine max_le ?_ ?_ <;> linarith

end

end Goldbach.Analytic
