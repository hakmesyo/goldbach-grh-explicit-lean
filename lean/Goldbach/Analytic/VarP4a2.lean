/-
Faz 5 M7d (Z1). Paper §8, Lemma `lem:P4a`(2): `|𝒳| ≤ 𝒳_Z⁺ + 𝒳_h⁺ + 𝒳_Θ⁺`.

Definitions as in the paper (s8, before Lemma `lem:P4a`, and Lemma `lem:P4a`(2)):
* `l1fun u = 𝔩_1(u) = 𝔩_{1,n₀^ζ}(u) = n₁ log(e+1+u) + n₁ + n₀^ζ/e` (Lemma 6.5(a), `A6a_zeta`);
* `h1fun N = 𝔥_1(N) = ℛ_1 + (ν + π/Q)^{1/2} 𝒥_1(arctan U^c)`;
* `XZplus N = 𝒳_Z⁺ = (3𝔞_1 c_{8b}/π)(λN)^{1/2}(1 + log Q) + 2c_{1/2} λN Q^{−1/2} 𝔩_1(U^c)`, `𝔞_1 = 𝔞_{1,n₀^ζ}`;
* `Xhplus N = 𝒳_h⁺ = (c_{8b}/π) arsinh(U^c)(1 + log Q)[(log Q/log 2)ℓ_λ + c_Θ log Q + 𝔥_1(N)]`;
* `XThplus N = 𝒳_Θ⁺ = (c_{8b}/π) arsinh(U^c) Q (ℓ_λ + c_Θ log Q)`;
with the true Euler products `c_{8b}`, `c_{1/2}` (M6a).

Proof as in the paper: `Xvar_formula`; `F_{χ₀} = (f_{χ₀} − f_ζ) + (f_ζ − Y^{−1})` where `f_ζ` is `f` of the primitive
character `(1 : DirichletCharacter ℂ q).primitiveCharacter` (conductor 1; critic 1730 (f)9: the type difference is
handled by the conductor-1 form of the explicit formula — the auxiliary lemma `norm_fzeta_sub_inv_le` is stated for any
level `n` with `n = 1` and `subst`s the level; no `HEq`); `|f_{χ₀} − f_ζ| ≤ Θ^abs_q ≤ Θ⁺_Q` (P3b(1), A9);
`|f_ζ − Y^{−1}| ≤ |Y|^{−1/2}Z⁺_ζ(|θ|) + 𝔥_1(N)` on the core (P3c, P3c* with `𝟙^ev = 0`, P3d with `q = 1`); A3 with
`s = 3/2` applied to the continuous pointwise A6(a) majorant (critic 1730 (d)); `∫₀^V(1+u²)^{−3/4} ≤ 3`,
`(1+u) ≤ √2(1+u²)^{1/2}`, `(1+u²)^{−1/4} ≤ u^{−1/2}`; `∫|Y|^{−1} = (1/π)arsinh(U^c/q)`; A4(b), A4(c),
`Σ μ²q/φ ≤ c_{8b}Q`; `|Θ^Σ_q| ≤ q(ℓ_λ + c_Θ log q)` (Lemma A1).
-/
import Goldbach.Analytic.VarP4e3
import Goldbach.Analytic.VarBridges

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Analytic Goldbach.Elementary DirichletCharacter

/-! ## Definitions -/

/-- `𝔩_1(u) = 𝔩_{1,n₀^ζ}(u) = n₁ log(e+1+u) + n₁ + n₀^ζ/e`. -/
def l1fun (u : ℝ) : ℝ := n1 * Real.log (Real.exp 1 + 1 + u) + n1 + Cert.Box.n0Zeta / Real.exp 1

/-- `𝔥_1(N) = ℛ_1 + (ν + π/Q)^{1/2} 𝒥_1(arctan U^c)`. -/
def h1fun (N : ℝ) : ℝ := Rcal 1 + √(nu N + Real.pi / (Qn N : ℝ)) * Jcal 1 cL11 (Real.arctan (Ucore N))

/-- `𝒳_Z⁺ = (3𝔞_1 c_{8b}/π)(λN)^{1/2}(1 + log Q) + 2c_{1/2} λN Q^{−1/2} 𝔩_1(U^c)`. -/
def XZplus (N : ℝ) : ℝ :=
  3 * a1n Cert.Box.n0Zeta * c8b / Real.pi * √(lam * N) * (1 + Real.log (Qn N : ℝ)) +
    2 * chalf * (lam * N) / √(Qn N : ℝ) * l1fun (Ucore N)

/-- `𝒳_h⁺ = (c_{8b}/π) arsinh(U^c)(1 + log Q)[(log Q/log 2)ℓ_λ + c_Θ log Q + 𝔥_1(N)]`. -/
def Xhplus (N : ℝ) : ℝ :=
  c8b / Real.pi * Real.arsinh (Ucore N) * (1 + Real.log (Qn N : ℝ)) *
    (Real.log (Qn N : ℝ) / Real.log 2 * ell N + cTheta * Real.log (Qn N : ℝ) + h1fun N)

/-- `𝒳_Θ⁺ = (c_{8b}/π) arsinh(U^c) Q (ℓ_λ + c_Θ log Q)`. -/
def XThplus (N : ℝ) : ℝ :=
  c8b / Real.pi * Real.arsinh (Ucore N) * (Qn N : ℝ) * (ell N + cTheta * Real.log (Qn N : ℝ))

/-! ## The zeta part on the core -/

/-- The explicit formula for the character of conductor 1 (stated for any level `n = 1`, then `subst`):
`|f_ψ(Y) − Y^{−1}| ≤ |Y|^{−1/2}Z⁺_ζ(|θ|) + ℛ_1 + |Y|^{1/2}𝒥_1(|θ|)` (GRH, D1, D2, `Re Y > 0`). -/
lemma norm_fzeta_sub_inv_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {n : ℕ} [NeZero n] (hn : n = 1) (ψ : DirichletCharacter ℂ n) {Y : ℂ} (hYre : 0 < Y.re) :
    ‖fchi ψ Y - Y⁻¹‖ ≤
      ‖Y‖ ^ (-(1 / 2 : ℝ)) * ZplusZeta |arg Y| + Rcal 1 + ‖Y‖ ^ (1 / 2 : ℝ) * Jcal 1 cL11 |arg Y| := by
  subst hn
  have hψ : ψ.IsPrimitive := by
    rw [DirichletCharacter.level_one ψ]; exact DirichletCharacter.isPrimitive_one_level_one
  obtain ⟨hEF, hJ⟩ := explicit_formula_certified hGRH hD1 hD2 hψ hYre
  rw [if_pos rfl] at hEF
  have hS := norm_zeroSum_one_le_ZplusZeta hGRH hD1 hD2 ψ hYre
  have hY0 : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  have hord : ordZero ψ = 0 := by rw [ordZero_eq hψ]; simp
  have hR : ‖R0 ψ Y‖ ≤ Rcal 1 := by
    rw [R0_eq_R0_one_add hψ hY0, hord, Nat.cast_zero, zero_mul, add_zero]
    exact norm_R0_one_le_Rcal_certified hGRH hD1 hD2 hψ (by norm_num)
  rw [Nat.cast_one] at hJ
  have e : fchi ψ Y - Y⁻¹ = -(∑' ρ, zeroTerm ψ Y ρ) + R0 ψ Y + Jfun ψ Y := by rw [hEF]; ring
  rw [e]
  have h3 := norm_add₃_le (a := -(∑' ρ, zeroTerm ψ Y ρ)) (b := R0 ψ Y) (c := Jfun ψ Y)
  rw [norm_neg] at h3
  linarith

lemma Rcal_one_nonneg : 0 ≤ Rcal 1 := by
  unfold Rcal
  have h1 : (1 : ℝ) ≤ f1 := le_max_left _ _
  have h2 : 0 ≤ Zhat (1 : ℝ) 0 := le_max_of_le_right (Zplusq_nonneg (by rw [abs_zero]; positivity))
  have h3 : 0 ≤ Jcal (1 : ℝ) cL11 0 := by
    have := Jcal_nonneg (q := 1) cL11_nonneg 0
    simpa using this
  linarith

lemma h1fun_nonneg (N : ℝ) : 0 ≤ h1fun N := by
  unfold h1fun
  have := Rcal_one_nonneg
  have h3 : 0 ≤ Jcal (1 : ℝ) cL11 (Real.arctan (Ucore N)) := by
    have := Jcal_nonneg (q := 1) cL11_nonneg (Real.arctan (Ucore N))
    simpa using this
  have := mul_nonneg (Real.sqrt_nonneg (nu N + Real.pi / (Qn N : ℝ))) h3
  linarith

/-- **The core bound of `F_{χ₀}`** (proof of Lemma `lem:P4a`(2)): for `N ≥ N_*`, `1 ≤ q ≤ Q`, `|β| ≤ δ_q`,
`|f_{χ₀}(Y) − Y^{−1}| ≤ Θ⁺_Q + |Y|^{−1/2}Z⁺_ζ(|θ|) + 𝔥_1(N)` (GRH, D1, D2). -/
theorem norm_Fchi0_le_core (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) {q : ℕ} [NeZero q] (hqQ : q ≤ Qn N) {β : ℝ} (hβ : |β| ≤ Farey.delta (Qn N) q) :
    ‖fchi (1 : DirichletCharacter ℂ q) (Farey.Yb N β) - (Farey.Yb N β)⁻¹‖ ≤
      ThetaQ N + ‖Farey.Yb N β‖ ^ (-(1 / 2 : ℝ)) * ZplusZeta |arg (Farey.Yb N β)| + h1fun N := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hlam := S1 hN
  have hlamp : 0 < lam * N := by linarith
  have hQ := S2 hN
  obtain ⟨-, hYn, harg⟩ := core_facts hN hq1 hβ
  set Y := Farey.Yb N β with hYdef
  have hYre : Y.re = nu N := Farey.Yb_re N β
  have hYpos : 0 < Y.re := by rw [hYre]; exact nu_pos_of hlamp
  have hdiff := P3b_1 hlamp (1 : DirichletCharacter ℂ q) hYre
  have hTh := (ThetaAbs_le_ThetaPlus (by linarith : 1 ≤ lam * N) (NeZero.ne q)).trans
    (ThetaPlus_le_ThetaQ hN hq1 hqQ)
  have hcond : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
  have hz := norm_fzeta_sub_inv_le hGRH hD1 hD2 hcond (1 : DirichletCharacter ℂ q).primitiveCharacter hYpos
  have hargpi : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYpos)
  have hJt : Jcal (1 : ℝ) cL11 |arg Y| ≤ Jcal (1 : ℝ) cL11 (Real.arctan (Ucore N)) := by
    have := Jcal_mono_theta (q := 1) cL11_nonneg (abs_nonneg _) harg (Real.arctan_lt_pi_div_two _)
    simpa using this
  have hJ0 : 0 ≤ Jcal (1 : ℝ) cL11 |arg Y| := by
    have := Jcal_nonneg (q := 1) cL11_nonneg |arg Y|
    simpa using this
  have hs : ‖Y‖ ^ (1 / 2 : ℝ) ≤ √(nu N + Real.pi / (Qn N : ℝ)) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hYn
  have hJ : ‖Y‖ ^ (1 / 2 : ℝ) * Jcal 1 cL11 |arg Y| ≤
      √(nu N + Real.pi / (Qn N : ℝ)) * Jcal 1 cL11 (Real.arctan (Ucore N)) :=
    mul_le_mul hs hJt hJ0 (Real.sqrt_nonneg _)
  have e : fchi (1 : DirichletCharacter ℂ q) Y - Y⁻¹ =
      (fchi (1 : DirichletCharacter ℂ q) Y - fchi (1 : DirichletCharacter ℂ q).primitiveCharacter Y) +
        (fchi (1 : DirichletCharacter ℂ q).primitiveCharacter Y - Y⁻¹) := by ring
  rw [e]
  have h2 := norm_add_le (fchi (1 : DirichletCharacter ℂ q) Y - fchi (1 : DirichletCharacter ℂ q).primitiveCharacter Y)
    (fchi (1 : DirichletCharacter ℂ q).primitiveCharacter Y - Y⁻¹)
  unfold h1fun
  linarith

/-! ## The inner integral -/

/-- `∫₀^V (1+u²)^{−3/4} ≤ 3` (`∫₀^1 du + ∫₁^∞ u^{−3/2} du`). -/
lemma integral_w34_le {V : ℝ} (hV : 0 ≤ V) : ∫ u in (0 : ℝ)..V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ 3 := by
  have hcont : Continuous fun u : ℝ => (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    Continuous.rpow_const (by fun_prop) (fun u => Or.inl (by positivity))
  have hle1 : ∀ u : ℝ, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ 1 := fun u =>
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg u]) (by norm_num)
  rcases le_or_gt V 1 with hV1 | hV1
  · calc ∫ u in (0 : ℝ)..V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ ∫ u in (0 : ℝ)..V, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hV (hcont.intervalIntegrable _ _) intervalIntegrable_const
            (fun u _ => hle1 u)
      _ = V := by simp
      _ ≤ 3 := by linarith
  · have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (μ := volume) 0 1)
      (hcont.intervalIntegrable (μ := volume) 1 V)).symm
    rw [hsplit]
    have h1 : ∫ u in (0 : ℝ)..1, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ 1 := by
      calc ∫ u in (0 : ℝ)..1, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ ∫ u in (0 : ℝ)..1, (1 : ℝ) :=
            intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable _ _) intervalIntegrable_const
              (fun u _ => hle1 u)
        _ = 1 := by simp
    have h0 : (0 : ℝ) ∉ Set.uIcc 1 V := by
      rw [Set.uIcc_of_le hV1.le]; intro h; linarith [h.1]
    have hpw : ∀ u ∈ Set.Icc (1 : ℝ) V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ u ^ (-(3 / 2 : ℝ)) := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hb : u ^ 2 ≤ 1 + u ^ 2 := by linarith
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num : (-(3 / 2 : ℝ) / 2) ≤ 0)
      have e : (u ^ 2) ^ (-(3 / 2 : ℝ) / 2) = u ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
      rw [e] at h; exact h
    have hint : IntervalIntegrable (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) volume 1 V :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr h0)
    have h2 : ∫ u in (1 : ℝ)..V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ 2 := by
      calc ∫ u in (1 : ℝ)..V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) ≤ ∫ u in (1 : ℝ)..V, u ^ (-(3 / 2 : ℝ)) :=
            intervalIntegral.integral_mono_on hV1.le (hcont.intervalIntegrable _ _) hint hpw
        _ = (V ^ (-(3 / 2 : ℝ) + 1) - 1 ^ (-(3 / 2 : ℝ) + 1)) / (-(3 / 2 : ℝ) + 1) :=
            integral_rpow (Or.inr ⟨by norm_num, h0⟩)
        _ ≤ 2 := by
            have hp : 0 ≤ V ^ (-(3 / 2 : ℝ) + 1) := Real.rpow_nonneg (by linarith) _
            rw [Real.one_rpow]
            have e : (-(3 / 2 : ℝ) + 1) = -1 / 2 := by norm_num
            rw [e]
            have : (V ^ (-1 / 2 : ℝ) - 1) / (-1 / 2 : ℝ) = 2 - 2 * V ^ (-1 / 2 : ℝ) := by ring
            rw [this]
            have hp' : 0 ≤ V ^ (-1 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
            linarith
    linarith

/-- **The inner integral of 𝒳_Z** (proof of Lemma `lem:P4a`(2)): for `V, a, ℓ ≥ 0`,
`∫₀^V (1+u²)^{−3/4}(a + √(π/2)(1+u)ℓ) du ≤ 3a + 2√π V^{1/2} ℓ`. -/
lemma inner_integral_XZ_le {V a l : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hl : 0 ≤ l) :
    ∫ u in (0 : ℝ)..V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (a + √(Real.pi / 2) * (1 + u) * l) ≤
      3 * a + 2 * √Real.pi * √V * l := by
  have hpi := Real.pi_pos
  have hw : Continuous fun u : ℝ => (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    Continuous.rpow_const (by fun_prop) (fun u => Or.inl (by positivity))
  have hcont : Continuous fun u : ℝ => (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (a + √(Real.pi / 2) * (1 + u) * l) :=
    hw.mul (by fun_prop)
  have hsq : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 V :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hg : IntervalIntegrable (fun u : ℝ => a * (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) +
      √Real.pi * l * u ^ (-(1 / 2 : ℝ))) volume 0 V :=
    ((hw.intervalIntegrable 0 V).const_mul a).add (hsq.const_mul _)
  have hpt : ∀ u ∈ Set.Ioo (0 : ℝ) V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (a + √(Real.pi / 2) * (1 + u) * l) ≤
      a * (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) + √Real.pi * l * u ^ (-(1 / 2 : ℝ)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hp : 0 < 1 + u ^ 2 := by positivity
    -- `(1+u²)^{−3/4}(1+u) ≤ √2 u^{−1/2}`
    have h1u : 1 + u ≤ √2 * (1 + u ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num)]
      rw [show (1 : ℝ) + u = √((1 + u) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (1 - u)])
    have hpow : (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (1 + u ^ 2) ^ (1 / 2 : ℝ) = (1 + u ^ 2) ^ (-(1 / 2 : ℝ) / 2) := by
      rw [← Real.rpow_add hp]; norm_num
    have hq : (1 + u ^ 2) ^ (-(1 / 2 : ℝ) / 2) ≤ u ^ (-(1 / 2 : ℝ)) := by
      have hb : u ^ 2 ≤ 1 + u ^ 2 := by linarith
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hb (by norm_num : (-(1 / 2 : ℝ) / 2) ≤ 0)
      have e : (u ^ 2) ^ (-(1 / 2 : ℝ) / 2) = u ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
      rw [e] at h; exact h
    have hw0 : 0 ≤ (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) := Real.rpow_nonneg hp.le _
    have hk : (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (1 + u) ≤ √2 * u ^ (-(1 / 2 : ℝ)) := by
      calc (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (1 + u)
          ≤ (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (√2 * (1 + u ^ 2) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1u hw0
        _ = √2 * ((1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (1 + u ^ 2) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ √2 * u ^ (-(1 / 2 : ℝ)) := by rw [hpow]; exact mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg _)
    have hs2 : √(Real.pi / 2) * √2 = √Real.pi := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    have hc : 0 ≤ √(Real.pi / 2) * l := mul_nonneg (Real.sqrt_nonneg _) hl
    calc (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (a + √(Real.pi / 2) * (1 + u) * l)
        = a * (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) +
            √(Real.pi / 2) * l * ((1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (1 + u)) := by ring
      _ ≤ a * (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) + √(Real.pi / 2) * l * (√2 * u ^ (-(1 / 2 : ℝ))) := by
          have := mul_le_mul_of_nonneg_left hk hc
          linarith
      _ = a * (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) + √Real.pi * l * u ^ (-(1 / 2 : ℝ)) := by
          rw [← hs2]; ring
  calc ∫ u in (0 : ℝ)..V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) * (a + √(Real.pi / 2) * (1 + u) * l)
      ≤ ∫ u in (0 : ℝ)..V, (a * (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2) + √Real.pi * l * u ^ (-(1 / 2 : ℝ))) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hV (hcont.intervalIntegrable _ _) hg hpt
    _ = a * (∫ u in (0 : ℝ)..V, (1 + u ^ 2) ^ (-(3 / 2 : ℝ) / 2)) +
          √Real.pi * l * ∫ u in (0 : ℝ)..V, u ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_add ((hw.intervalIntegrable 0 V).const_mul a) (hsq.const_mul (√Real.pi * l)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ a * 3 + √Real.pi * l * (2 * √V) := by
        have h3 := integral_w34_le hV
        have hr : ∫ u in (0 : ℝ)..V, u ^ (-(1 / 2 : ℝ)) = 2 * √V := by
          rw [integral_rpow (Or.inl (by norm_num))]
          rw [Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
          norm_num
          ring
        rw [hr]
        have := mul_le_mul_of_nonneg_left h3 ha
        linarith
    _ = 3 * a + 2 * √Real.pi * √V * l := by ring

/-! ## The `q`-th term -/

/-- The integrand of `Xvar_formula`, bounded on the core (squarefree `q`). -/
lemma integrand_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) {q : ℕ} [NeZero q] (hsq : Squarefree q) (hqQ : q ≤ Qn N) {β : ℝ}
    (hβ : |β| ≤ Farey.delta (Qn N) q) :
    ‖((starRingEnd ℂ) (Farey.Yb N β))⁻¹ *
        (((ArithmeticFunction.moebius q : ℤ) : ℂ) *
            (fchi (1 : DirichletCharacter ℂ q) (Farey.Yb N β) - (Farey.Yb N β)⁻¹) +
          ThetaSigma q (Farey.Yb N β))‖ ≤
      ‖Farey.Yb N β‖⁻¹ * (ThetaQ N + h1fun N + (q : ℝ) * (ell N + cTheta * Real.log (Qn N : ℝ))) +
        ‖Farey.Yb N β‖ ^ (-(3 / 2 : ℝ)) *
          (a1n Cert.Box.n0Zeta + √(Real.pi / 2) * (1 + 2 * Real.pi * |β| / nu N) * l1fun (Ucore N)) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hlam := S1 hN
  have hlamp : 0 < lam * N := by linarith
  have hQ := S2 hN
  have hν := nu_pos_of hlamp
  obtain ⟨-, -, harg⟩ := core_facts hN hq1 hβ
  set Y := Farey.Yb N β with hYdef
  have hYre : Y.re = nu N := Farey.Yb_re N β
  have hYp : 0 < ‖Y‖ := norm_pos_iff.2 (Farey.Yb_ne_zero hlamp β)
  have hF := norm_Fchi0_le_core hGRH hD1 hD2 hN hqQ hβ
  rw [← hYdef] at hF
  have hT := norm_ThetaSigma_le (by linarith : 1 ≤ lam * N) hsq hYre
  have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq, Int.cast_one]
  -- `Θ^Σ` with `log q ≤ log Q`
  have hlq : Real.log q ≤ Real.log (Qn N : ℝ) :=
    Real.log_le_log (by exact_mod_cast hq1) (by exact_mod_cast hqQ)
  have hT' : ‖ThetaSigma q Y‖ ≤ (q : ℝ) * (ell N + cTheta * Real.log (Qn N : ℝ)) := by
    refine hT.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have := mul_le_mul_of_nonneg_left hlq cTheta_nonneg
    linarith
  -- the zero majorant
  have hu : uOf N β = 2 * Real.pi * |β| / nu N := uOf_eq_div_nu N β
  have hθ : |arg Y| = Real.arctan (uOf N β) := abs_arg_Yb hlamp β
  have hu0 := uOf_nonneg hlamp β
  have huU : uOf N β ≤ Ucore N := by
    rw [hθ] at harg; exact Real.arctan_strictMono.le_iff_le.1 harg
  have hZ : ZplusZeta |arg Y| ≤
      a1n Cert.Box.n0Zeta + √(Real.pi / 2) * (1 + 2 * Real.pi * |β| / nu N) * l1fun (Ucore N) := by
    rw [hθ]
    refine (A6a_zeta hu0).trans ?_
    rw [← hu]
    have hl : l1fun (uOf N β) ≤ l1fun (Ucore N) := by
      unfold l1fun
      have hn1 : 0 ≤ n1 := by unfold Cert.Sharp.n1; have := Real.pi_pos; positivity
      have he := Real.exp_pos 1
      have := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith : Real.exp 1 + 1 + uOf N β ≤
        Real.exp 1 + 1 + Ucore N)) hn1
      linarith
    have hc : 0 ≤ √(Real.pi / 2) * (1 + uOf N β) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    have := mul_le_mul_of_nonneg_left hl hc
    unfold l1fun at this ⊢
    linarith
  have hpw : ‖Y‖⁻¹ * ‖Y‖ ^ (-(1 / 2 : ℝ)) = ‖Y‖ ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hYp]; norm_num
  have hinv0 : 0 ≤ ‖Y‖⁻¹ := inv_nonneg.2 hYp.le
  rw [norm_mul, norm_inv, Complex.norm_conj]
  have hsum : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) * (fchi (1 : DirichletCharacter ℂ q) Y - Y⁻¹) +
      ThetaSigma q Y‖ ≤ ThetaQ N + ‖Y‖ ^ (-(1 / 2 : ℝ)) * ZplusZeta |arg Y| + h1fun N +
        (q : ℝ) * (ell N + cTheta * Real.log (Qn N : ℝ)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hmu, one_mul]
    linarith
  have hZp : ‖Y‖ ^ (-(3 / 2 : ℝ)) * ZplusZeta |arg Y| ≤ ‖Y‖ ^ (-(3 / 2 : ℝ)) *
      (a1n Cert.Box.n0Zeta + √(Real.pi / 2) * (1 + 2 * Real.pi * |β| / nu N) * l1fun (Ucore N)) :=
    mul_le_mul_of_nonneg_left hZ (Real.rpow_nonneg hYp.le _)
  calc ‖Y‖⁻¹ * ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) * (fchi (1 : DirichletCharacter ℂ q) Y - Y⁻¹) +
        ThetaSigma q Y‖
      ≤ ‖Y‖⁻¹ * (ThetaQ N + ‖Y‖ ^ (-(1 / 2 : ℝ)) * ZplusZeta |arg Y| + h1fun N +
          (q : ℝ) * (ell N + cTheta * Real.log (Qn N : ℝ))) := mul_le_mul_of_nonneg_left hsum hinv0
    _ = ‖Y‖⁻¹ * (ThetaQ N + h1fun N + (q : ℝ) * (ell N + cTheta * Real.log (Qn N : ℝ))) +
          (‖Y‖⁻¹ * ‖Y‖ ^ (-(1 / 2 : ℝ))) * ZplusZeta |arg Y| := by ring
    _ ≤ _ := by rw [hpw]; linarith

lemma a1z_nonneg : 0 ≤ a1n Cert.Box.n0Zeta := by
  have h : (0 : ℝ) ≤ Cert.Box.n0Zeta := by unfold Cert.Box.n0Zeta; norm_num
  have hlep : 0 ≤ Cert.Sharp.lep := by
    unfold Cert.Sharp.lep
    have h1 := Real.add_one_le_exp 1
    have h2 : 0 ≤ 2 / Real.pi := by have := Real.pi_pos; positivity
    exact Real.log_nonneg (by linarith)
  unfold Cert.Sharp.a1n Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Sharp.n1
  positivity

lemma l1fun_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ l1fun u := by
  have he := Real.exp_pos 1
  have hn1 : 0 ≤ n1 := by unfold Cert.Sharp.n1; have := Real.pi_pos; positivity
  have h : (0 : ℝ) ≤ Cert.Box.n0Zeta := by unfold Cert.Box.n0Zeta; norm_num
  have hl : 0 ≤ Real.log (Real.exp 1 + 1 + u) := Real.log_nonneg (by linarith)
  unfold l1fun
  have := mul_nonneg hn1 hl
  have := div_nonneg h he.le
  linarith

/-- `2πδ_q/ν = U^c/q`. -/
lemma two_pi_delta_div_nu {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) :
    2 * Real.pi * Farey.delta (Qn N) q / nu N = Ucore N / q := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hd : Farey.delta (Qn N) q = 1 / (2 * (q : ℝ) * Qn N) := rfl
  have hq0 : (q : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
                               linarith
  have hQ0 : (Qn N : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ Qn N := by exact_mod_cast hQ
                                  linarith
  have hlN : lam * N ≠ 0 := hlamp.ne'
  rw [hd]; unfold Ucore nu; field_simp

/-- **The `q`-th term of `Xvar_formula`** (proof of Lemma `lem:P4a`(2)), `1 ≤ q ≤ Q`:
`|μ(q)/φ(q) ∫_{|β|≤δ_q} …| ≤ μ²(q)/φ(q) (A₁ + A₂q + A₃q^{−1/2})` with
`A₁ = (1/π)arsinh(U^c)(Θ⁺_Q + 𝔥_1) + ((λN)^{1/2}/π)3𝔞_1`, `A₂ = (1/π)arsinh(U^c)(ℓ_λ + c_Θ log Q)`,
`A₃ = ((λN)^{1/2}/π)2√π(U^c)^{1/2}𝔩_1(U^c)` (GRH, D1, D2). -/
theorem term_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
        ∫ β in (-Farey.delta (Qn N) q)..(Farey.delta (Qn N) q), ((starRingEnd ℂ) (Farey.Yb N β))⁻¹ *
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) *
              (fchi (1 : DirichletCharacter ℂ q) (Farey.Yb N β) - (Farey.Yb N β)⁻¹) +
            ThetaSigma q (Farey.Yb N β))‖ ≤
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) *
        ((1 / Real.pi * Real.arsinh (Ucore N) * (ThetaQ N + h1fun N) +
            √(lam * N) / Real.pi * (3 * a1n Cert.Box.n0Zeta)) +
          1 / Real.pi * Real.arsinh (Ucore N) * (ell N + cTheta * Real.log (Qn N : ℝ)) * (q : ℝ) +
          √(lam * N) / Real.pi * (2 * √Real.pi * √(Ucore N) * l1fun (Ucore N)) / √(q : ℝ)) := by
  haveI : NeZero q := ⟨by omega⟩
  by_cases hsq : Squarefree q
  swap
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]; simp
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hν := nu_pos_of hlamp
  have hpi := Real.pi_pos
  have hU := Ucore_pos hN
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq, Int.cast_one]
  have hmu2 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
    rw [← sq_abs, ← Int.cast_abs, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq, Int.cast_one, one_pow]
  set δ := Farey.delta (Qn N) q with hδ
  have hδ0 : 0 < δ := Farey.delta_pos (by omega) hq1
  set a := a1n Cert.Box.n0Zeta with ha
  have ha0 : 0 ≤ a := a1z_nonneg
  set Lc := l1fun (Ucore N) with hLc
  have hLc0 : 0 ≤ Lc := l1fun_nonneg hU.le
  set K := ThetaQ N + h1fun N + (q : ℝ) * (ell N + cTheta * Real.log (Qn N : ℝ)) with hK
  have hK0 : 0 ≤ K := by
    have := ThetaQ_nonneg hN
    have := h1fun_nonneg N
    have he := ell_pos hN
    have hl : 0 ≤ Real.log (Qn N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Qn N))
    have := mul_nonneg cTheta_nonneg hl
    have : 0 ≤ (q : ℝ) * (ell N + cTheta * Real.log (Qn N : ℝ)) := by positivity
    rw [hK]; linarith
  set Ψ : ℝ → ℝ := fun u => a + √(Real.pi / 2) * (1 + u) * Lc with hΨ
  have hYn0 : ∀ β, 0 < ‖Farey.Yb N β‖ := fun β => norm_pos_iff.2 (Farey.Yb_ne_zero hlamp β)
  have hcY := continuous_normYb N
  have hc1 : Continuous fun β : ℝ => ‖Farey.Yb N β‖⁻¹ := hcY.inv₀ fun β => (hYn0 β).ne'
  have hc2 : Continuous fun β : ℝ => ‖Farey.Yb N β‖ ^ (-(3 / 2 : ℝ)) :=
    hcY.rpow_const fun β => Or.inl (hYn0 β).ne'
  have hcΨ : Continuous fun β : ℝ => Ψ (2 * Real.pi * |β| / nu N) := by simp only [hΨ]; fun_prop
  set g : ℝ → ℝ := fun β => ‖Farey.Yb N β‖⁻¹ * K + ‖Farey.Yb N β‖ ^ (-(3 / 2 : ℝ)) * Ψ (2 * Real.pi * |β| / nu N)
    with hg
  have hcg : Continuous g := (hc1.mul continuous_const).add (hc2.mul hcΨ)
  -- `‖∫‖ ≤ ∫ g`
  have hI : ‖∫ β in (-δ)..δ, ((starRingEnd ℂ) (Farey.Yb N β))⁻¹ *
      (((ArithmeticFunction.moebius q : ℤ) : ℂ) * (fchi (1 : DirichletCharacter ℂ q) (Farey.Yb N β) -
        (Farey.Yb N β)⁻¹) + ThetaSigma q (Farey.Yb N β))‖ ≤ ∫ β in (-δ)..δ, g β := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun β hβ => ?_)
      (hcg.intervalIntegrable _ _)
    have hβ' : |β| ≤ δ := abs_le.2 ⟨hβ.1.le, hβ.2⟩
    exact integrand_le hGRH hD1 hD2 hN hsq hqQ hβ'
  -- the two integrals
  have hsplit : ∫ β in (-δ)..δ, g β = (∫ β in (-δ)..δ, ‖Farey.Yb N β‖⁻¹) * K +
      ∫ β in (-δ)..δ, ‖Farey.Yb N β‖ ^ (-(3 / 2 : ℝ)) * Ψ (2 * Real.pi * |β| / nu N) := by
    have i1 : IntervalIntegrable (fun β => ‖Farey.Yb N β‖⁻¹ * K) volume (-δ) δ :=
      (hc1.mul continuous_const).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun β => ‖Farey.Yb N β‖ ^ (-(3 / 2 : ℝ)) * Ψ (2 * Real.pi * |β| / nu N))
      volume (-δ) δ := (hc2.mul hcΨ).intervalIntegrable _ _
    show ∫ β in (-δ)..δ, (‖Farey.Yb N β‖⁻¹ * K +
      ‖Farey.Yb N β‖ ^ (-(3 / 2 : ℝ)) * Ψ (2 * Real.pi * |β| / nu N)) = _
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_mul_const]
  have hUq : 2 * Real.pi * δ / nu N ≤ Ucore N := by
    rw [hδ, two_pi_delta_div_nu hN hq1]; exact div_le_self hU.le hq
  have hI1 : ∫ β in (-δ)..δ, ‖Farey.Yb N β‖⁻¹ ≤ 1 / Real.pi * Real.arsinh (Ucore N) := by
    rw [Farey.integral_core_normYb_inv hlamp hδ0.le]
    exact mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.2 hUq) (by positivity)
  have hI2 : ∫ β in (-δ)..δ, ‖Farey.Yb N β‖ ^ (-(3 / 2 : ℝ)) * Ψ (2 * Real.pi * |β| / nu N) ≤
      √(lam * N) / Real.pi * (3 * a + 2 * √Real.pi * (√(Ucore N) / √(q : ℝ)) * Lc) := by
    have hΨi : IntervalIntegrable Ψ volume 0 (2 * Real.pi * δ / nu N) :=
      (by simp only [hΨ]; fun_prop : Continuous Ψ).intervalIntegrable _ _
    rw [Farey.lemmaA3 hlamp (s := 3 / 2) hδ0.le hΨi]
    have hν2 : nu N ^ (1 - (3 / 2 : ℝ)) = √(lam * N) := by
      have e1 : nu N = (lam * N)⁻¹ := by unfold nu; rw [one_div]
      rw [e1, show (1 : ℝ) - 3 / 2 = -(1 / 2) by norm_num, Real.rpow_neg (inv_nonneg.2 hlamp.le),
        Real.inv_rpow hlamp.le, inv_inv, Real.sqrt_eq_rpow]
    rw [hν2]
    have hV0 : 0 ≤ 2 * Real.pi * δ / nu N := by positivity
    have hin := inner_integral_XZ_le hV0 ha0 hLc0
    have hsV : √(2 * Real.pi * δ / nu N) = √(Ucore N) / √(q : ℝ) := by
      rw [hδ, two_pi_delta_div_nu hN hq1, Real.sqrt_div' _ (by linarith)]
    rw [hsV] at hin
    exact mul_le_mul_of_nonneg_left hin (by positivity)
  have hint : ∫ β in (-δ)..δ, g β ≤
      (1 / Real.pi * Real.arsinh (Ucore N) * (ThetaQ N + h1fun N) + √(lam * N) / Real.pi * (3 * a)) +
        1 / Real.pi * Real.arsinh (Ucore N) * (ell N + cTheta * Real.log (Qn N : ℝ)) * (q : ℝ) +
        √(lam * N) / Real.pi * (2 * √Real.pi * √(Ucore N) * Lc) / √(q : ℝ) := by
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right hI1 hK0
    calc (∫ β in (-δ)..δ, ‖Farey.Yb N β‖⁻¹) * K +
          ∫ β in (-δ)..δ, ‖Farey.Yb N β‖ ^ (-(3 / 2 : ℝ)) * Ψ (2 * Real.pi * |β| / nu N)
        ≤ 1 / Real.pi * Real.arsinh (Ucore N) * K +
            √(lam * N) / Real.pi * (3 * a + 2 * √Real.pi * (√(Ucore N) / √(q : ℝ)) * Lc) := add_le_add h1 hI2
      _ = _ := by rw [hK]; ring
  rw [norm_mul, norm_div, hmu, Complex.norm_natCast, hmu2]
  have hφi : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (hI.trans hint) hφi

/-- **Lemma `lem:P4a`(2)**: `|𝒳| ≤ 𝒳_Z⁺ + 𝒳_h⁺ + 𝒳_Θ⁺` for `N ≥ N_*` (GRH, D1, D2). -/
theorem P4a2 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ} (hN : Nst ≤ N) :
    ‖Xvar N‖ ≤ XZplus N + Xhplus N + XThplus N := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hpi := Real.pi_pos
  have hU := Ucore_pos hN
  have hQ1 : (1 : ℝ) ≤ Qn N := by exact_mod_cast (by omega : 1 ≤ Qn N)
  have hQ0 : (0 : ℝ) < Qn N := by linarith
  set A1 := 1 / Real.pi * Real.arsinh (Ucore N) * (ThetaQ N + h1fun N) +
    √(lam * N) / Real.pi * (3 * a1n Cert.Box.n0Zeta) with hA1
  set A2 := 1 / Real.pi * Real.arsinh (Ucore N) * (ell N + cTheta * Real.log (Qn N : ℝ)) with hA2
  set A3 := √(lam * N) / Real.pi * (2 * √Real.pi * √(Ucore N) * l1fun (Ucore N)) with hA3
  have hash : 0 ≤ Real.arsinh (Ucore N) := Real.arsinh_nonneg_iff.2 hU.le
  have hlQ : 0 ≤ Real.log (Qn N : ℝ) := Real.log_nonneg hQ1
  have hA1n : 0 ≤ A1 := by
    have := ThetaQ_nonneg hN; have := h1fun_nonneg N; have := a1z_nonneg
    rw [hA1]; positivity
  have hA2n : 0 ≤ A2 := by
    have he := ell_pos hN; have := mul_nonneg cTheta_nonneg hlQ
    rw [hA2]; have : 0 ≤ ell N + cTheta * Real.log (Qn N : ℝ) := by linarith
    positivity
  have hA3n : 0 ≤ A3 := by
    have := l1fun_nonneg hU.le
    rw [hA3]; positivity
  rw [Xvar_formula hN]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ q ∈ Finset.Icc 1 (Qn N), ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
        ∫ β in (-Farey.delta (Qn N) q)..(Farey.delta (Qn N) q), ((starRingEnd ℂ) (Farey.Yb N β))⁻¹ *
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) *
              (fchi (1 : DirichletCharacter ℂ q) (Farey.Yb N β) - (Farey.Yb N β)⁻¹) +
            ThetaSigma q (Farey.Yb N β))‖
      ≤ ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) *
          (A1 + A2 * (q : ℝ) + A3 / √(q : ℝ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
        have hqQ : q ≤ Qn N := (Finset.mem_Icc.1 hq).2
        exact term_le hGRH hD1 hD2 hN hq1 hqQ
    _ = A1 * ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) +
          A2 * ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
            ((q : ℝ) / (Nat.totient q : ℝ)) +
          A3 * ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 /
            ((Nat.totient q : ℝ) * Real.sqrt q) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
        have hφ : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (by omega)).ne'
        have hs : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < q))).ne'
        field_simp
    _ ≤ A1 * (c8b * (1 + Real.log (Qn N : ℝ))) + A2 * (c8b * (Qn N : ℝ)) + A3 * chalf := by
        have h1 := sum_mu_sq_div_totient_le hN
        have h2 := A4b_q_div_totient (x := (Qn N : ℝ)) (Nat.cast_nonneg _)
        rw [Nat.floor_natCast] at h2
        have h3 := A4c_partial (Qn N)
        have := mul_le_mul_of_nonneg_left h1 hA1n
        have := mul_le_mul_of_nonneg_left h2 hA2n
        have := mul_le_mul_of_nonneg_left h3 hA3n
        linarith
    _ = XZplus N + Xhplus N + XThplus N := by
        have hsU : √(Ucore N) = √Real.pi * √(lam * N) / √(Qn N : ℝ) := by
          have e : Ucore N = Real.pi * (lam * N) / (Qn N : ℝ) := by unfold Ucore; ring
          rw [e, Real.sqrt_div' _ hQ0.le, Real.sqrt_mul hpi.le]
        have hA3' : A3 = 2 * (lam * N) / √(Qn N : ℝ) * l1fun (Ucore N) := by
          have hsQ : 0 < √(Qn N : ℝ) := Real.sqrt_pos.2 hQ0
          calc A3 = 2 * (√Real.pi) ^ 2 / Real.pi * (√(lam * N)) ^ 2 / √(Qn N : ℝ) * l1fun (Ucore N) := by
                rw [hA3, hsU]; ring
            _ = 2 * (lam * N) / √(Qn N : ℝ) * l1fun (Ucore N) := by
                rw [Real.sq_sqrt hpi.le, Real.sq_sqrt hlamp.le]; field_simp
        rw [hA3', hA1, hA2]
        unfold XZplus Xhplus XThplus ThetaQ
        ring

end

end Goldbach.Analytic.LowOrder
