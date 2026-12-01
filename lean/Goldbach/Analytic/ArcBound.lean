/-
Faz 5 M5d (plan.md "M5p"). Paper §7: Lemma 7.1 (`lem:P3e`, "Bound on an arc", P3e*), the reduction
`(eq:supE)`, and the consequence of Lemma 7.6 `sup_𝕋 |E| ≤ 𝖲⁺(N)`.

Canonical definitions are used and not redefined: `f = fGen`, `Θ_{q,a} = ThetaQA`, `Θ^abs_q = ThetaAbs`
(ThetaBound, M5c); `Q = Qn`, `ν = nu`, `ℓ_λ = ell`, `u^a_q = ua`, `y_q = yq`, `Θ^+_q = ThetaPlus`, `H*_q = Hstar`,
`Λ*_low = LamLow`, `𝖲⁺ = Splus` (LowOrder, M5b); `τ`, `g(q)` (GaussSums); `f_χ`, `R₀`, `J`, the zero sum, `ℛ`, `𝒥`,
`Ẑ` (M3/M4); `𝔐 = Farey.Mfun`, `E = Efun`, `Y(β) = Farey.Yb` (MajorArcs, this round); `𝔰^♯(N) = Estar.sN Ifin N`,
`σ_S^♯ = Estar.sigSN`; `κ = Box.kapU`, `λ = Box.lamU`, `c̄ = Box.cbarU` in Lemma U♮ (bridged by `Box.kapU_eq`,
`Box.lamU_eq`, `Box.cbarU_eq`). New definition: `F_χ̄(Y) := f_χ̄(Y) − 1_{χ=χ₀}Y⁻¹` (`Fbar`, paper proof of 7.1).

Hypotheses of the main statements: `GRHHyp`, `D1_used`, `D2_BW` and `N ≥ N_*` ((S1)–(S3)); no `D1_BMOR`, no
`L11_statement` (the explicit formula and `ℛ` bound enter through `explicit_formula_certified`,
`norm_R0_le_Rcal_certified`).

Results:
* `norm_Fchi_le`: on the arc, `|F_χ̄(Y)| ≤ |S_χ̄(Y)| + H*_q` (paper proof of 7.1, second paragraph).
* `E_arc_decomp`: `E(a/q + β) = φ(q)⁻¹∑_χ χ̄(a)τ(χ)F_χ̄(Y) + Θ_{q,a}(Y) + 1_gap μ(q)/(φ(q)Y)`.
* `lemma71` (**Lemma 7.1**): `0 ≤ u ≤ u^a_q` and
  `|E(α)| ≤ √q (λN)^{1/2}(1+u²)^{−1/4} Ẑ_q(arctan u) + Λ*_low(q)`.
* `S3_lower` (`κ₋√N < Q`), `ua_le_cbar_div_t` (`u^a_q ≤ c̄/t`, `t = q/(κ√N)`), `main_term_eq`
  (`√q(λN)^{1/2} = N^{3/4}(tκλ)^{1/2}`, `tκ√N = q`).
* `supE_witness` (**(eq:supE)**, pointwise form): every `α` has `(t,u) ∈ 𝓡̄_N` and `1 ≤ q ≤ Q` with
  `|E(α)| ≤ N^{3/4}Ḡ_N(t,u) + Λ*_low(q)`; this gives `(eq:supE)` for every upper bound of `Ḡ_N` on `𝓡̄_N`.
* `Splus_eq_sN` (`𝖲⁺(N) = N^{3/4} log N · 𝔰^♯(N)`, every `N ≥ N_*`), `supE_le_Splus`, `supE_le_Splus_circle`,
  `supE_le_sN` (**Lemma 7.6, consequence**: `sup_𝕋 |E| ≤ 𝖲⁺(N)`).
-/
import Goldbach.Analytic.MajorArcs
import Goldbach.Analytic.ZeroSumsConj
import Goldbach.Analytic.Certified
import Goldbach.Cert.Close2d

open Complex

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Cert.Estar Goldbach.Analytic DirichletCharacter
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt

/-! ## `Y(β)`: modulus and argument -/

/-- `u = 2πλN|β|` (paper §2). -/
def uOf (N β : ℝ) : ℝ := 2 * Real.pi * lam * N * |β|

lemma uOf_nonneg {N : ℝ} (hN : 0 < lam * N) (β : ℝ) : 0 ≤ uOf N β := by
  unfold uOf
  have : 0 ≤ lam * N := hN.le
  have : 0 ≤ |β| := abs_nonneg β
  have := Real.pi_pos
  have h : 2 * Real.pi * lam * N * |β| = 2 * Real.pi * (lam * N) * |β| := by ring
  rw [h]; positivity

lemma nu_mul (N : ℝ) (hN : 0 < lam * N) : nu N * (lam * N) = 1 := by
  unfold nu; rw [one_div, inv_mul_cancel₀ hN.ne']

/-- `|Y| = ν√(1+u²)` (paper §2). -/
theorem norm_Yb {N : ℝ} (hN : 0 < lam * N) (β : ℝ) :
    ‖Farey.Yb N β‖ = nu N * √(1 + uOf N β ^ 2) := by
  have hν := nu_pos_of hN
  rw [Complex.norm_def, Complex.normSq_apply, Farey.Yb_re, Farey.Yb_im]
  rw [show nu N * √(1 + uOf N β ^ 2) = √(nu N ^ 2 * (1 + uOf N β ^ 2)) by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hν.le]]
  congr 1
  have hu : nu N * uOf N β = 2 * Real.pi * |β| := by
    unfold uOf
    have := nu_mul N hN
    calc nu N * (2 * Real.pi * lam * N * |β|) = (nu N * (lam * N)) * (2 * Real.pi * |β|) := by ring
      _ = _ := by rw [this, one_mul]
  have h2 : nu N ^ 2 * (1 + uOf N β ^ 2) = nu N ^ 2 + (nu N * uOf N β) ^ 2 := by ring
  rw [h2, hu, mul_pow, sq_abs]
  ring

/-- `|arg Y| = arctan u` (paper §2). -/
theorem abs_arg_Yb {N : ℝ} (hN : 0 < lam * N) (β : ℝ) : |arg (Farey.Yb N β)| = Real.arctan (uOf N β) := by
  have hν := nu_pos_of hN
  have hre : 0 < (Farey.Yb N β).re := by rw [Farey.Yb_re]; exact hν
  have hθ : |arg (Farey.Yb N β)| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  rw [abs_lt] at hθ
  have htan := Complex.tan_arg (Farey.Yb N β)
  rw [Farey.Yb_re, Farey.Yb_im] at htan
  have harg : arg (Farey.Yb N β) = Real.arctan (-(2 * Real.pi * β) / nu N) := by
    rw [← htan, Real.arctan_tan hθ.1 hθ.2]
  have hv : |(-(2 * Real.pi * β) / nu N)| = uOf N β := by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hν]
    unfold uOf nu; field_simp
  rw [harg, ← hv]
  set v := -(2 * Real.pi * β) / nu N
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg]
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone h
  · rw [abs_of_neg h, abs_of_neg, Real.arctan_neg]
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono h

/-- `|Y|^{−1/2} = (λN)^{1/2}(1+u²)^{−1/4}`. -/
theorem norm_Yb_rpow {N : ℝ} (hN : 0 < lam * N) (β : ℝ) :
    ‖Farey.Yb N β‖ ^ (-(1 / 2 : ℝ)) = √(lam * N) * (1 + uOf N β ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have hν := nu_pos_of hN
  have h1 : (0 : ℝ) < 1 + uOf N β ^ 2 := by positivity
  rw [norm_Yb hN, Real.mul_rpow hν.le (Real.sqrt_nonneg _)]
  congr 1
  · have : nu N = (lam * N)⁻¹ := by unfold nu; ring
    rw [this, Real.inv_rpow hN.le, Real.rpow_neg hN.le, inv_inv, Real.sqrt_eq_rpow]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h1.le]
    norm_num

/-! ## Standing facts on an arc -/

/-- On the arc `|β| ≤ 1/(q(Q+1))`: `u ≤ u^a_q`. -/
theorem uOf_le_ua {N : ℝ} (hN : 0 < lam * N) {q : ℕ} (hq : 1 ≤ q) {β : ℝ}
    (hβ : |β| ≤ 1 / ((q : ℝ) * ((Qn N : ℝ) + 1))) : uOf N β ≤ ua N q := by
  unfold uOf ua
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ : (0 : ℝ) < (Qn N : ℝ) + 1 := by positivity
  have hc : 0 ≤ 2 * Real.pi * lam * N := by
    have := Real.pi_pos
    have h : 2 * Real.pi * lam * N = 2 * Real.pi * (lam * N) := by ring
    rw [h]; positivity
  calc 2 * Real.pi * lam * N * |β| ≤ 2 * Real.pi * lam * N * (1 / ((q : ℝ) * ((Qn N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hβ hc
    _ = _ := by field_simp

lemma ua_nonneg {N : ℝ} (hN : 0 < lam * N) (q : ℕ) : 0 ≤ ua N q := by
  unfold ua
  have := Real.pi_pos
  have h : 2 * Real.pi * lam * N = 2 * Real.pi * (lam * N) := by ring
  rw [h]; positivity

/-- On the arc: `ν ≤ |Y| ≤ y_q < 4 ≤ λN` (paper proof of 7.1), giving `|Y| ≤ y_q` and `|log |Y|| ≤ ℓ_λ`. -/
theorem arc_norm_facts {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq : 1 ≤ q) {β : ℝ}
    (hβ : |β| ≤ 1 / ((q : ℝ) * ((Qn N : ℝ) + 1))) :
    ‖Farey.Yb N β‖ ≤ yq N q ∧ |Real.log ‖Farey.Yb N β‖| ≤ ell N := by
  have hlam := S1 hN
  have hlamp : 0 < lam * N := by linarith
  have hν := nu_pos_of hlamp
  have hu0 := uOf_nonneg hlamp β
  have hu := uOf_le_ua hlamp hq hβ
  have hua0 := ua_nonneg hlamp q
  have hY : ‖Farey.Yb N β‖ ≤ yq N q := by
    rw [norm_Yb hlamp]; unfold yq
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hν.le
    nlinarith
  refine ⟨hY, ?_⟩
  have hY0 := Farey.nu_le_norm_Yb hlamp β
  -- `y_q ≤ ν(1 + u^a_q) = ν + 2π/(q(Q+1)) < 4`
  have hyq : yq N q ≤ nu N * (1 + ua N q) := by
    unfold yq
    refine mul_le_mul_of_nonneg_left ?_ hν.le
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hνua : nu N * ua N q = 2 * Real.pi / ((q : ℝ) * ((Qn N : ℝ) + 1)) := by
    unfold ua
    have := nu_mul N hlamp
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    have hQ : (0 : ℝ) < (Qn N : ℝ) + 1 := by positivity
    calc nu N * (2 * Real.pi * lam * N / ((q : ℝ) * ((Qn N : ℝ) + 1)))
        = (nu N * (lam * N)) * (2 * Real.pi / ((q : ℝ) * ((Qn N : ℝ) + 1))) := by ring
      _ = _ := by rw [this, one_mul]
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ2 : (2 : ℝ) ≤ Qn N := by exact_mod_cast S2 hN
  have h3 : (3 : ℝ) ≤ (q : ℝ) * ((Qn N : ℝ) + 1) := by nlinarith
  have h2pi : 2 * Real.pi / ((q : ℝ) * ((Qn N : ℝ) + 1)) ≤ 2 * Real.pi / 3 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) h3
  have hν4 : nu N ≤ 1 / 4 := by
    unfold nu; rw [div_le_div_iff₀ hlamp (by norm_num)]; linarith
  have hpi := Real.pi_lt_d2
  have hY4 : ‖Farey.Yb N β‖ ≤ 4 := by nlinarith
  have hYp : 0 < ‖Farey.Yb N β‖ := lt_of_lt_of_le hν hY0
  rw [abs_le]
  constructor
  · have : Real.log (nu N) ≤ Real.log ‖Farey.Yb N β‖ := Real.log_le_log hν hY0
    have e : Real.log (nu N) = -ell N := by unfold nu ell; rw [one_div, Real.log_inv]
    linarith
  · calc Real.log ‖Farey.Yb N β‖ ≤ Real.log (lam * N) := Real.log_le_log hYp (by linarith)
      _ = ell N := rfl

/-- `H*_q ≥ 0`. -/
theorem Hstar_nonneg {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq : 1 ≤ q) : 0 ≤ Hstar N q := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  haveI : NeZero q := ⟨by omega⟩
  have hR : 0 ≤ Rcal (q : ℝ) := by
    unfold Rcal
    have h1 : (1 : ℝ) ≤ f1 := le_max_left _ _
    have h2 : 0 ≤ Zhat (q : ℝ) 0 :=
      le_max_of_le_right (Zplusq_nonneg (by rw [abs_zero]; positivity))
    have h3 : 0 ≤ Jcal (q : ℝ) cL11 0 := Jcal_nonneg cL11_nonneg 0
    linarith
  have hI : 0 ≤ (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) := by
    split_ifs
    · have := ell_pos hN
      have : 0 ≤ Real.arctan (ua N q) := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (ua_nonneg hlamp q)
      linarith
    · exact le_rfl
  have hJ : 0 ≤ √(yq N q) * Jcal q cL11 (Real.arctan (ua N q)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Jcal_nonneg cL11_nonneg _)
  have hT : 0 ≤ ThetaPlus N q := by
    unfold ThetaPlus
    have h1 : (0 : ℝ) ≤ (ω q : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    have h3 := cTheta_nonneg
    have := ell_pos hN
    have : 0 ≤ min (ω q : ℝ) (cTheta * Real.log q) := le_min h1 (mul_nonneg h3 h2)
    nlinarith
  unfold Hstar
  linarith

/-! ## `|F_χ̄| ≤ |S_χ̄| + H*_q` -/

/-- `F_χ̄(Y) = f_χ̄(Y) − 1_{χ=χ₀}Y⁻¹` (paper proof of Lemma 7.1). -/
def Fbar {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (Y : ℂ) : ℂ :=
  fchi χ⁻¹ Y - (if χ = 1 then Y⁻¹ else 0)

/-- Every character mod `q ≤ 2` is trivial. -/
theorem eq_one_of_le_two {q : ℕ} [NeZero q] (hq : q ≤ 2) (χ : DirichletCharacter ℂ q) : χ = 1 := by
  have hcard : Fintype.card (ZMod q)ˣ = 1 := by
    rw [ZMod.card_units_eq_totient]
    have hq0 : q ≠ 0 := NeZero.ne q
    interval_cases q <;> simp_all
  haveI : Subsingleton (ZMod q)ˣ := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  refine MulChar.ext fun a => ?_
  rw [Subsingleton.elim a 1]
  simp

/-- **Lemma 7.1, second paragraph**: on an arc point (`1 ≤ q ≤ Q`, `|β| ≤ 1/(q(Q+1))`, `N ≥ N_*`),
`|F_χ̄(Y)| ≤ |S_χ̄(Y)| + H*_q`, `S_χ̄(Y) = ∑_{ρ ∈ 𝒵((χ̄)*)} Γ(ρ)Y^{−ρ}` (GRH, (D1), (D2)). -/
theorem norm_Fchi_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {β : ℝ}
    (hβ : |β| ≤ 1 / ((q : ℝ) * ((Qn N : ℝ) + 1))) :
    ‖Fbar χ (Farey.Yb N β)‖ ≤ ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter (Farey.Yb N β) ρ‖ + Hstar N q := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hlam := S1 hN
  have hlamp : 0 < lam * N := by linarith
  set Y := Farey.Yb N β with hYdef
  have hYre : Y.re = nu N := Farey.Yb_re N β
  have hYpos : 0 < Y.re := by rw [hYre]; exact nu_pos_of hlamp
  set ψ := (χ⁻¹).primitiveCharacter with hψdef
  have hψ : ψ.IsPrimitive := primitiveCharacter_isPrimitive _
  have hcq : ((χ⁻¹).conductor : ℕ) ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level _)
  have hcqR : (((χ⁻¹).conductor : ℕ) : ℝ) ≤ q := by exact_mod_cast hcq
  obtain ⟨hEF, hJ⟩ := explicit_formula_certified hGRH hD1 hD2 hψ hYpos
  have hR := norm_R0_le_Rcal_certified hGRH hD1 hD2 hψ hcqR hYpos
  have hdiff := P3b_1 hlamp χ⁻¹ hYre
  have hTh := ThetaAbs_le_ThetaPlus (by linarith : 1 ≤ lam * N) (NeZero.ne q)
  have hif : (if (χ⁻¹).conductor = 1 then Y⁻¹ else 0) = (if χ = 1 then Y⁻¹ else 0) := by
    have : ((χ⁻¹).conductor = 1) ↔ (χ = 1) := by rw [← eq_one_iff_conductor_eq_one, inv_eq_one]
    simp only [this]
  rw [hif] at hEF
  set S := ∑' ρ, zeroTerm ψ Y ρ
  have hF : Fbar χ Y = (fchi χ⁻¹ Y - fchi ψ Y) - S + R0 ψ Y + Jfun ψ Y := by
    unfold Fbar; linear_combination hEF
  -- arc facts
  obtain ⟨hYyq, hlog⟩ := arc_norm_facts hN hq1 hβ
  have hu := uOf_le_ua hlamp hq1 hβ
  have harg : |arg Y| = Real.arctan (uOf N β) := abs_arg_Yb hlamp β
  have harg_le : |arg Y| ≤ Real.arctan (ua N q) := by
    rw [harg]; exact Real.arctan_strictMono.monotone hu
  have hargpi : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYpos)
  -- the `R₀` term
  have hR' : ‖R0 ψ Y‖ ≤ Rcal (q : ℝ) + (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) := by
    suffices hs : (ordZero ψ : ℝ) * (|Real.log ‖Y‖| + |arg Y|) ≤
        (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) by linarith
    have hord := ordZero_eq hψ
    have hpos : 0 ≤ |Real.log ‖Y‖| + |arg Y| := by positivity
    split_ifs with h3
    · have h1 : (ordZero ψ : ℝ) ≤ 1 := by
        rw [hord]; split_ifs <;> norm_num
      calc (ordZero ψ : ℝ) * (|Real.log ‖Y‖| + |arg Y|) ≤ 1 * (|Real.log ‖Y‖| + |arg Y|) :=
            mul_le_mul_of_nonneg_right h1 hpos
        _ ≤ ell N + Real.arctan (ua N q) := by rw [one_mul]; linarith
    · have hχ1 : χ = 1 := eq_one_of_le_two (by omega) χ
      have hc1 : (χ⁻¹).conductor = 1 := by rw [← eq_one_iff_conductor_eq_one, inv_eq_one]; exact hχ1
      have h0 : ordZero ψ = 0 := by
        rw [hord, if_neg]; intro h; exact h.1 hc1
      rw [h0]; simp
  -- the `J` term
  have hJ' : ‖Jfun ψ Y‖ ≤ √(yq N q) * Jcal q cL11 (Real.arctan (ua N q)) := by
    refine hJ.trans ?_
    have hJq : Jcal ((χ⁻¹).conductor : ℕ) cL11 |arg Y| ≤ Jcal q cL11 |arg Y| :=
      Jcal_mono_q hcq cL11 (by rw [abs_abs]; exact hargpi)
    have hJt : Jcal q cL11 |arg Y| ≤ Jcal q cL11 (Real.arctan (ua N q)) :=
      Jcal_mono_theta cL11_nonneg (abs_nonneg _) harg_le (Real.arctan_lt_pi_div_two _)
    have hs : ‖Y‖ ^ (1 / 2 : ℝ) ≤ √(yq N q) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hYyq
    have hJ0 : 0 ≤ Jcal ((χ⁻¹).conductor : ℕ) cL11 |arg Y| := Jcal_nonneg cL11_nonneg _
    calc ‖Y‖ ^ (1 / 2 : ℝ) * Jcal ((χ⁻¹).conductor : ℕ) cL11 |arg Y|
        ≤ √(yq N q) * Jcal ((χ⁻¹).conductor : ℕ) cL11 |arg Y| := mul_le_mul_of_nonneg_right hs hJ0
      _ ≤ √(yq N q) * Jcal q cL11 (Real.arctan (ua N q)) :=
          mul_le_mul_of_nonneg_left (hJq.trans hJt) (Real.sqrt_nonneg _)
  rw [hF]
  have htri : ‖(fchi χ⁻¹ Y - fchi ψ Y) - S + R0 ψ Y + Jfun ψ Y‖ ≤
      ‖fchi χ⁻¹ Y - fchi ψ Y‖ + ‖S‖ + ‖R0 ψ Y‖ + ‖Jfun ψ Y‖ := by
    have a1 := norm_add_le ((fchi χ⁻¹ Y - fchi ψ Y) - S + R0 ψ Y) (Jfun ψ Y)
    have a2 := norm_add_le ((fchi χ⁻¹ Y - fchi ψ Y) - S) (R0 ψ Y)
    have a3 := norm_sub_le (fchi χ⁻¹ Y - fchi ψ Y) S
    linarith
  unfold Hstar
  linarith

/-! ## The decomposition of `E` on an arc -/

/-- **Lemma 7.1, first display**: for `x = a/q ∈ Fpt Q` and `a/q + β` in the arc,
`E(a/q + β) = φ(q)⁻¹ ∑_χ χ̄(a) τ(χ) F_χ̄(Y) + Θ_{q,a}(Y) + 1_gap(α) μ(q)/(φ(q)Y)`, `Y = ν − 2πiβ`. -/
theorem E_arc_decomp {N : ℝ} (hN : Nst ≤ N) {x : ℚ} (hx : x ∈ Farey.Fpt (Qn N)) {q a : ℕ} [NeZero q]
    (hq : x.den = q) (ha : x.num = a) {β : ℝ} (h1 : Farey.lo (Qn N) x ≤ β) (h2 : β < Farey.hi (Qn N) x) :
    Efun N ((x : ℝ) + β) =
      (Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * Fbar χ (Farey.Yb N β) +
        ThetaQA q a (Farey.Yb N β) +
        (if |β| ≤ Farey.delta (Qn N) q then 0 else
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * (Farey.Yb N β)⁻¹) := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  subst hq
  have hcop : a.Coprime x.den := by
    have := x.reduced
    rwa [ha, Int.natAbs_natCast] at this
  have hxe : (x : ℝ) = (a : ℝ) / x.den := by
    rw [Rat.cast_def, ha]; push_cast; rfl
  have hφ : (Nat.totient x.den : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 x.den_pos).ne'
  -- `f(a/q + β)` by Lemma 5.1
  have hf := P3a_main hlamp hcop β
  rw [← hxe] at hf
  -- the principal-character part of `f_χ̄`
  have hsum : ∑ χ : DirichletCharacter ℂ x.den, χ⁻¹ (a : ZMod x.den) * tau χ * fchi χ⁻¹ (Farey.Yb N β) =
      ∑ χ : DirichletCharacter ℂ x.den, χ⁻¹ (a : ZMod x.den) * tau χ * Fbar χ (Farey.Yb N β) +
        ((ArithmeticFunction.moebius x.den : ℤ) : ℂ) * (Farey.Yb N β)⁻¹ := by
    have hunit : IsUnit (a : ZMod x.den) := (ZMod.isUnit_iff_coprime a x.den).2 hcop
    have e : ∀ χ : DirichletCharacter ℂ x.den, χ⁻¹ (a : ZMod x.den) * tau χ * fchi χ⁻¹ (Farey.Yb N β) =
        χ⁻¹ (a : ZMod x.den) * tau χ * Fbar χ (Farey.Yb N β) +
          (if χ = 1 then χ⁻¹ (a : ZMod x.den) * tau χ * (Farey.Yb N β)⁻¹ else 0) := by
      intro χ; unfold Fbar; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun χ _ => e χ, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (1 : _)]
    rw [if_pos (Finset.mem_univ _), inv_one, MulChar.one_apply hunit, tau_one, one_mul]
  have hM : Farey.Mfun N ((x : ℝ) + β) =
      if |β| ≤ Farey.delta (Qn N) x.den then
        ((ArithmeticFunction.moebius x.den : ℤ) : ℂ) / (Nat.totient x.den : ℂ) * (Farey.Yb N β)⁻¹ else 0 := by
    have hα : (x : ℝ) + β = x + β + ((0 : ℤ) : ℝ) := by simp
    split_ifs with hc
    · exact Farey.Mfun_core hQ hx hc hα
    · exact Farey.Mfun_gap hQ hx h1 h2 hc hα
  unfold Efun
  rw [hM]
  have hfY : fGen N ((x : ℝ) + β) = (Nat.totient x.den : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ x.den, χ⁻¹ (a : ZMod x.den) * tau χ * fchi χ⁻¹ (Farey.Yb N β) +
        ThetaQA x.den a (Farey.Yb N β) := hf
  rw [hfY, hsum]
  split_ifs
  · field_simp; ring
  · field_simp; ring

/-! ## Lemma 7.1 -/

/-- **Lemma 7.1 (P3e*)**: assume GRH, (D1), (D2) and `N ≥ N_*` ((S)). For `x = a/q ∈ Fpt Q` (`1 ≤ q ≤ Q`,
`a ∈ 𝒜_q`) and `α = a/q + β + k ∈ 𝔐(q,a)`, with `u = 2πλN|β|`: `0 ≤ u ≤ u^a_q` and
`|E(α)| ≤ √q (λN)^{1/2} (1+u²)^{−1/4} Ẑ_q(arctan u) + Λ*_low(q)`. -/
theorem lemma71 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) {x : ℚ} (hx : x ∈ Farey.Fpt (Qn N)) {β : ℝ} (h1 : Farey.lo (Qn N) x ≤ β)
    (h2 : β < Farey.hi (Qn N) x) {k : ℤ} {α : ℝ} (hα : α = x + β + k) :
    0 ≤ uOf N β ∧ uOf N β ≤ ua N x.den ∧
      ‖Efun N α‖ ≤ √(x.den : ℝ) * √(lam * N) * (1 + uOf N β ^ 2) ^ (-(1 / 4 : ℝ)) *
          Zhat (x.den : ℝ) (Real.arctan (uOf N β)) + LamLow N x.den := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hQ1 : 1 ≤ Qn N := le_trans (by norm_num) hQ
  have hβ := Farey.arc_beta_le hQ1 hx h1 h2
  have hq1 : 1 ≤ x.den := x.den_pos
  haveI : NeZero x.den := ⟨x.den_nz⟩
  have hu := uOf_le_ua hlamp hq1 hβ
  refine ⟨uOf_nonneg hlamp β, hu, ?_⟩
  -- reduce to `k = 0`
  have hper : Efun N α = Efun N ((x : ℝ) + β) := by
    have h := (Efun_periodic N).int_mul k ((x : ℝ) + β)
    rw [hα]; simpa using h
  rw [hper]
  have hnum0 : 0 ≤ x.num := Rat.num_nonneg.2 (Farey.mem_Fset.1 (Farey.mem_Fpt.1 hx).1).1
  have ha : x.num = ((x.num.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hnum0).symm
  rw [E_arc_decomp hN hx rfl ha h1 h2]
  set Y := Farey.Yb N β with hYdef
  set q := x.den with hqdef
  set a := x.num.toNat
  have hYre : Y.re = nu N := Farey.Yb_re N β
  have hYpos : 0 < Y.re := by rw [hYre]; exact nu_pos_of hlamp
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 x.den_pos
  -- character sum
  have hS : ‖(Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * Fbar χ Y‖ ≤
      ‖Y‖ ^ (-(1 / 2 : ℝ)) * √(q : ℝ) * Zhat q |arg Y| + √(q : ℝ) * Hstar N q := by
    have hH := Hstar_nonneg hN hq1
    have h62 := lemma62_6_sqrt (N := q) hGRH hD1 hD2 hYpos
    have hg := gq_le_sqrt q
    have hb : ∀ χ : DirichletCharacter ℂ q, ‖χ⁻¹ (a : ZMod q) * tau χ * Fbar χ Y‖ ≤
        ‖tau χ‖ * ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖ + ‖tau χ‖ * Hstar N q := by
      intro χ
      rw [norm_mul, norm_mul]
      have h1 := DirichletCharacter.norm_le_one χ⁻¹ (a : ZMod q)
      have h2 := norm_Fchi_le hGRH hD1 hD2 hN χ hβ
      calc ‖χ⁻¹ (a : ZMod q)‖ * ‖tau χ‖ * ‖Fbar χ Y‖ ≤ 1 * ‖tau χ‖ * ‖Fbar χ Y‖ := by gcongr
        _ ≤ ‖tau χ‖ * (‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖ + Hstar N q) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ = _ := by ring
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (Nat.totient q : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * Fbar χ Y‖
        ≤ (Nat.totient q : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            (‖tau χ‖ * ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖ + ‖tau χ‖ * Hstar N q) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => hb χ))
            (inv_nonneg.2 hφ.le)
      _ = (Nat.totient q : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            ‖tau χ‖ * ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖ + gq q * Hstar N q := by
          rw [Finset.sum_add_distrib, mul_add, ← Finset.sum_mul]; unfold gq; ring
      _ ≤ ‖Y‖ ^ (-(1 / 2 : ℝ)) * √(q : ℝ) * Zhat q |arg Y| + √(q : ℝ) * Hstar N q := by
          gcongr
  -- `Θ`
  have hT := norm_ThetaQA_le (by linarith [S1 hN] : 1 ≤ lam * N) (NeZero.ne q) a hYre
  -- gap term
  have hG : ‖(if |β| ≤ Farey.delta (Qn N) q then (0 : ℂ) else
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * Y⁻¹)‖ ≤
      (q : ℝ) * (Qn N : ℝ) / (Real.pi * (Nat.totient q : ℝ)) := by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
    have hQ' : (0 : ℝ) < Qn N := by exact_mod_cast (show 0 < Qn N by omega)
    split_ifs with hc
    · rw [norm_zero]; positivity
    · have hδ : Farey.delta (Qn N) q < |β| := not_le.1 hc
      have hYb := Farey.beta_le_norm_Yb N β
      have hYg : Real.pi / ((q : ℝ) * (Qn N : ℝ)) < ‖Y‖ := by
        have e : Real.pi / ((q : ℝ) * (Qn N : ℝ)) = 2 * Real.pi * Farey.delta (Qn N) q := by
          unfold Farey.delta; field_simp
        rw [e]; exact lt_of_lt_of_le (by have := Real.pi_pos; nlinarith) hYb
      have hYp : 0 < ‖Y‖ := lt_trans (by positivity) hYg
      have hμ : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      rw [norm_mul, norm_div, norm_inv, Complex.norm_natCast]
      have hinv : ‖Y‖⁻¹ ≤ (q : ℝ) * (Qn N : ℝ) / Real.pi := by
        rw [inv_le_comm₀ hYp (by positivity), inv_div]; exact hYg.le
      calc ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ / (Nat.totient q : ℝ) * ‖Y‖⁻¹
          ≤ 1 / (Nat.totient q : ℝ) * ((q : ℝ) * (Qn N : ℝ) / Real.pi) := by gcongr
        _ = _ := by field_simp
  -- main term
  have hmain : ‖Y‖ ^ (-(1 / 2 : ℝ)) * √(q : ℝ) * Zhat q |arg Y| =
      √(q : ℝ) * √(lam * N) * (1 + uOf N β ^ 2) ^ (-(1 / 4 : ℝ)) * Zhat (q : ℝ) (Real.arctan (uOf N β)) := by
    rw [norm_Yb_rpow hlamp, abs_arg_Yb hlamp]; ring
  calc ‖(Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * Fbar χ Y +
        ThetaQA q a Y + (if |β| ≤ Farey.delta (Qn N) q then 0 else
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * Y⁻¹)‖
      ≤ ‖(Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * Fbar χ Y‖ +
          ‖ThetaQA q a Y‖ + ‖(if |β| ≤ Farey.delta (Qn N) q then (0 : ℂ) else
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * Y⁻¹)‖ :=
        by
          have b1 := norm_add_le ((Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ⁻¹ (a : ZMod q) * tau χ * Fbar χ Y + ThetaQA q a Y) (if |β| ≤ Farey.delta (Qn N) q then (0 : ℂ) else
              ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * Y⁻¹)
          have b2 := norm_add_le ((Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ⁻¹ (a : ZMod q) * tau χ * Fbar χ Y) (ThetaQA q a Y)
          linarith
    _ ≤ _ := by
        unfold LamLow
        rw [← hmain]
        linarith

/-! ## `(eq:supE)` and `sup_𝕋 |E| ≤ 𝖲⁺(N)` -/

/-- **Lemma 7.6 / (T1)**: `𝖲⁺(N) = N^{3/4} log N · 𝔰^♯(N)` for every `N ≥ N_*` (`𝔰^♯ = Estar.sN Ifin`). -/
theorem Splus_eq_sN {N : ℝ} (hN : Nst ≤ N) : Splus N = xq N ^ 3 * Real.log N * sN Ifin N := by
  have hN0 := N_pos hN
  have hL : 0 < Real.log N := Real.log_pos (lt_of_lt_of_le (by unfold Nst; norm_num) hN)
  have hx : 0 < xq N := by unfold xq; positivity
  unfold Splus sN
  field_simp

/-- **(S3), lower half**: `κ₋√N < Q` for `N ≥ N_*` (`κ₋ = κ − N_*^{−1/2}`). -/
theorem S3_lower {N : ℝ} (hN : Nst ≤ N) : kapm * √N < (Qn N : ℝ) := by
  have h1 := lt_Q_add_one N
  have hs : √Nst ≤ √N := Real.sqrt_le_sqrt hN
  have hs0 : 0 < √Nst := Real.sqrt_pos.2 (by unfold Nst; norm_num)
  have h2 : 1 ≤ iNs * √N := by
    unfold iNs sqN; rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs0, one_mul]; exact hs
  unfold kapm
  nlinarith

lemma kapm_pos : 0 < kapm := by
  unfold kapm iNs sqN
  have h3 : (3 : ℝ) ≤ √Nst := Real.le_sqrt_of_sq_le (by unfold Nst; norm_num)
  have : 1 / √Nst ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
  unfold kap; linarith

lemma kapm_le_kap : kapm ≤ kap := by
  unfold kapm iNs sqN
  have : 0 ≤ 1 / √Nst := by positivity
  linarith

/-- **`u^a_q ≤ c̄/t`** with `t = q/(κ√N)` (paper §7.1 reduction; `c̄ = Box.cbarU = 2πλ/κ₋²`). -/
theorem ua_le_cbar_div_t {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq : 1 ≤ q) :
    ua N q ≤ Box.cbarU / ((q : ℝ) / (Box.kapU * √N)) := by
  have hN0 := N_pos hN
  have hsN : 0 < √N := Real.sqrt_pos.2 hN0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hQ := S3_lower hN
  have hkm := kapm_pos
  have hkk := kapm_le_kap
  have hQp : (0 : ℝ) < Qn N := lt_trans (by positivity) hQ
  have hl := lam_pos
  rw [Box.cbarU_eq, Box.kapU_eq]
  unfold ua cbar
  have hsq : √N * √N = N := Real.mul_self_sqrt hN0.le
  -- `2πλN/(q(Q+1)) ≤ 2πλN/(qQ) ≤ 2πλκ√N/(κ₋²q)`
  have hA : 2 * Real.pi * lam * N / ((q : ℝ) * ((Qn N : ℝ) + 1)) ≤ 2 * Real.pi * lam * N / ((q : ℝ) * Qn N) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  refine hA.trans ?_
  rw [div_div_eq_mul_div]
  -- `N κ₋² ≤ κ√N Q`  (from `Q > κ₋√N`, `κ ≥ κ₋`)
  have hB : N * (kapm * kapm) ≤ kap * √N * Qn N := by
    have h1 : kapm * √N * (kapm * √N) ≤ kap * √N * Qn N := by
      have := mul_le_mul hkk hQ.le (by positivity) (by unfold kap; norm_num)
      nlinarith
    nlinarith
  have hpi := Real.pi_pos
  set c : ℝ := 2 * Real.pi * lam / (kapm * kapm) with hc
  have hc0 : 0 ≤ c := by positivity
  calc 2 * Real.pi * lam * N / ((q : ℝ) * Qn N) = c * (N * (kapm * kapm)) / ((q : ℝ) * Qn N) := by
        rw [hc]; field_simp
    _ ≤ c * (kap * √N * Qn N) / ((q : ℝ) * Qn N) := by gcongr
    _ = c * (kap * √N) / q := by field_simp

/-- `√q (λN)^{1/2} = N^{3/4}(tκλ)^{1/2}` and `tκ√N = q` for `t = q/(κ√N)` (paper §7.1). -/
theorem main_term_eq {N : ℝ} (hN : Nst ≤ N) (q : ℕ) :
    √(q : ℝ) * √(lam * N) =
      xq N ^ 3 * √((q : ℝ) / (Box.kapU * √N) * Box.kapU * Box.lamU) ∧
    (q : ℝ) / (Box.kapU * √N) * Box.kapU * √N = q := by
  have hN0 := N_pos hN
  have hsN : 0 < √N := Real.sqrt_pos.2 hN0
  have hk : 0 < Box.kapU := by rw [Box.kapU_eq]; exact kap_pos
  constructor
  · rw [Box.lamU_eq]
    have hx : 0 ≤ xq N := by unfold xq; positivity
    have hx2 : xq N ^ 2 = √N := by unfold xq; rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    rw [show xq N ^ 3 = √(xq N ^ 6) by rw [show xq N ^ 6 = (xq N ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    rw [show xq N ^ 6 = (xq N ^ 2) ^ 3 by ring, hx2]
    have hsq : √N ^ 2 = N := Real.sq_sqrt hN0.le
    field_simp
    rw [hsq]
  · field_simp

/-- **(eq:supE), pointwise form** (GRH, (D1), (D2), `N ≥ N_*`): every `α` has `(t,u) ∈ 𝓡̄_N`
(`1/(κ√N) ≤ t ≤ 1`, `0 ≤ u ≤ c̄/t`) and `1 ≤ q ≤ Q` with `|E(α)| ≤ N^{3/4} Ḡ_N(t,u) + Λ*_low(q)`.
Hence `sup_𝕋 |E| ≤ N^{3/4} sup_{𝓡̄_N} Ḡ_N + max_{1≤q≤Q} Λ*_low(q)`. -/
theorem supE_witness (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) (α : ℝ) :
    ∃ t u : ℝ, ∃ q : ℕ, 1 / (Box.kapU * √N) ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ u ≤ Box.cbarU / t ∧ 1 ≤ q ∧ q ≤ Qn N ∧
      ‖Efun N α‖ ≤ xq N ^ 3 * (√(t * Box.kapU * Box.lamU) * (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) *
        Zhat (t * Box.kapU * √N) (Real.arctan u)) + LamLow N q := by
  have hQ1 : 1 ≤ Qn N := le_trans (by norm_num) (S2 hN)
  obtain ⟨x, hx, k, h1, h2⟩ := Farey.arc_exists hQ1 α
  have hα : α = x + (α - x - k) + k := by ring
  obtain ⟨hu0, hu1, hE⟩ := lemma71 hGRH hD1 hD2 hN hx h1 h2 hα
  have hN0 := N_pos hN
  have hsN : 0 < √N := Real.sqrt_pos.2 hN0
  have hk : 0 < Box.kapU := by rw [Box.kapU_eq]; exact kap_pos
  have hq1 : 1 ≤ x.den := x.den_pos
  have hqQ : x.den ≤ Qn N := (Farey.mem_Fset.1 (Farey.mem_Fpt.1 hx).1).2.2
  set q := x.den
  set u := uOf N (α - x - k)
  refine ⟨(q : ℝ) / (Box.kapU * √N), u, q, ?_, ?_, hu0, ?_, hq1, hqQ, ?_⟩
  · exact div_le_div_of_nonneg_right (by exact_mod_cast hq1) (by positivity)
  · rw [div_le_one (by positivity), Box.kapU_eq]
    exact le_trans (by exact_mod_cast hqQ) (Q_le hN)
  · exact hu1.trans (ua_le_cbar_div_t hN hq1)
  · obtain ⟨e1, e2⟩ := main_term_eq hN q
    rw [e2]
    calc ‖Efun N α‖ ≤ √(q : ℝ) * √(lam * N) * (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) * Zhat (q : ℝ) (Real.arctan u) +
          LamLow N q := hE
      _ = _ := by rw [e1]; ring

/-- **Lemma 7.6, consequence**: `sup_𝕋 |E| ≤ 𝖲⁺(N)` (GRH, (D1), (D2), `N ≥ N_*`), `𝕋` represented by `ℝ`. -/
theorem supE_le_Splus (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) (α : ℝ) : ‖Efun N α‖ ≤ Splus N := by
  obtain ⟨t, u, q, ht0, ht1, hu0, hu1, hq1, hqQ, hE⟩ := supE_witness hGRH hD1 hD2 hN α
  exact hE.trans (Splus_bound hN ht0 ht1 hu0 hu1 hq1 hqQ)

/-- **Lemma 7.6, consequence, on `𝕋 = AddCircle 1`**: `|E(z)| ≤ 𝖲⁺(N)` for every `z ∈ 𝕋`. -/
theorem supE_le_Splus_circle (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) (z : AddCircle (1 : ℝ)) : ‖EonT N z‖ ≤ Splus N := by
  induction z using QuotientAddGroup.induction_on with
  | H α => rw [EonT_coe]; exact supE_le_Splus hGRH hD1 hD2 hN α

/-- **Lemma 7.6, consequence, in the certificate's form**: `sup_𝕋 |E| ≤ N^{3/4} log N · 𝔰^♯(N)`. -/
theorem supE_le_sN (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) (α : ℝ) : ‖Efun N α‖ ≤ xq N ^ 3 * Real.log N * sN Ifin N := by
  rw [← Splus_eq_sN hN]; exact supE_le_Splus hGRH hD1 hD2 hN α

end

end Goldbach.Analytic.LowOrder
