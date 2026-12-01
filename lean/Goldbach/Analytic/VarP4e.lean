/-
Faz 5 M7c (Y1, Y2). Paper §8, Lemma `lem:P4e` (1) and (2).

* `uOf_eq_div_nu`: `u = 2πλN|β| = 2π|β|/ν` (critic 1730 (d), (f)6, K1: the identity used by `lemmaA3`).
* `Jvar_formula` (**Lemma `lem:P4e`(1)**): `𝕁 = Σ_{q≤Q} μ²/φ² ∫_{|β|≤δ_q} |Y|^{−2} Σ_{a∈𝒜_q} |E(a/q+β)|²`, with `a/q` the real
  quotient (`P2_5_weight_sq` with `G = |E|²` and the coercion bridge `ratCast_div`, critic (f)1).
* `Ucore` (`U^c = πλN/Q`), `ThetaQ` (`Θ⁺_Q(N) = (log Q/log 2)ℓ_λ + c_Θ log Q`), `hQfun`
  (`𝔥_Q(N) = ℛ_Q + ℓ_λ + arctan U^c + (ν+π/Q)^{1/2}𝒥_Q(arctan U^c) + 2Θ⁺_Q(N)`), as in the paper (s8, before
  Lemma `lem:P4e`).
* `P4e2` (**Lemma `lem:P4e`(2)**): for `N ≥ N_*`, `1 ≤ q ≤ Q` (the paper: squarefree `q`; not used) and `|β| ≤ δ_q`,
  `(Σ_a |E(a/q+β)|²)^{1/2} ≤ φ(q)^{1/2}[√2|Y|^{−1/2}Ẑ_q(|θ|) + 𝔥_Q(N)]` (GRH, D1, D2). Proof as in the paper:
  `E = v_a + Θ_{q,a}` (`E_core_decomp`), orthogonality in `a` (`sum_coprime_norm_sq_charSum`),
  `|F_χ̄| ≤ |S_χ̄| + H` on the core (`norm_Fbar_le_core`), Minkowski over the characters, the symmetrisation
  `Σ|τ|²a_{χ̄*}² ≤ 2Σ|τ|²Z_{χ*}²` (`sum_tau_sq_achi_sq_le`), `Z_{χ*} ≤ Ẑ_q`, `Σ|τ|² = φ²`, and
  `(Σ_a|Θ_{q,a}|²)^{1/2} ≤ φ^{1/2}Θ⁺_Q`.
-/
import Goldbach.Analytic.VarP4b4
import Goldbach.Analytic.CoresA1
import Goldbach.Analytic.CoreIntegralsA3
import Goldbach.Analytic.ZeroSumsConj
import Goldbach.Analytic.GaussOrth
import Goldbach.Analytic.LemmaA9

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Analytic DirichletCharacter
open scoped ArithmeticFunction.omega

/-! ## Y1: `u = 2π|β|/ν` and Lemma `lem:P4e`(1) -/

/-- `u = 2πλN|β| = 2π|β|/ν` (`ν = 1/(λN)`). -/
theorem uOf_eq_div_nu (N β : ℝ) : uOf N β = 2 * Real.pi * |β| / nu N := by
  unfold uOf nu
  rw [div_div_eq_mul_div, div_one]
  ring

/-- **Lemma `lem:P4e`(1)**: `𝕁 = Σ_{q≤Q} μ²(q)/φ(q)² ∫_{|β|≤δ_q} |Y|^{−2} Σ_{a∈𝒜_q} |E(a/q+β)|² dβ` (`λN > 0`, `Q ≥ 2`). -/
theorem Jvar_formula {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    Jvar N = ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
      ∫ β in (-Farey.delta (Qn N) q)..(Farey.delta (Qn N) q), (‖Farey.Yb N β‖ ^ 2)⁻¹ *
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖Efun N ((a : ℝ) / q + β)‖ ^ 2 := by
  have hper : Function.Periodic (fun α => ‖Efun N α‖ ^ 2) 1 := fun α => by
    simp only [Efun_periodic N α]
  unfold Jvar
  rw [Farey.P2_5_weight_sq hN hQ hper (intervalIntegrable_normSq_Efun hN hQ 0 1)]
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1

/-! ## Y2: definitions -/

/-- `U^c = πλN/Q`. -/
def Ucore (N : ℝ) : ℝ := Real.pi * lam * N / (Qn N : ℝ)

/-- `Θ⁺_Q(N) = (log Q/log 2) ℓ_λ + c_Θ log Q`. -/
def ThetaQ (N : ℝ) : ℝ := Real.log (Qn N : ℝ) / Real.log 2 * ell N + cTheta * Real.log (Qn N : ℝ)

/-- `𝔥_Q(N) = ℛ_Q + ℓ_λ + arctan U^c + (ν + π/Q)^{1/2} 𝒥_Q(arctan U^c) + 2Θ⁺_Q(N)`. -/
def hQfun (N : ℝ) : ℝ :=
  Rcal (Qn N : ℝ) + ell N + Real.arctan (Ucore N) +
    √(nu N + Real.pi / (Qn N : ℝ)) * Jcal (Qn N : ℝ) cL11 (Real.arctan (Ucore N)) + 2 * ThetaQ N

/-- The core bound of `H_χ` (paper: `max_χ H_χ ≤ 𝔥_Q − Θ⁺_Q`). -/
def Hcore (N : ℝ) : ℝ :=
  Rcal (Qn N : ℝ) + ell N + Real.arctan (Ucore N) +
    √(nu N + Real.pi / (Qn N : ℝ)) * Jcal (Qn N : ℝ) cL11 (Real.arctan (Ucore N)) + ThetaQ N

lemma hQfun_eq (N : ℝ) : hQfun N = Hcore N + ThetaQ N := by unfold hQfun Hcore; ring

lemma Ucore_pos {N : ℝ} (hN : Nst ≤ N) : 0 < Ucore N := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ : (0 : ℝ) < Qn N := by have := S2 hN; exact_mod_cast (by omega : 0 < Qn N)
  unfold Ucore
  have hpi := Real.pi_pos
  have : 0 < Real.pi * (lam * N) := mul_pos hpi hlamp
  rw [← mul_assoc] at this
  exact div_pos this hQ

lemma ThetaQ_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ ThetaQ N := by
  have hQ := S2 hN
  have hl : 0 ≤ Real.log (Qn N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Qn N))
  have he := ell_pos hN
  have hc := cTheta_nonneg
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ThetaQ
  exact add_nonneg (mul_nonneg (div_nonneg hl h2.le) he.le) (mul_nonneg hc hl)

lemma Hcore_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ Hcore N := by
  have hQ := S2 hN
  haveI : NeZero (Qn N) := ⟨by omega⟩
  have hR : 0 ≤ Rcal (Qn N : ℝ) := by
    unfold Rcal
    have h1 : (1 : ℝ) ≤ f1 := le_max_left _ _
    have h2 : 0 ≤ Zhat (Qn N : ℝ) 0 :=
      le_max_of_le_right (Zplusq_nonneg (by rw [abs_zero]; positivity))
    have h3 : 0 ≤ Jcal (Qn N : ℝ) cL11 0 := Jcal_nonneg cL11_nonneg 0
    linarith
  have he := ell_pos hN
  have ha : 0 ≤ Real.arctan (Ucore N) := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono.monotone (Ucore_pos hN).le
  have hJ : 0 ≤ √(nu N + Real.pi / (Qn N : ℝ)) * Jcal (Qn N : ℝ) cL11 (Real.arctan (Ucore N)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Jcal_nonneg cL11_nonneg _)
  have hT := ThetaQ_nonneg hN
  unfold Hcore
  linarith

/-- `Θ⁺_q ≤ Θ⁺_Q(N)` for `1 ≤ q ≤ Q` (Lemma `lem:A9`). -/
lemma ThetaPlus_le_ThetaQ {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    ThetaPlus N q ≤ ThetaQ N := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqQ' : (q : ℝ) ≤ Qn N := by exact_mod_cast hqQ
  have hlq : Real.log q ≤ Real.log (Qn N : ℝ) := Real.log_le_log (by linarith) hqQ'
  have hw := omega_le_log_div_log_two hq1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he := ell_pos hN
  have hc := cTheta_nonneg
  have h1 : (ω q : ℝ) ≤ Real.log (Qn N : ℝ) / Real.log 2 := hw.trans (div_le_div_of_nonneg_right hlq h2.le)
  unfold ThetaPlus ThetaQ
  have h3 := mul_le_mul_of_nonneg_right h1 he.le
  have h4 : min (ω q : ℝ) (cTheta * Real.log q) ≤ cTheta * Real.log (Qn N : ℝ) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlq hc)
  linarith

/-! ## Y2: the core -/

/-- On the core `|β| ≤ δ_q` (`1 ≤ q`, `N ≥ N_*`): the arc condition, `|Y| ≤ ν + π/Q` and `|arg Y| ≤ arctan U^c`. -/
lemma core_facts {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : |β| ≤ Farey.delta (Qn N) q) :
    |β| ≤ 1 / ((q : ℝ) * ((Qn N : ℝ) + 1)) ∧ ‖Farey.Yb N β‖ ≤ nu N + Real.pi / (Qn N : ℝ) ∧
      |arg (Farey.Yb N β)| ≤ Real.arctan (Ucore N) := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ' : (2 : ℝ) ≤ Qn N := by exact_mod_cast hQ
  have hpi := Real.pi_pos
  have hν := nu_pos_of hlamp
  have hd : Farey.delta (Qn N) q = 1 / (2 * (q : ℝ) * Qn N) := rfl
  have hqQ0 : (0 : ℝ) < (q : ℝ) * Qn N := by positivity
  -- `2π δ_q = π/(qQ) ≤ π/Q`
  have h2d : 2 * Real.pi * Farey.delta (Qn N) q ≤ Real.pi / (Qn N : ℝ) := by
    rw [hd, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq' (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (Qn N : ℝ))]
  refine ⟨?_, ?_, ?_⟩
  · refine hβ.trans ?_
    rw [hd]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · have h1 := Complex.norm_le_abs_re_add_abs_im (Farey.Yb N β)
    rw [Farey.Yb_re, Farey.Yb_im, abs_of_pos hν, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    have h2 : 2 * Real.pi * |β| ≤ 2 * Real.pi * Farey.delta (Qn N) q := mul_le_mul_of_nonneg_left hβ (by positivity)
    linarith
  · rw [abs_arg_Yb hlamp β]
    apply Real.arctan_strictMono.monotone
    have h2 : 2 * Real.pi * |β| ≤ 2 * Real.pi * Farey.delta (Qn N) q := mul_le_mul_of_nonneg_left hβ (by positivity)
    have h3 : (lam * N) * (2 * Real.pi * |β|) ≤ (lam * N) * (Real.pi / (Qn N : ℝ)) :=
      mul_le_mul_of_nonneg_left (h2.trans h2d) hlamp.le
    unfold uOf Ucore
    calc 2 * Real.pi * lam * N * |β| = (lam * N) * (2 * Real.pi * |β|) := by ring
      _ ≤ (lam * N) * (Real.pi / (Qn N : ℝ)) := h3
      _ = Real.pi * lam * N / (Qn N : ℝ) := by ring

/-- **Lemma `lem:P4e`(2), the bound for `F_χ̄` on the core**: `|F_χ̄(Y)| ≤ |S_χ̄(Y)| + H`, `H = 𝔥_Q − Θ⁺_Q`
(`|R₀| ≤ ℛ_Q + ℓ_λ + arctan U^c`, `|J| ≤ (ν+π/Q)^{1/2}𝒥_Q(arctan U^c)`, `|f_χ̄ − f_{(χ̄)*}| ≤ Θ⁺_Q`; GRH, D1, D2). -/
theorem norm_Fbar_le_core (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) {q : ℕ} [NeZero q] (hqQ : q ≤ Qn N) (χ : DirichletCharacter ℂ q) {β : ℝ}
    (hβ : |β| ≤ Farey.delta (Qn N) q) :
    ‖Fbar χ (Farey.Yb N β)‖ ≤ ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter (Farey.Yb N β) ρ‖ + Hcore N := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hlam := S1 hN
  have hlamp : 0 < lam * N := by linarith
  have hQ := S2 hN
  haveI : NeZero (Qn N) := ⟨by omega⟩
  obtain ⟨hβa, hYn, harg⟩ := core_facts hN hq1 hβ
  set Y := Farey.Yb N β with hYdef
  have hYre : Y.re = nu N := Farey.Yb_re N β
  have hYpos : 0 < Y.re := by rw [hYre]; exact nu_pos_of hlamp
  set ψ := (χ⁻¹).primitiveCharacter with hψdef
  have hψ : ψ.IsPrimitive := primitiveCharacter_isPrimitive _
  have hcq : ((χ⁻¹).conductor : ℕ) ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level _)
  have hcQ : ((χ⁻¹).conductor : ℕ) ≤ Qn N := hcq.trans hqQ
  have hcQR : (((χ⁻¹).conductor : ℕ) : ℝ) ≤ (Qn N : ℝ) := by exact_mod_cast hcQ
  obtain ⟨hEF, hJ⟩ := explicit_formula_certified hGRH hD1 hD2 hψ hYpos
  have hR := norm_R0_le_Rcal_certified hGRH hD1 hD2 hψ hcQR hYpos
  have hdiff := P3b_1 hlamp χ⁻¹ hYre
  have hTh := (ThetaAbs_le_ThetaPlus (by linarith : 1 ≤ lam * N) (NeZero.ne q)).trans
    (ThetaPlus_le_ThetaQ hN hq1 hqQ)
  have hif : (if (χ⁻¹).conductor = 1 then Y⁻¹ else 0) = (if χ = 1 then Y⁻¹ else 0) := by
    have : ((χ⁻¹).conductor = 1) ↔ (χ = 1) := by rw [← eq_one_iff_conductor_eq_one, inv_eq_one]
    simp only [this]
  rw [hif] at hEF
  set S := ∑' ρ, zeroTerm ψ Y ρ
  have hF : Fbar χ Y = (fchi χ⁻¹ Y - fchi ψ Y) - S + R0 ψ Y + Jfun ψ Y := by
    unfold Fbar; linear_combination hEF
  have hlog := (arc_norm_facts hN hq1 hβa).2
  have hargpi : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYpos)
  have hR' : ‖R0 ψ Y‖ ≤ Rcal (Qn N : ℝ) + (ell N + Real.arctan (Ucore N)) := by
    have hord := ordZero_eq hψ
    have h1 : (ordZero ψ : ℝ) ≤ 1 := by rw [hord]; split_ifs <;> norm_num
    have hpos : 0 ≤ |Real.log ‖Y‖| + |arg Y| := by positivity
    have h2 : (ordZero ψ : ℝ) * (|Real.log ‖Y‖| + |arg Y|) ≤ 1 * (ell N + Real.arctan (Ucore N)) :=
      mul_le_mul h1 (add_le_add hlog harg) hpos zero_le_one
    linarith
  have hJ' : ‖Jfun ψ Y‖ ≤ √(nu N + Real.pi / (Qn N : ℝ)) * Jcal (Qn N : ℝ) cL11 (Real.arctan (Ucore N)) := by
    refine hJ.trans ?_
    have hJq : Jcal ((χ⁻¹).conductor : ℕ) cL11 |arg Y| ≤ Jcal (Qn N) cL11 |arg Y| :=
      Jcal_mono_q hcQ cL11 (by rw [abs_abs]; exact hargpi)
    have hJt : Jcal (Qn N) cL11 |arg Y| ≤ Jcal (Qn N) cL11 (Real.arctan (Ucore N)) :=
      Jcal_mono_theta cL11_nonneg (abs_nonneg _) harg (Real.arctan_lt_pi_div_two _)
    have hs : ‖Y‖ ^ (1 / 2 : ℝ) ≤ √(nu N + Real.pi / (Qn N : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sqrt_le_sqrt hYn
    have hJ0 : 0 ≤ Jcal ((χ⁻¹).conductor : ℕ) cL11 |arg Y| := Jcal_nonneg cL11_nonneg _
    calc ‖Y‖ ^ (1 / 2 : ℝ) * Jcal ((χ⁻¹).conductor : ℕ) cL11 |arg Y|
        ≤ √(nu N + Real.pi / (Qn N : ℝ)) * Jcal ((χ⁻¹).conductor : ℕ) cL11 |arg Y| :=
          mul_le_mul_of_nonneg_right hs hJ0
      _ ≤ √(nu N + Real.pi / (Qn N : ℝ)) * Jcal (Qn N) cL11 (Real.arctan (Ucore N)) :=
          mul_le_mul_of_nonneg_left (hJq.trans hJt) (Real.sqrt_nonneg _)
  rw [hF]
  have htri : ‖(fchi χ⁻¹ Y - fchi ψ Y) - S + R0 ψ Y + Jfun ψ Y‖ ≤
      ‖fchi χ⁻¹ Y - fchi ψ Y‖ + ‖S‖ + ‖R0 ψ Y‖ + ‖Jfun ψ Y‖ := by
    have a1 := norm_add_le ((fchi χ⁻¹ Y - fchi ψ Y) - S + R0 ψ Y) (Jfun ψ Y)
    have a2 := norm_add_le ((fchi χ⁻¹ Y - fchi ψ Y) - S) (R0 ψ Y)
    have a3 := norm_sub_le (fchi χ⁻¹ Y - fchi ψ Y) S
    linarith
  unfold Hcore
  linarith

/-- The decomposition `E(a/q+β) = φ(q)⁻¹Σ_χ χ̄(a)τ(χ)F_χ̄(Y) + Θ_{q,a}(Y)` on the core (as in `lemmaA1`). -/
lemma E_core_decomp {N : ℝ} (hN : Nst ≤ N) {q : ℕ} [NeZero q] (hqQ : q ≤ Qn N) {β : ℝ}
    (hβ : |β| ≤ Farey.delta (Qn N) q) {a : ℕ} (ha : a ∈ (Finset.range q).filter (fun a => a.Coprime q)) :
    Efun N ((a : ℝ) / q + β) =
      (Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * Fbar χ (Farey.Yb N β) +
        ThetaQA q a (Farey.Yb N β) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hQ := S2 hN
  rw [Finset.mem_filter, Finset.mem_range] at ha
  set x : ℚ := (a : ℚ) / q with hxdef
  have hden : x.den = q := Farey.den_div_of_coprime hq0 ha.2
  have hnum : x.num = a := Farey.num_div_of_coprime hq0 ha.2
  have hx : x ∈ Farey.Fpt (Qn N) := by
    rw [Farey.mem_Fpt, Farey.mem_Fset, hden]
    have hq' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hlt' : (a : ℚ) < q := by exact_mod_cast ha.1
    exact ⟨⟨by positivity, (div_le_one hq').2 hlt'.le, hqQ⟩, (div_lt_one hq').2 hlt'⟩
  have hβ' : |β| ≤ Farey.delta (Qn N) x.den := by rw [hden]; exact hβ
  obtain ⟨h1, h2⟩ := Farey.core_subset_arc hQ hx hβ'
  have h := E_arc_decomp hN hx hden hnum h1 h2
  have hxr : ((x : ℚ) : ℝ) = (a : ℝ) / q := by rw [hxdef]; push_cast; ring
  rw [hxr, if_pos hβ, add_zero] at h
  exact h

/-! ## Y2: orthogonality and the symmetrisation -/

/-- `Σ_{a∈𝒜_q} χ̄(a)χ′(a) = φ(q) 1_{χ=χ′}`. -/
lemma sum_coprime_inv_mul_char {q : ℕ} [NeZero q] (χ χ' : DirichletCharacter ℂ q) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), χ⁻¹ (a : ZMod q) * χ' (a : ZMod q) =
      if χ = χ' then (Nat.totient q : ℂ) else 0 := by
  rw [← sum_inv_mul_char_eq χ χ', sum_zmod_eq_sum_range (fun a => χ⁻¹ a * χ' a), Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rfl
  · rw [MulChar.map_nonunit χ' (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

/-- **Orthogonality in `a`** (Lemma 5.2(5)): `Σ_{a∈𝒜_q} |Σ_χ χ̄(a) c(χ)|² = φ(q) Σ_χ |c(χ)|²`. -/
theorem sum_coprime_norm_sq_charSum {q : ℕ} [NeZero q] (c : DirichletCharacter ℂ q → ℂ) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * c χ‖ ^ 2 =
      (Nat.totient q : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖c χ‖ ^ 2 := by
  have h1 : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj : ∀ (χ : DirichletCharacter ℂ q) (a : ZMod q), (starRingEnd ℂ) (χ⁻¹ a) = χ a := by
    intro χ a
    rw [← MulChar.star_apply', RCLike.star_def, Complex.conj_conj]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [h1]
  simp_rw [map_sum, map_mul, hconj, Finset.sum_mul_sum]
  calc ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ∑ χ : DirichletCharacter ℂ q,
        ∑ χ' : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * c χ * (χ' (a : ZMod q) * (starRingEnd ℂ) (c χ'))
      = ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q, c χ * (starRingEnd ℂ) (c χ') *
          ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), χ⁻¹ (a : ZMod q) * χ' (a : ZMod q) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ' _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ χ : DirichletCharacter ℂ q, ∑ χ' : DirichletCharacter ℂ q, c χ * (starRingEnd ℂ) (c χ') *
          (if χ = χ' then (Nat.totient q : ℂ) else 0) := by
        simp_rw [sum_coprime_inv_mul_char]
    _ = ∑ χ : DirichletCharacter ℂ q, c χ * (starRingEnd ℂ) (c χ) * (Nat.totient q : ℂ) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = (Nat.totient q : ℂ) * ∑ χ : DirichletCharacter ℂ q, c χ * (starRingEnd ℂ) (c χ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun χ _ => by ring

lemma achi_nonneg {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (θ : ℝ) : 0 ≤ achi χ θ :=
  tsum_nonneg fun ρ => mul_nonneg (zeroMult_nonneg χ ρ) (wTh_nonneg _ _)

lemma Zchi_nonneg' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (θ : ℝ) : 0 ≤ Zchi χ θ :=
  tsum_nonneg fun ρ => mul_nonneg (zeroMult_nonneg χ ρ) (WTh_nonneg _ _)

/-- **The symmetrisation** (proof of Lemma `lem:P4e`(2)): `Σ_χ |τ(χ)|² a_{\overline{χ*}}(θ)² ≤ 2 Σ_χ |τ(χ)|² Z_{χ*}(θ)²`
(GRH, D1, D2, `|θ| < π/2`). -/
theorem sum_tau_sq_achi_sq_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {q : ℕ} [NeZero q] {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * achi (χ.primitiveCharacter)⁻¹ θ ^ 2 ≤
      2 * ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * Zchi χ.primitiveCharacter θ ^ 2 := by
  have hre : ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * achi (χ.primitiveCharacter)⁻¹ θ ^ 2 =
      ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * achi χ.primitiveCharacter θ ^ 2 := by
    rw [← Fintype.sum_equiv (Equiv.inv _)
      (fun χ => ‖tau χ⁻¹‖ ^ 2 * achi ((χ⁻¹).primitiveCharacter)⁻¹ θ ^ 2) _ (fun χ => rfl)]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [norm_tau_inv]
    have h := achi_primitive_inv χ⁻¹ θ
    rw [inv_inv] at h
    rw [h]
  calc ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * achi (χ.primitiveCharacter)⁻¹ θ ^ 2
      = ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 *
          ((achi χ.primitiveCharacter θ ^ 2 + achi (χ.primitiveCharacter)⁻¹ θ ^ 2) / 2) := by
        have e : ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 *
            ((achi χ.primitiveCharacter θ ^ 2 + achi (χ.primitiveCharacter)⁻¹ θ ^ 2) / 2) =
            ((∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * achi χ.primitiveCharacter θ ^ 2) +
              ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * achi (χ.primitiveCharacter)⁻¹ θ ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun χ _ => by ring
        rw [e, ← hre]; ring
    _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 *
          ((achi χ.primitiveCharacter θ + achi (χ.primitiveCharacter)⁻¹ θ) ^ 2 / 2) := by
        refine Finset.sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h1 := achi_nonneg χ.primitiveCharacter θ
        have h2 := achi_nonneg (χ.primitiveCharacter)⁻¹ θ
        have : 0 ≤ achi χ.primitiveCharacter θ * achi (χ.primitiveCharacter)⁻¹ θ := mul_nonneg h1 h2
        nlinarith
    _ = 2 * ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * Zchi χ.primitiveCharacter θ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [← achi_add_achi_inv hGRH hD1 hD2 (primitiveCharacter_isPrimitive χ) hθ]
        ring

/-- Minkowski in `ℓ²` for finite sums of nonnegative terms. -/
lemma sqrt_sum_add_sq_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    √(∑ i ∈ s, (f i + g i) ^ 2) ≤ √(∑ i ∈ s, f i ^ 2) + √(∑ i ∈ s, g i ^ 2) := by
  have h := Real.Lp_add_le_of_nonneg (s := s) (p := 2) (by norm_num) hf hg
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  exact h

/-! ## Y2: Lemma `lem:P4e`(2) -/

/-- **Lemma `lem:P4e`(2)**: for `N ≥ N_*`, `1 ≤ q ≤ Q`, `|β| ≤ δ_q` (GRH, D1, D2):
`(Σ_{a∈𝒜_q}|E(a/q+β)|²)^{1/2} ≤ φ(q)^{1/2}[√2 |Y|^{−1/2} Ẑ_q(|θ|) + 𝔥_Q(N)]`, `θ = arg Y`. -/
theorem P4e2 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ} (hN : Nst ≤ N)
    {q : ℕ} [NeZero q] (hqQ : q ≤ Qn N) {β : ℝ} (hβ : |β| ≤ Farey.delta (Qn N) q) :
    √(∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖Efun N ((a : ℝ) / q + β)‖ ^ 2) ≤
      √(Nat.totient q : ℝ) *
        (√2 * ‖Farey.Yb N β‖ ^ (-(1 / 2 : ℝ)) * Zhat (q : ℝ) |arg (Farey.Yb N β)| + hQfun N) := by
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  set Y := Farey.Yb N β with hYdef
  have hYre : Y.re = nu N := Farey.Yb_re N β
  have hYpos : 0 < Y.re := by rw [hYre]; exact nu_pos_of hlamp
  have hθ : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYpos)
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set A := (Finset.range q).filter (fun a => a.Coprime q) with hA
  set F : DirichletCharacter ℂ q → ℂ := fun χ => tau χ * Fbar χ Y with hFdef
  set v : ℕ → ℂ := fun a => (Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * F χ with hv
  set T : ℕ → ℂ := fun a => ThetaQA q a Y with hT
  have hdec : ∀ a ∈ A, Efun N ((a : ℝ) / q + β) = v a + T a := by
    intro a ha
    rw [E_core_decomp hN hqQ hβ ha]
    simp only [v, T, F, mul_assoc, hYdef]
  -- Minkowski in `a`
  have hM : √(∑ a ∈ A, ‖Efun N ((a : ℝ) / q + β)‖ ^ 2) ≤ √(∑ a ∈ A, ‖v a‖ ^ 2) + √(∑ a ∈ A, ‖T a‖ ^ 2) := by
    calc √(∑ a ∈ A, ‖Efun N ((a : ℝ) / q + β)‖ ^ 2) ≤ √(∑ a ∈ A, (‖v a‖ + ‖T a‖) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun a ha => ?_)
          rw [hdec a ha]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ _ := sqrt_sum_add_sq_le A (fun a _ => norm_nonneg _) (fun a _ => norm_nonneg _)
  -- `Σ_a |v_a|² = φ⁻¹ Σ_χ |F_χ|²`
  have hvs : ∑ a ∈ A, ‖v a‖ ^ 2 = (Nat.totient q : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, ‖F χ‖ ^ 2 := by
    simp only [v, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    rw [← Finset.mul_sum, hA, sum_coprime_norm_sq_charSum]
    field_simp
  -- the characters
  set p : ℝ := ‖Y‖ ^ (-(1 / 2 : ℝ)) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg (norm_nonneg _) _
  set Zq : ℝ := Zhat (q : ℝ) |arg Y| with hZq
  have hZq0 : 0 ≤ Zq := le_max_of_le_right (Zplusq_nonneg (by rw [abs_abs]; exact hθ.le))
  set H : ℝ := Hcore N with hH
  have hH0 : 0 ≤ H := Hcore_nonneg hN
  set s : DirichletCharacter ℂ q → ℝ := fun χ => ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖ with hs
  have hFb : ∀ χ : DirichletCharacter ℂ q, ‖F χ‖ ≤ ‖tau χ‖ * s χ + ‖tau χ‖ * H := by
    intro χ
    simp only [F, norm_mul]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_Fbar_le_core hGRH hD1 hD2 hN hqQ χ hβ) (norm_nonneg _)
  have hsa : ∀ χ : DirichletCharacter ℂ q, s χ ≤ p * achi (χ.primitiveCharacter)⁻¹ (arg Y) := by
    intro χ
    have h := norm_zeroSum_le hGRH hD1 hD2 (isPrimitive_primitive_inv χ) hYpos
    rw [achi_primitive_inv] at h
    exact h
  have htau := sum_norm_tau_sq (N := q)
  have hsym := sum_tau_sq_achi_sq_le hGRH hD1 hD2 (q := q) hθ
  have hZ : ∀ χ : DirichletCharacter ℂ q, Zchi χ.primitiveCharacter (arg Y) ≤ Zq := fun χ =>
    Zchi_le_Zhat hD1 hD2 (primitiveCharacter_isPrimitive χ)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (conductor_dvd_level χ)) hθ
  -- `Σ_χ (|τ| s)² ≤ 2 p² φ² Ẑ²`
  have hS1 : ∑ χ : DirichletCharacter ℂ q, (‖tau χ‖ * s χ) ^ 2 ≤ 2 * p ^ 2 * (Nat.totient q : ℝ) ^ 2 * Zq ^ 2 := by
    calc ∑ χ : DirichletCharacter ℂ q, (‖tau χ‖ * s χ) ^ 2
        ≤ ∑ χ : DirichletCharacter ℂ q, p ^ 2 * (‖tau χ‖ ^ 2 * achi (χ.primitiveCharacter)⁻¹ (arg Y) ^ 2) := by
          refine Finset.sum_le_sum fun χ _ => ?_
          have h0 : 0 ≤ s χ := norm_nonneg _
          have h1 := pow_le_pow_left₀ h0 (hsa χ) 2
          calc (‖tau χ‖ * s χ) ^ 2 = ‖tau χ‖ ^ 2 * s χ ^ 2 := by ring
            _ ≤ ‖tau χ‖ ^ 2 * (p * achi (χ.primitiveCharacter)⁻¹ (arg Y)) ^ 2 :=
                mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            _ = _ := by ring
      _ = p ^ 2 * ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * achi (χ.primitiveCharacter)⁻¹ (arg Y) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ p ^ 2 * (2 * ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * Zchi χ.primitiveCharacter (arg Y) ^ 2) :=
          mul_le_mul_of_nonneg_left hsym (sq_nonneg p)
      _ ≤ p ^ 2 * (2 * ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ^ 2 * Zq ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => ?_)
            (by norm_num)) (sq_nonneg p)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Zchi_nonneg' _ _) (hZ χ) 2) (sq_nonneg _)
      _ = 2 * p ^ 2 * (Nat.totient q : ℝ) ^ 2 * Zq ^ 2 := by
          rw [← Finset.sum_mul, htau]; ring
  have hS2 : ∑ χ : DirichletCharacter ℂ q, (‖tau χ‖ * H) ^ 2 = (Nat.totient q : ℝ) ^ 2 * H ^ 2 := by
    simp_rw [mul_pow]
    rw [← Finset.sum_mul, htau]
  have hFs : √(∑ χ : DirichletCharacter ℂ q, ‖F χ‖ ^ 2) ≤
      (Nat.totient q : ℝ) * (√2 * p * Zq + H) := by
    calc √(∑ χ : DirichletCharacter ℂ q, ‖F χ‖ ^ 2)
        ≤ √(∑ χ : DirichletCharacter ℂ q, (‖tau χ‖ * s χ + ‖tau χ‖ * H) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (hFb χ) 2)
      _ ≤ √(∑ χ : DirichletCharacter ℂ q, (‖tau χ‖ * s χ) ^ 2) +
            √(∑ χ : DirichletCharacter ℂ q, (‖tau χ‖ * H) ^ 2) :=
          sqrt_sum_add_sq_le _ (fun χ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (fun χ _ => mul_nonneg (norm_nonneg _) hH0)
      _ ≤ √(2 * p ^ 2 * (Nat.totient q : ℝ) ^ 2 * Zq ^ 2) + √((Nat.totient q : ℝ) ^ 2 * H ^ 2) := by
          rw [hS2]; exact add_le_add (Real.sqrt_le_sqrt hS1) le_rfl
      _ = (Nat.totient q : ℝ) * (√2 * p * Zq + H) := by
          have e1 : 2 * p ^ 2 * (Nat.totient q : ℝ) ^ 2 * Zq ^ 2 = 2 * (p * (Nat.totient q : ℝ) * Zq) ^ 2 := by ring
          have e2 : (Nat.totient q : ℝ) ^ 2 * H ^ 2 = ((Nat.totient q : ℝ) * H) ^ 2 := by ring
          rw [e1, e2, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
          ring
  -- `√(Σ_a |v_a|²) ≤ √φ (√2 p Ẑ + H)`
  have hV : √(∑ a ∈ A, ‖v a‖ ^ 2) ≤ √(Nat.totient q : ℝ) * (√2 * p * Zq + H) := by
    rw [hvs, Real.sqrt_mul (inv_nonneg.2 hφ.le)]
    have hsφ : 0 < √(Nat.totient q : ℝ) := Real.sqrt_pos.2 hφ
    calc √((Nat.totient q : ℝ)⁻¹) * √(∑ χ : DirichletCharacter ℂ q, ‖F χ‖ ^ 2)
        ≤ √((Nat.totient q : ℝ)⁻¹) * ((Nat.totient q : ℝ) * (√2 * p * Zq + H)) :=
          mul_le_mul_of_nonneg_left hFs (Real.sqrt_nonneg _)
      _ = √(Nat.totient q : ℝ) * (√2 * p * Zq + H) := by
          rw [Real.sqrt_inv]
          have hss : (Nat.totient q : ℝ) * (√2 * p * Zq + H) =
              √(Nat.totient q : ℝ) * (√(Nat.totient q : ℝ) * (√2 * p * Zq + H)) := by
            rw [← mul_assoc, Real.mul_self_sqrt hφ.le]
          rw [hss, ← mul_assoc, inv_mul_cancel₀ hsφ.ne', one_mul]
  -- `√(Σ_a |Θ_{q,a}|²) ≤ √φ Θ⁺_Q`
  have hTs : √(∑ a ∈ A, ‖T a‖ ^ 2) ≤ √(Nat.totient q : ℝ) * ThetaQ N := by
    have hT0 := ThetaQ_nonneg hN
    have hb : ∀ a ∈ A, ‖T a‖ ^ 2 ≤ ThetaQ N ^ 2 := fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) ((norm_ThetaQA_le (by linarith [S1 hN]) (NeZero.ne q) a hYre).trans
        (ThetaPlus_le_ThetaQ hN hq1 hqQ)) 2
    calc √(∑ a ∈ A, ‖T a‖ ^ 2) ≤ √(∑ a ∈ A, ThetaQ N ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum hb)
      _ = √(Nat.totient q : ℝ) * ThetaQ N := by
          rw [Finset.sum_const, hA, card_Aq, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hT0]
  calc √(∑ a ∈ A, ‖Efun N ((a : ℝ) / q + β)‖ ^ 2) ≤ √(∑ a ∈ A, ‖v a‖ ^ 2) + √(∑ a ∈ A, ‖T a‖ ^ 2) := hM
    _ ≤ √(Nat.totient q : ℝ) * (√2 * p * Zq + H) + √(Nat.totient q : ℝ) * ThetaQ N := add_le_add hV hTs
    _ = √(Nat.totient q : ℝ) * (√2 * p * Zq + hQfun N) := by rw [hQfun_eq]; ring

end

end Goldbach.Analytic.LowOrder
