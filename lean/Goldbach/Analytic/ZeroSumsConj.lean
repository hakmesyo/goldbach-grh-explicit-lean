/-
Faz 5 M5c. Paper §6, Lemma 6.2 (`lem:P3d`) (2) for general `q*` and (6).

* `LFunction_inv_conj`: `L(s̄, χ̄) = conj L(s, χ)` for `s ≠ 1` and every Dirichlet character χ (any level); χ̄ is
  `χ⁻¹`. Proof as for the pin's `riemannZeta_conj`: termwise for `Re s > 1` (`LFunction_eq_LSeries`,
  `MulChar.star_apply'`), then the identity theorem on the connected set `{1}ᶜ`.
* `zeroMult_inv_conj`: `m_{ρ̄}(χ̄) = m_ρ(χ)` (zeros and multiplicities are carried by `ρ ↦ ρ̄`; the paper's
  "`𝒵(χ̄) = conj 𝒵(χ)` with multiplicities").
* Lemma 6.2(2): `achi_inv` `a_{χ̄}(θ) = a_χ(−θ)`; `Zchi_inv` `Z_{χ̄} = Z_χ`; `achi_add_achi_inv`
  `(a_χ + a_{χ̄})/2 = Z_χ` (χ primitive, GRH, `D1_used`, `D2_BW`, `|θ| < π/2`: the series must converge; the paper's
  standing hypotheses; without convergence the `tsum`s are junk `0`); the weighted identity `weighted_achi_eq`
  `∑_{χ mod q′} c(χ) a_{\overline{χ*}}(θ) = ∑_{χ mod q′} c(χ) Z_{χ*}(θ)` for every `c` with `c(χ̄) = c(χ)` (no sign
  condition needed), with `χ* = χ.primitiveCharacter`.
* Lemma 6.2(6) `lemma62_6`: `φ(q)^{-1} ∑_χ |τ(χ)| |S_{χ̄}(Y)| ≤ |Y|^{-1/2} g(q) Ẑ_q(|arg Y|)`, `Re Y > 0`, with
  `S_{χ̄}(Y) = ∑_{ρ∈𝒵((χ̄)*)} Γ(ρ)Y^{−ρ}` (the zero series `∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ` of
  Lemma 5.8); hypotheses GRH, `D1_used`, `D2_BW` (no `D1_BMOR`, no `L11_statement`).
  The paper's last step uses `g(q) ≤ √q` (P3b(3)); here `g(q)` is kept and `gq_le_sqrt` is separate;
  `lemma62_6_sqrt` is the combined form with `√q`.
-/
import Goldbach.Analytic.GaussSums
import Goldbach.Analytic.ZetaConj

open Complex Set Filter Topology

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-- The conductor of a character of nonzero level is nonzero (for `LFunction`, `achi` on `χ.primitiveCharacter`). -/
instance instNeZeroConductor {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : NeZero χ.conductor :=
  ⟨conductor_ne_zero χ⟩

variable {N : ℕ} [NeZero N]

/-! ## `L(s̄, χ̄) = conj L(s, χ)` -/

/-- **Lemma 6.2(2), first step**: `L(s̄, χ̄) = conj L(s, χ)` for `s ≠ 1`. -/
theorem LFunction_inv_conj (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) :
    LFunction χ⁻¹ (starRingEnd ℂ s) = starRingEnd ℂ (LFunction χ s) := by
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (LFunction χ (starRingEnd ℂ z))) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_conj_conj_iff.mpr <| differentiableAt_LFunction χ _
        (Or.inl ((map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hz))).differentiableWithinAt)
      isOpen_compl_singleton
  have hf_an : AnalyticOnNhd ℂ (LFunction χ⁻¹) {1}ᶜ :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (differentiableAt_LFunction χ⁻¹ z (Or.inl hz)).differentiableWithinAt)
      isOpen_compl_singleton
  have hgz (z : ℂ) (hz : 1 < z.re) :
      starRingEnd ℂ (LFunction χ (starRingEnd ℂ z)) = LFunction χ⁻¹ z := by
    rw [LFunction_eq_LSeries χ (by rwa [conj_re]), LFunction_eq_LSeries χ⁻¹ hz, LSeries, LSeries,
      conj_tsum]
    refine tsum_congr fun n => ?_
    simp only [LSeries.term]
    split_ifs
    · simp
    · rw [map_div₀, ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast,
        ← MulChar.star_apply', RCLike.star_def]
  have heq : EqOn (fun z ↦ starRingEnd ℂ (LFunction χ (starRingEnd ℂ z))) (LFunction χ⁻¹) {1}ᶜ :=
    hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
      (by simp : (2 : ℂ) ∈ _)
      (eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds (by simp)) hgz)
  have hs' : starRingEnd ℂ s ∈ ({1}ᶜ : Set ℂ) :=
    (map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hs
  have := heq hs'
  simp only [Complex.conj_conj] at this
  exact this.symm

/-! ## Multiplicities under conjugation -/

/-- The order of `z ↦ conj f(z̄)` at `ρ̄` is the order of `f` at `ρ`. -/
lemma analyticOrderAt_conj_comp {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) :
    analyticOrderAt (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ ρ) =
      analyticOrderAt f ρ := by
  by_cases htop : analyticOrderAt f ρ = ⊤
  · rw [htop]
    rw [analyticOrderAt_eq_top] at htop ⊢
    filter_upwards [(tendsto_conj_nhds ρ).eventually htop] with z hz
    simp [hz]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    have h : analyticOrderAt f ρ = n := hn.symm
    rw [h]
    have hfc : AnalyticAt ℂ (fun z => starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ ρ) :=
      analyticAt_conj_conj hf
    obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 h
    rw [hfc.analyticOrderAt_eq_natCast]
    refine ⟨starRingEnd ℂ ∘ g ∘ starRingEnd ℂ, by simpa using analyticAt_conj_conj hg,
      by simpa using hg0, ?_⟩
    filter_upwards [(tendsto_conj_nhds ρ).eventually hfg] with z hz
    simp only [smul_eq_mul] at hz ⊢
    rw [hz]
    simp [map_pow, map_sub]

/-- `m_{ρ̄}(χ̄) = m_ρ(χ)`. -/
theorem zeroMult_inv_conj (χ : DirichletCharacter ℂ N) (ρ : ℂ) :
    zeroMult χ⁻¹ (starRingEnd ℂ ρ) = zeroMult χ ρ := by
  unfold zeroMult
  simp only [Complex.conj_re]
  by_cases hs : 0 < ρ.re ∧ ρ.re < 1
  · have hρ1 : ρ ≠ 1 := fun e => by rw [e] at hs; simp at hs
    have hL := LFunction_inv_conj χ hρ1
    have hz : LFunction χ⁻¹ (starRingEnd ℂ ρ) = 0 ↔ LFunction χ ρ = 0 := by
      rw [hL, map_eq_zero]
    simp only [hs, true_and, hz]
    split_ifs with h0
    · have hev : LFunction χ⁻¹ =ᶠ[𝓝 (starRingEnd ℂ ρ)]
          fun z => starRingEnd ℂ (LFunction χ (starRingEnd ℂ z)) := by
        have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
        have hmem : starRingEnd ℂ ρ ∈ ({1}ᶜ : Set ℂ) :=
          (map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hρ1
        filter_upwards [hopen.mem_nhds hmem] with z hz
        have hz1 : starRingEnd ℂ z ≠ 1 := (map_ne_one_iff _ (starRingEnd ℂ).injective).mpr hz
        have := LFunction_inv_conj χ hz1
        simp only [Complex.conj_conj] at this
        exact this
      unfold analyticOrderNatAt
      rw [analyticOrderAt_congr hev, analyticOrderAt_conj_comp (analyticAt_LFunction (Or.inr hρ1))]
    · rfl
  · have h1 : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ LFunction χ⁻¹ (starRingEnd ℂ ρ) = 0) := fun h => hs ⟨h.1, h.2.1⟩
    have h2 : ¬ (0 < ρ.re ∧ ρ.re < 1 ∧ LFunction χ ρ = 0) := fun h => hs ⟨h.1, h.2.1⟩
    rw [if_neg h1, if_neg h2]

/-! ## Lemma 6.2(2) -/

/-- **Lemma 6.2(2)**: `a_{χ̄}(θ) = a_χ(−θ)` (no hypothesis). -/
theorem achi_inv (χ : DirichletCharacter ℂ N) (θ : ℝ) : achi χ⁻¹ θ = achi χ (-θ) := by
  let e : ℂ ≃ ℂ := ⟨starRingEnd ℂ, starRingEnd ℂ, fun z => Complex.conj_conj z, fun z => Complex.conj_conj z⟩
  unfold achi
  rw [← e.tsum_eq]
  refine tsum_congr fun σ => ?_
  simp only [e, Equiv.coe_fn_mk, zeroMult_inv_conj, Complex.conj_im, wTh_neg]

/-- **Lemma 6.2(2)**: `Z_{χ̄}(θ) = Z_χ(θ)` (no hypothesis). -/
theorem Zchi_inv (χ : DirichletCharacter ℂ N) (θ : ℝ) : Zchi χ⁻¹ θ = Zchi χ θ := by
  let e : ℂ ≃ ℂ := ⟨starRingEnd ℂ, starRingEnd ℂ, fun z => Complex.conj_conj z, fun z => Complex.conj_conj z⟩
  unfold Zchi
  rw [← e.tsum_eq]
  refine tsum_congr fun σ => ?_
  simp only [e, Equiv.coe_fn_mk, zeroMult_inv_conj, Complex.conj_im, WTh_neg_t]

/-- Under GRH, (D1), (D2), for χ primitive and `|θ| < π/2`, `∑_ρ m_ρ w_θ(γ)` converges. -/
theorem summable_mult_wTh (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    Summable fun ρ => zeroMult χ ρ * wTh θ ρ.im := by
  set Y : ℂ := Real.cos θ + Real.sin θ * I with hY
  have hθ' : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith [neg_abs_le θ], by
    linarith [le_abs_self θ]⟩
  have hYre : 0 < Y.re := by
    simp only [hY, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self, add_zero]
    exact Real.cos_pos_of_mem_Ioo hθ'
  have hY0 : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  have harg : arg Y = θ := by
    rw [hY]; push_cast
    exact arg_cos_add_sin_mul_I ⟨by linarith [hθ'.1, Real.pi_pos], by linarith [hθ'.2, Real.pi_pos]⟩
  have hnorm : ‖Y‖ = 1 := by
    rw [hY]; push_cast
    rw [← Complex.exp_mul_I, Complex.norm_exp_ofReal_mul_I]
  have hs := summable_zeroTerm hGRH hD1 hD2 hχ hYre
  simp only [norm_zeroTerm_eq_mult hGRH hY0, hnorm, Real.one_rpow, one_mul, harg] at hs
  exact hs

/-- **Lemma 6.2(2)**: `(a_χ(θ) + a_{χ̄}(θ))/2 = Z_χ(θ)` (χ primitive, GRH, (D1), (D2), `|θ| < π/2`). -/
theorem achi_add_achi_inv (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    (achi χ θ + achi χ⁻¹ θ) / 2 = Zchi χ θ := by
  rw [achi_inv]
  have hθn : |-θ| < Real.pi / 2 := by rwa [abs_neg]
  have h1 := summable_mult_wTh hGRH hD1 hD2 hχ hθ
  have h2 := summable_mult_wTh hGRH hD1 hD2 hχ hθn
  unfold achi Zchi
  rw [← h1.tsum_add h2, ← tsum_div_const]
  refine tsum_congr fun ρ => ?_
  rw [WTh_eq_avg, wTh_neg]
  ring

/-- `HEq` of two characters of equal levels inducing the same character. -/
lemma heq_of_changeLevel {a b : ℕ} (h : a = b) {ψ : DirichletCharacter ℂ a} {φ : DirichletCharacter ℂ b}
    (ha : a ∣ N) (hb : b ∣ N) (he : changeLevel ha ψ = changeLevel hb φ) : HEq ψ φ := by
  subst h
  exact heq_of_eq (changeLevel_injective ha he)

omit [NeZero N] in
lemma achi_heq {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) {ψ : DirichletCharacter ℂ a}
    {φ : DirichletCharacter ℂ b} (hψφ : HEq ψ φ) (θ : ℝ) : achi ψ θ = achi φ θ := by
  subst h
  rw [eq_of_heq hψφ]

/-- `(χ̄)* = \overline{χ*}` (P3b(4)): same `a`-sums. -/
theorem achi_primitive_inv (χ : DirichletCharacter ℂ N) (θ : ℝ) :
    achi (χ⁻¹).primitiveCharacter θ = achi (χ.primitiveCharacter)⁻¹ θ := by
  refine achi_heq (conductor_inv χ) (heq_of_changeLevel (conductor_inv χ) (conductor_dvd_level _)
    (conductor_dvd_level χ) ?_) θ
  rw [changeLevel_primitiveCharacter, map_inv, changeLevel_primitiveCharacter]

omit [NeZero N] in
/-- `(χ̄)*` is primitive. -/
theorem isPrimitive_primitive_inv (χ : DirichletCharacter ℂ N) :
    ((χ⁻¹).primitiveCharacter).IsPrimitive := primitiveCharacter_isPrimitive _

/-- **Lemma 6.2(2), weighted identity**: for every modulus `q′`, weights with `c(χ̄) = c(χ)` and `|θ| < π/2`
(GRH, (D1), (D2)): `∑_{χ mod q′} c(χ) a_{\overline{χ*}}(θ) = ∑_{χ mod q′} c(χ) Z_{χ*}(θ)`. -/
theorem weighted_achi_eq (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    (c : DirichletCharacter ℂ N → ℝ) (hc : ∀ χ, c χ⁻¹ = c χ) {θ : ℝ} (hθ : |θ| < Real.pi / 2) :
    ∑ χ : DirichletCharacter ℂ N, c χ * achi (χ.primitiveCharacter)⁻¹ θ =
      ∑ χ : DirichletCharacter ℂ N, c χ * Zchi χ.primitiveCharacter θ := by
  -- `A(θ) := ∑ c(χ) a_{χ*}(θ)` is even in θ
  have hA : ∀ t : ℝ, ∑ χ : DirichletCharacter ℂ N, c χ * achi χ.primitiveCharacter (-t) =
      ∑ χ : DirichletCharacter ℂ N, c χ * achi χ.primitiveCharacter t := by
    intro t
    rw [← Fintype.sum_equiv (Equiv.inv _) (fun χ => c χ⁻¹ * achi (χ⁻¹).primitiveCharacter (-t)) _
      (fun χ => rfl)]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [hc, achi_primitive_inv, achi_inv, neg_neg]
  have hL : ∑ χ : DirichletCharacter ℂ N, c χ * achi (χ.primitiveCharacter)⁻¹ θ =
      ∑ χ : DirichletCharacter ℂ N, c χ * achi χ.primitiveCharacter (-θ) := by
    simp only [achi_inv]
  rw [hL]
  have h2 : ∑ χ : DirichletCharacter ℂ N, c χ * achi χ.primitiveCharacter (-θ) =
      (∑ χ : DirichletCharacter ℂ N, c χ * achi χ.primitiveCharacter θ +
        ∑ χ : DirichletCharacter ℂ N, c χ * achi χ.primitiveCharacter (-θ)) / 2 := by
    rw [hA θ]; ring
  rw [h2, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← achi_add_achi_inv hGRH hD1 hD2 (primitiveCharacter_isPrimitive χ) hθ, achi_inv]
  ring

/-! ## Lemma 6.2(6) -/

/-- **Lemma 6.2(6)**: under GRH, (D1), (D2), for `q ≥ 1` and `Re Y > 0`,
`φ(q)^{-1} ∑_{χ mod q} |τ(χ)| |S_{χ̄}(Y)| ≤ |Y|^{-1/2} g(q) Ẑ_q(|arg Y|)`,
`S_{χ̄}(Y) = ∑_{ρ ∈ 𝒵((χ̄)*)} Γ(ρ) Y^{-ρ}`. -/
theorem lemma62_6 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {Y : ℂ} (hYre : 0 < Y.re) :
    (Nat.totient N : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        ‖tau χ‖ * ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖ ≤
      ‖Y‖ ^ (-(1 / 2 : ℝ)) * gq N * Zhat N |arg Y| := by
  have hθ : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYre)
  have hφ : (0 : ℝ) < Nat.totient N := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hYp : 0 ≤ ‖Y‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  -- (1) and P3b(4)
  have h1 : ∀ χ : DirichletCharacter ℂ N, ‖tau χ‖ * ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖ ≤
      ‖Y‖ ^ (-(1 / 2 : ℝ)) * (‖tau χ‖ * achi (χ.primitiveCharacter)⁻¹ (arg Y)) := by
    intro χ
    have := norm_zeroSum_le hGRH hD1 hD2 (isPrimitive_primitive_inv χ) hYre
    rw [achi_primitive_inv] at this
    calc _ ≤ ‖tau χ‖ * (‖Y‖ ^ (-(1 / 2 : ℝ)) * achi (χ.primitiveCharacter)⁻¹ (arg Y)) :=
          mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = _ := by ring
  -- (2) with `c(χ) = |τ(χ)|`, then (5)
  have h2 := weighted_achi_eq hGRH hD1 hD2 (fun χ : DirichletCharacter ℂ N => ‖tau χ‖) norm_tau_inv hθ
  have h3 : ∀ χ : DirichletCharacter ℂ N, ‖tau χ‖ * Zchi χ.primitiveCharacter (arg Y) ≤
      ‖tau χ‖ * Zhat N |arg Y| := by
    intro χ
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Zchi_le_Zhat hD1 hD2 (primitiveCharacter_isPrimitive χ)
      (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) (conductor_dvd_level χ)) hθ
  calc (Nat.totient N : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        ‖tau χ‖ * ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖
      ≤ (Nat.totient N : ℝ)⁻¹ * (‖Y‖ ^ (-(1 / 2 : ℝ)) *
          ∑ χ : DirichletCharacter ℂ N, ‖tau χ‖ * achi (χ.primitiveCharacter)⁻¹ (arg Y)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hφ.le)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun χ _ => h1 χ
    _ = (Nat.totient N : ℝ)⁻¹ * (‖Y‖ ^ (-(1 / 2 : ℝ)) *
          ∑ χ : DirichletCharacter ℂ N, ‖tau χ‖ * Zchi χ.primitiveCharacter (arg Y)) := by rw [h2]
    _ ≤ (Nat.totient N : ℝ)⁻¹ * (‖Y‖ ^ (-(1 / 2 : ℝ)) *
          ∑ χ : DirichletCharacter ℂ N, ‖tau χ‖ * Zhat N |arg Y|) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun χ _ => h3 χ) hYp) (inv_nonneg.2 hφ.le)
    _ = ‖Y‖ ^ (-(1 / 2 : ℝ)) * gq N * Zhat N |arg Y| := by
        unfold gq; rw [← Finset.sum_mul]; ring

/-- **Lemma 6.2(6)** with `g(q) ≤ √q` (P3b(3)): `… ≤ |Y|^{-1/2} √q Ẑ_q(|arg Y|)`. -/
theorem lemma62_6_sqrt (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {Y : ℂ} (hYre : 0 < Y.re) :
    (Nat.totient N : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ N,
        ‖tau χ‖ * ‖∑' ρ, zeroTerm (χ⁻¹).primitiveCharacter Y ρ‖ ≤
      ‖Y‖ ^ (-(1 / 2 : ℝ)) * √(N : ℝ) * Zhat N |arg Y| := by
  have hθ : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYre)
  have hZ : 0 ≤ Zhat N |arg Y| :=
    le_max_of_le_left (by
      unfold ZplusZeta
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
      exact mul_nonneg (mWp_nonneg (le_of_lt ht) (by rw [abs_abs]; linarith)) (by
        have := Cert.Box.NplusZeta_nonneg t; linarith))
  refine (lemma62_6 hGRH hD1 hD2 hYre).trans ?_
  have hYp : 0 ≤ ‖Y‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  gcongr
  exact gq_le_sqrt N

end

end Goldbach.Analytic
