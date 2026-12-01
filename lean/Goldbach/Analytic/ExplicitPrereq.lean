/-
Faz 5 M3, prerequisites of the explicit formula (paper Lemma 5.8 = `lem:P3c`, Lemma 5.9 =
`lem:P3cstar`; notes `lemmas_4c_part1.md` P3c steps 1–3, `lemmas_4c_part3.md` §1 P3c* steps 1–2).
Items of `reviews/2026-11-27_critic_M1.md`:
* Ö3: Lemma Z(2) and Z(4) on the wider strip `-1 < Re s` (open neighbourhood of the rectangle);
* K7: `(nY)^{-s} = n^{-s} Y^{-s}` for `n ≥ 1`, `Y ≠ 0`;
* Ö2: residue limits of `F(s) = -(L'/L)(s,χ) Γ(s) Y^{-s}` (`explicitIntegrand`): at a zero `ρ`
  (`-m_ρ Γ(ρ) Y^{-ρ}`), at `s = 1` for `q = 1` (`Y⁻¹`, via `zetaResidueFun`), at `s = 0`
  (`R₀ := lim_{s→0} s (F(s) + m/s²)`, `m` the order of `L(·,χ)` at `0`);
* P3c*(1): `R₀(χ,Y) = R₀(χ,1) + m log Y`, and `m = 1` iff `q > 1` and `χ` even (else `m = 0`).
-/
import Goldbach.Analytic.ResiduePoles2
import Goldbach.Analytic.ZerosStrip
import Goldbach.Analytic.ZeroSets
import Goldbach.Analytic.AbelContinuation

open Complex Set Filter Topology

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-! ### Ö3: Lemma Z on `-1 < Re s` -/

lemma gammaFactor_eq_zero_iff_wide {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h1 : -1 < s.re) (h2 : s.re ≤ 0) :
    gammaFactor χ s = 0 ↔ χ.Even ∧ s = 0 := by
  unfold gammaFactor
  split_ifs with he
  · rw [Gammaℝ_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨he, ?_⟩
      have hre := congrArg re hn
      simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
        sub_zero] at hre
      have hn0 : (n : ℝ) < 1 := by linarith
      have : n = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hn0)
      rw [hn, this]; simp
    · rintro ⟨-, rfl⟩; exact ⟨0, by simp⟩
  · simp only [he, false_and, iff_false]
    intro h
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.1 h
    have hre := congrArg re hn
    simp only [add_re, one_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
      mul_zero, sub_zero] at hre
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

variable {N : ℕ} [NeZero N]

/-- **Lemma Z(2) on `-1 < Re s ≤ 0`** (Ö3): `L(s,χ) = 0` iff `N ≠ 1`, `χ` even and `s = 0`. -/
theorem lemmaZ_2_zeros_wide {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (h1 : -1 < s.re) (h2 : s.re ≤ 0) :
    LFunction χ s = 0 ↔ N ≠ 1 ∧ χ.Even ∧ s = 0 := by
  by_cases hc : s ≠ 0 ∨ N ≠ 1
  · rw [LFunction_eq_zero_iff_gammaFactor_of_re_nonpos hχ h2 hc,
      gammaFactor_eq_zero_iff_wide χ h1 h2]
    constructor
    · rintro ⟨he, rfl⟩
      exact ⟨hc.resolve_left (not_not.2 rfl), he, rfl⟩
    · rintro ⟨-, he, hs⟩; exact ⟨he, hs⟩
  · push Not at hc
    obtain ⟨rfl, hN⟩ := hc
    subst hN
    simp only [LFunction_modOne_eq, riemannZeta_zero, ne_eq, not_true_eq_false, false_and,
      iff_false]
    norm_num

/-- **Lemma Z(4), zeros, on `-1 < Re s`** (Ö3). -/
theorem lemmaZ_4_zero_mem_wide {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (h1 : -1 < s.re) (h0 : s ≠ 0) (hpole : N = 1 → s ≠ 1) (hz : LFunction χ s = 0) :
    0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra h; push Not at h
    have := (lemmaZ_2_zeros_wide hχ h1 h).1 hz
    exact h0 this.2.2
  · by_contra h; push Not at h
    refine lemmaZ_1 χ h ?_ hz
    by_cases hN : N = 1
    · exact Or.inr (hpole hN)
    · exact Or.inl (ne_one_of_isPrimitive hχ hN)

/-- `L(·,χ)` is analytic at every `s ≠ 1` (and everywhere if `N ≠ 1`, χ primitive). -/
lemma analyticAt_LFunction_of {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (hpole : N = 1 → s ≠ 1) : AnalyticAt ℂ (LFunction χ) s := by
  by_cases hN : N = 1
  · exact analyticAt_LFunction (Or.inr (hpole hN))
  · exact analyticAt_LFunction (Or.inl (ne_one_of_isPrimitive hχ hN))

/-- **Lemma Z(4), holomorphy, on `-1 < Re s`** (Ö3): `F` is holomorphic at every `s` with
`-1 < Re s`, `s ≠ 0`, `s ≠ 1` (if `N = 1`) and `L(s,χ) ≠ 0`. -/
theorem lemmaZ_4_differentiableAt_wide {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {Y : ℂ}
    (hY : Y ≠ 0) {s : ℂ} (h1 : -1 < s.re) (h0 : s ≠ 0) (hpole : N = 1 → s ≠ 1)
    (hL : LFunction χ s ≠ 0) : DifferentiableAt ℂ (explicitIntegrand χ Y) s := by
  have hA := analyticAt_LFunction_of hχ hpole
  have hLs : DifferentiableAt ℂ (LFunction χ) s := hA.differentiableAt
  have hdL : DifferentiableAt ℂ (deriv (LFunction χ)) s := hA.deriv.differentiableAt
  have hΓ : DifferentiableAt ℂ Gamma s := by
    refine differentiableAt_Gamma _ fun m hm => ?_
    rcases Nat.eq_zero_or_pos m with h | h
    · exact h0 (by rw [hm, h]; simp)
    · have := congrArg re hm
      simp only [neg_re, natCast_re] at this
      have : (1 : ℝ) ≤ m := by exact_mod_cast h
      linarith
  unfold explicitIntegrand
  refine ((hdL.div hLs hL).neg.mul hΓ).mul ?_
  exact (differentiableAt_id.neg).const_cpow (Or.inl hY)

/-! ### K7: `(nY)^{-s} = n^{-s} Y^{-s}` -/

/-- **K7.** For `n ≥ 1` and `Y ≠ 0`: `(nY)^s = n^s Y^s` (principal branches;
`log(nY) = log n + log Y` because `n > 0`). -/
theorem natCast_mul_cpow {n : ℕ} (hn : 0 < n) {Y : ℂ} (hY : Y ≠ 0) (s : ℂ) :
    ((n : ℂ) * Y) ^ s = (n : ℂ) ^ s * Y ^ s := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnY : (n : ℂ) * Y ≠ 0 := mul_ne_zero hn0 hY
  have hlog : log ((n : ℂ) * Y) = log (n : ℂ) + log Y := by
    have e : (n : ℂ) * Y = Y * ((n : ℝ) : ℂ) := by push_cast; ring
    rw [e, log_mul_ofReal _ hn' _ hY, ofReal_log hn'.le]
    push_cast; ring
  rw [cpow_def_of_ne_zero hnY, cpow_def_of_ne_zero hn0, cpow_def_of_ne_zero hY, hlog, add_mul,
    exp_add]

/-- K7 in the form used in P3c, step 1: `(nY)^{-s} = n^{-s} Y^{-s}`. -/
theorem natCast_mul_cpow_neg {n : ℕ} (hn : 0 < n) {Y : ℂ} (hY : Y ≠ 0) (s : ℂ) :
    ((n : ℂ) * Y) ^ (-s) = (n : ℂ) ^ (-s) * Y ^ (-s) :=
  natCast_mul_cpow hn hY (-s)

/-! ### Ö2: local form of `f'/f` at a zero of finite order -/

/-- If `f = (z - p)^n g` near `p` with `g` analytic and `g p ≠ 0`, then near `p` (punctured)
`f'/f = n/(u - p) + g'/g`. -/
lemma logDeriv_eq_of_order {f g : ℂ → ℂ} {p : ℂ} (n : ℕ) (hga : AnalyticAt ℂ g p)
    (hg0 : g p ≠ 0) (hfg : ∀ᶠ z in 𝓝 p, f z = (z - p) ^ n • g z) :
    ∀ᶠ u in 𝓝[≠] p, deriv f u / f u = n * (u - p)⁻¹ + deriv g u / g u := by
  have hfg' : f =ᶠ[𝓝 p] fun z => (z - p) ^ n • g z := hfg
  have hgne : ∀ᶠ u in 𝓝 p, g u ≠ 0 := hga.continuousAt.eventually_ne hg0
  have hgan : ∀ᶠ u in 𝓝 p, AnalyticAt ℂ g u := hga.eventually_analyticAt
  filter_upwards [nhdsWithin_le_nhds hgne, nhdsWithin_le_nhds hgan,
    nhdsWithin_le_nhds hfg'.eventuallyEq_nhds, self_mem_nhdsWithin] with u hgu hgau hfu hu
  have hu' : u - p ≠ 0 := sub_ne_zero.2 hu
  have hd : deriv f u = n * (u - p) ^ (n - 1) * g u + (u - p) ^ n * deriv g u := by
    rw [hfu.deriv_eq]
    have h1 : HasDerivAt (fun z : ℂ => (z - p) ^ n) (n * (u - p) ^ (n - 1)) u := by
      simpa using ((hasDerivAt_id' u).sub_const p).fun_pow n
    have := h1.fun_mul hgau.differentiableAt.hasDerivAt
    simpa [smul_eq_mul] using this.deriv
  have hfu' : f u = (u - p) ^ n * g u := by simpa [smul_eq_mul] using hfu.self_of_nhds
  rw [hd, hfu']
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

/-! ### Ö2: residues of `F` -/

/-- `Γ` is continuous at every `s` with `0 < Re s`. -/
lemma continuousAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) : ContinuousAt Gamma s := by
  refine (differentiableAt_Gamma _ fun m hm => ?_).continuousAt
  have := congrArg re hm
  simp only [neg_re, natCast_re] at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- `u ↦ Γ(u) Y^{-u}` is continuous at every `s` with `0 < Re s` (any `Y`). -/
lemma continuousAt_Gamma_mul_cpow {Y s : ℂ} (hs : 0 < s.re) :
    ContinuousAt (fun u => Gamma u * Y ^ (-u)) s := by
  refine (continuousAt_Gamma_of_re_pos hs).mul ?_
  by_cases hY : Y = 0
  · subst hY
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hs0] with u hu
    rw [zero_cpow (neg_ne_zero.2 hu)]
  · exact (continuous_neg.const_cpow (Or.inl hY)).continuousAt

/-- **Residue at a zero** (paper Lemma 5.8, proof, "Residues"): for `ρ` with `0 < Re ρ < 1`,
`(u - ρ) F(u) → -m_ρ Γ(ρ) Y^{-ρ}`, `m_ρ` the order of `L(·,χ)` at `ρ` (`0` if `L(ρ) ≠ 0`). -/
theorem tendsto_residue_rho {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (Y : ℂ) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    Tendsto (fun u => (u - ρ) * explicitIntegrand χ Y u) (𝓝[≠] ρ)
      (𝓝 (-(analyticOrderNatAt (LFunction χ) ρ : ℂ) * Gamma ρ * Y ^ (-ρ))) := by
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at h1; simp at h1
  have hA := analyticAt_LFunction_of hχ (s := ρ) (fun _ => hρ1)
  have hL := tendsto_sub_mul_logDeriv hA (analyticOrderAt_LFunction_ne_top hχ h1)
  have hc := continuousAt_Gamma_mul_cpow (Y := Y) h0
  have := (hL.neg).mul (hc.tendsto.mono_left nhdsWithin_le_nhds)
  have e : -(analyticOrderNatAt (LFunction χ) ρ : ℂ) * Gamma ρ * Y ^ (-ρ) =
      -(analyticOrderNatAt (LFunction χ) ρ : ℂ) * (Gamma ρ * Y ^ (-ρ)) := by ring
  rw [e]
  refine this.congr' (Eventually.of_forall fun u => ?_)
  simp only [explicitIntegrand]; ring

/-- `ζ = Z/(s-1)` near any `s ≠ 1`, `Z = zetaResidueFun`. -/
lemma riemannZeta_eventuallyEq {u : ℂ} (hu : u ≠ 1) :
    riemannZeta =ᶠ[𝓝 u] fun v => zetaResidueFun v / (v - 1) := by
  filter_upwards [isOpen_compl_singleton.mem_nhds hu] with v hv
  have hv1 : v - 1 ≠ 0 := sub_ne_zero.2 hv
  simp only [zetaResidueFun, Function.update_of_ne hv]
  field_simp

/-- **Residue at `s = 1`** (`q = 1`): `(u - 1) F(u) → Γ(1) Y^{-1} = Y^{-1}`. -/
theorem tendsto_residue_one (χ : DirichletCharacter ℂ 1) (Y : ℂ) :
    Tendsto (fun u => (u - 1) * explicitIntegrand χ Y u) (𝓝[≠] 1) (𝓝 (Y ^ (-(1 : ℂ)))) := by
  set Z := zetaResidueFun with hZ
  have hZd : Differentiable ℂ Z := differentiable_zetaResidueFun
  have hZ1 : Z 1 = 1 := by simp [hZ, zetaResidueFun]
  have hZne : ∀ᶠ u in 𝓝 (1 : ℂ), Z u ≠ 0 :=
    hZd.continuous.continuousAt.eventually_ne (by rw [hZ1]; exact one_ne_zero)
  -- `(u - 1) (-ζ'/ζ)(u) = 1 - (u - 1) Z'(u)/Z(u)` for `u ≠ 1` near `1`
  have hE : ∀ᶠ u in 𝓝[≠] (1 : ℂ), (u - 1) * (-(deriv riemannZeta u / riemannZeta u)) =
      1 - (u - 1) * (deriv Z u / Z u) := by
    filter_upwards [nhdsWithin_le_nhds hZne, self_mem_nhdsWithin] with u hZu hu
    have hu1 : u - 1 ≠ 0 := sub_ne_zero.2 hu
    have hd : HasDerivAt (fun v => Z v / (v - 1)) ((deriv Z u * (u - 1) - Z u * 1) / (u - 1) ^ 2)
        u := (hZd u).hasDerivAt.div ((hasDerivAt_id u).sub_const 1) hu1
    rw [(riemannZeta_eventuallyEq hu).deriv_eq, hd.deriv,
      (riemannZeta_eventuallyEq hu).self_of_nhds]
    simp only [← hZ]
    field_simp
    ring
  have hlim : Tendsto (fun u => 1 - (u - 1) * (deriv Z u / Z u)) (𝓝[≠] (1 : ℂ)) (𝓝 1) := by
    have hc : ContinuousAt (fun u => 1 - (u - 1) * (deriv Z u / Z u)) 1 :=
      continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul
        ((hZd.analyticAt 1).deriv.continuousAt.div hZd.continuous.continuousAt
          (by rw [hZ1]; exact one_ne_zero)))
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun u => (u - 1) * (-(deriv riemannZeta u / riemannZeta u)))
      (𝓝[≠] (1 : ℂ)) (𝓝 1) := hlim.congr' (EventuallyEq.symm hE)
  have hc2 := continuousAt_Gamma_mul_cpow (Y := Y) (s := 1) (by simp)
  have := hlim'.mul (hc2.tendsto.mono_left nhdsWithin_le_nhds)
  rw [Gamma_one, one_mul, one_mul] at this
  refine this.congr' (Eventually.of_forall fun u => ?_)
  simp only [explicitIntegrand, LFunction_modOne_eq]
  ring

/-- The order `m` of `L(·,χ)` at `s = 0` (paper: `m = 𝟙^ev(χ)`). -/
def ordZero (χ : DirichletCharacter ℂ N) : ℕ := analyticOrderNatAt (LFunction χ) 0

open Classical in
/-- `m = 1` if `N ≠ 1` and `χ` is even, otherwise `m = 0` (χ primitive; Lemma Z(2)). -/
theorem ordZero_eq {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ordZero χ = if N ≠ 1 ∧ χ.Even then 1 else 0 := by
  have hA := analyticAt_LFunction_of hχ (s := 0) (fun _ => zero_ne_one)
  split_ifs with h
  · have := lemmaZ_2_simple_zero hχ h.1 h.2
    simp [ordZero, analyticOrderNatAt, this]
  · have hL : LFunction χ 0 ≠ 0 := by
      intro h0
      have := (lemmaZ_2_zeros hχ (by simp; norm_num) (by simp)).1 h0
      exact h ⟨this.1, this.2.1⟩
    have := hA.analyticOrderAt_eq_zero.2 hL
    simp [ordZero, analyticOrderNatAt, this]

/-- `φ_Y(u) = Γ(u+1) Y^{-u}` has derivative `Γ'(1) - log Y` at `0` (`Y ≠ 0`). -/
lemma hasDerivAt_phi {Y : ℂ} (hY : Y ≠ 0) :
    HasDerivAt (fun u => Gamma (u + 1) * Y ^ (-u)) (deriv Gamma 1 - log Y) 0 := by
  have hG : HasDerivAt (fun u => Gamma (u + 1)) (deriv Gamma 1) 0 := by
    have h1 : DifferentiableAt ℂ Gamma (0 + 1) := by
      refine differentiableAt_Gamma _ fun m hm => ?_
      have := congrArg re hm
      simp only [zero_add, one_re, neg_re, natCast_re] at this
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have := h1.hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).add_const 1)
    simp only [zero_add, mul_one] at this
    exact this
  have hP : HasDerivAt (fun u : ℂ => Y ^ (-u)) (Y ^ (-(0 : ℂ)) * log Y * (-1)) 0 :=
    ((hasDerivAt_id (0 : ℂ)).neg).const_cpow (Or.inl hY)
  convert hG.mul hP using 1
  simp [Gamma_one]
  ring

/-- **Residue at `s = 0`, explicit limit.** There is `H`, analytic at `0`, `H(0) ≠ 0`, with
`L = s^m H` near `0`, such that for every `Y ≠ 0`
`s (F(s) + m/s²) → -m (Γ'(1) - log Y) - H'(0)/H(0)` as `s → 0`, `s ≠ 0`. -/
theorem tendsto_residue_zero_explicit {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 ≠ 0 ∧ ∀ Y : ℂ, Y ≠ 0 →
      Tendsto (fun u => u * (explicitIntegrand χ Y u + (ordZero χ : ℂ) * (u ^ 2)⁻¹)) (𝓝[≠] 0)
        (𝓝 (-(ordZero χ : ℂ) * (deriv Gamma 1 - log Y) - deriv H 0 / H 0)) := by
  have hA := analyticAt_LFunction_of hχ (s := 0) (fun _ => zero_ne_one)
  have hne := analyticOrderAt_LFunction_ne_top hχ (ρ := 0) (by simp)
  obtain ⟨H, hHa, hH0, hLH⟩ := (hA.analyticOrderNatAt_eq_iff hne (n := ordZero χ)).1 rfl
  refine ⟨H, hHa, hH0, fun Y hY => ?_⟩
  have hlog := logDeriv_eq_of_order (ordZero χ) hHa hH0 hLH
  set m : ℂ := (ordZero χ : ℂ)
  set φ : ℂ → ℂ := fun u => Gamma (u + 1) * Y ^ (-u) with hφ
  have hφ0 : φ 0 = 1 := by simp [hφ]
  have hslope := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_phi hY))
  have hHc : ContinuousAt (fun u => deriv H u / H u * φ u) 0 :=
    (hHa.deriv.continuousAt.div hHa.continuousAt hH0).mul
      (hasDerivAt_phi hY).differentiableAt.continuousAt
  have hT := (hslope.const_mul (-m)).sub (hHc.tendsto.mono_left nhdsWithin_le_nhds)
  simp only [hφ0, mul_one] at hT
  refine hT.congr' ?_
  filter_upwards [hlog, self_mem_nhdsWithin] with u hu hu0
  have hu0' : u ≠ 0 := hu0
  have hΓ : Gamma (u + 1) = u * Gamma u := Gamma_add_one u hu0'
  simp only [sub_zero] at hu
  have h01 : Gamma (0 + 1) * Y ^ (-(0 : ℂ)) = 1 := by simp
  have hφu : φ u = u * Gamma u * Y ^ (-u) := by simp only [hφ, hΓ]
  simp only [explicitIntegrand, hu, slope_def_field, sub_zero, h01, hΓ, hφu]
  field_simp
  ring

/-- **`R₀(χ, Y)`** (paper Lemma 5.8(2)): the residue of `F` at `s = 0`, defined as
`lim_{s→0} s (F(s) + m/s²)` (`m` = `ordZero χ`, the coefficient of `s⁻²` in `F` being `-m`). -/
def R0 (χ : DirichletCharacter ℂ N) (Y : ℂ) : ℂ :=
  limUnder (𝓝[≠] (0 : ℂ)) fun u => u * (explicitIntegrand χ Y u + (ordZero χ : ℂ) * (u ^ 2)⁻¹)

/-- The limit defining `R₀(χ,Y)` exists (`Y ≠ 0`). -/
theorem tendsto_R0 {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {Y : ℂ} (hY : Y ≠ 0) :
    Tendsto (fun u => u * (explicitIntegrand χ Y u + (ordZero χ : ℂ) * (u ^ 2)⁻¹)) (𝓝[≠] 0)
      (𝓝 (R0 χ Y)) := by
  obtain ⟨H, -, -, hT⟩ := tendsto_residue_zero_explicit hχ
  exact tendsto_nhds_limUnder ⟨_, hT Y hY⟩

/-- **Lemma 5.9(1) (P3c*(1))**: `R₀(χ, Y) = R₀(χ, 1) + m log Y` for every `Y ≠ 0`
(paper: `Re Y > 0`), `m = 𝟙^ev(χ)` (`ordZero_eq`). -/
theorem R0_eq_R0_one_add {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {Y : ℂ} (hY : Y ≠ 0) :
    R0 χ Y = R0 χ 1 + (ordZero χ : ℂ) * log Y := by
  obtain ⟨H, -, -, hT⟩ := tendsto_residue_zero_explicit hχ
  have e1 := tendsto_nhds_unique (tendsto_R0 hχ hY) (hT Y hY)
  have e2 := tendsto_nhds_unique (tendsto_R0 hχ one_ne_zero) (hT 1 one_ne_zero)
  rw [e1, e2, log_one]
  ring

/-- Ö1+Ö2 combined at `s = 0`, in the form required by `rectIntegral_eq_of_poles2`, with
`a₀ = -m`: `(u - 0)(F(u) - (-m)(u - 0)⁻²) → R₀(χ,Y)`. -/
theorem tendsto_residue_origin {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {Y : ℂ}
    (hY : Y ≠ 0) :
    Tendsto (fun u => (u - 0) * (explicitIntegrand χ Y u - (-(ordZero χ : ℂ)) * ((u - 0) ^ 2)⁻¹))
      (𝓝[≠] 0) (𝓝 (R0 χ Y)) := by
  refine (tendsto_R0 hχ hY).congr' (Eventually.of_forall fun u => ?_)
  simp only [sub_zero]; ring

end

end Goldbach.Analytic
