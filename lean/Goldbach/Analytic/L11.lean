/-
Faz 5 M3b. Paper Lemma 5.5 (`lem:L11`): for χ primitive of conductor `q ≥ 1` and every real `t`,
`L(-1/2+it, χ) ≠ 0` and `|L'/L(-1/2+it, χ)| ≤ log(q(|t|+2)) + c_{L11}`,
`c_{L11} = c_Λ + log π + π/2 + 76/27` (`Cert.Sharp.cL11`). Main result: `L11_statement_holds`.

Proof (as in the paper):
* logarithmic derivative of the functional equation (Mathlib `IsPrimitive.completedLFunction_one_sub`
  for `χ⁻¹`, `L = Λ / gammaFactor`): on `-1 < Re s < 0`,
  `L'/L(s,χ) = -L'/L(1-s,χ̄) - log q + log π - ψ((1-s+a)/2)/2 - ψ((s+a)/2)/2`
  (`logDeriv_LFunction_neg_half_eq`; `a = 0` for even, `1` for odd χ, `parA`);
* `|L'/L(w,χ̄)| ≤ c_Λ` on `Re w = 3/2` (`norm_logDeriv_LFunction_three_halves_le`);
* the digamma bound `norm_digamma_le` (`DigammaBound.lean`; `1/(8σ²)` in place of the paper's
  `1/(12σ²)`), at `σ ∈ {1/4, 5/4}` (odd χ) and `σ = 3/4` (even χ, after `ψ(z) = ψ(z+1) - 1/z`).
  For `σ = 3/4` the bound `|log|w|| ≤ log(|t|+2) - log(3/2)` (instead of the paper's
  `≤ log(|t|+2)`) absorbs the weaker `1/(8σ²)`: even χ gives `2 + 8/9 - log(3/2) ≤ 76/27`, odd χ gives
  `log 2 / 2 + 2 + 6/25 ≤ 76/27`.
-/
import Goldbach.Analytic.DigammaBound
import Goldbach.Analytic.CertBridges

open Complex Set Filter Topology

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-! ### The Gamma factor -/

open scoped Classical in
/-- The parity shift `a` (`0` for even χ, `1` otherwise), as a complex number. -/
def parA {N : ℕ} (χ : DirichletCharacter ℂ N) : ℂ := if χ.Even then 0 else 1

lemma gammaFactor_eq_Gammaℝ_add {N : ℕ} (χ : DirichletCharacter ℂ N) :
    gammaFactor χ = fun s => Gammaℝ (s + parA χ) := by
  funext s
  unfold gammaFactor parA
  split_ifs <;> simp

lemma even_inv_iff {N : ℕ} (χ : DirichletCharacter ℂ N) : χ⁻¹.Even ↔ χ.Even := by
  unfold DirichletCharacter.Even
  rw [MulChar.inv_apply_eq_inv', inv_eq_one]

lemma parA_inv {N : ℕ} (χ : DirichletCharacter ℂ N) : parA χ⁻¹ = parA χ := by
  unfold parA; rw [even_inv_iff]

lemma pi_cpow_ne_zero (x : ℂ) : ((Real.pi : ℝ) : ℂ) ^ x ≠ 0 := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)]; exact exp_ne_zero _

lemma Gammaℝ_ne_zero_of {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) : Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_def]; exact mul_ne_zero (pi_cpow_ne_zero _) (Gamma_ne_zero hs)

lemma hasDerivAt_neg_half (s : ℂ) : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) s :=
  ((hasDerivAt_id' s).neg).div_const 2

lemma hasDerivAt_half (s : ℂ) : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) s :=
  (hasDerivAt_id' s).div_const 2

lemma differentiableAt_Gammaℝ_of {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    DifferentiableAt ℂ Gammaℝ s := by
  have e : Gammaℝ = fun z => ((Real.pi : ℝ) : ℂ) ^ (-z / 2) * Gamma (z / 2) := funext Gammaℝ_def
  rw [e]
  exact ((hasDerivAt_neg_half s).differentiableAt.const_cpow
      (Or.inl (ofReal_ne_zero.2 Real.pi_ne_zero))).mul
    ((differentiableAt_Gamma (s / 2) hs).comp s (hasDerivAt_half s).differentiableAt)

/-- `Γ_ℝ'/Γ_ℝ(s) = -(log π)/2 + ψ(s/2)/2`. -/
lemma logDeriv_Gammaℝ {s : ℂ} (hs : ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) :
    logDeriv Gammaℝ s = -((Real.log Real.pi : ℝ) : ℂ) / 2 + digamma (s / 2) / 2 := by
  have e : Gammaℝ = fun z => ((Real.pi : ℝ) : ℂ) ^ (-z / 2) * Gamma (z / 2) := funext Gammaℝ_def
  have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hc := (hasDerivAt_neg_half s).const_cpow (c := ((Real.pi : ℝ) : ℂ)) (Or.inl hπ)
  have hdG : DifferentiableAt ℂ (fun z : ℂ => Gamma (z / 2)) s :=
    (differentiableAt_Gamma (s / 2) hs).comp s (hasDerivAt_half s).differentiableAt
  rw [e, logDeriv_fun_mul (f := fun z : ℂ => ((Real.pi : ℝ) : ℂ) ^ (-z / 2))
    (g := fun z : ℂ => Gamma (z / 2)) s (pi_cpow_ne_zero _) (Gamma_ne_zero hs) hc.differentiableAt hdG,
    (hasDerivAt_half s).logDeriv_Gamma hs, logDeriv_apply, hc.deriv,
    ← ofReal_log Real.pi_pos.le]
  have hpc := pi_cpow_ne_zero (-s / 2)
  field_simp

lemma logDeriv_gammaFactor {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : ∀ m : ℕ, (s + parA χ) / 2 ≠ -(m : ℂ)) :
    logDeriv (gammaFactor χ) s =
      -((Real.log Real.pi : ℝ) : ℂ) / 2 + digamma ((s + parA χ) / 2) / 2 := by
  rw [gammaFactor_eq_Gammaℝ_add]
  have hadd : HasDerivAt (fun z : ℂ => z + parA χ) 1 s := (hasDerivAt_id' s).add_const _
  have := logDeriv_comp (f := Gammaℝ) (g := fun z : ℂ => z + parA χ) (x := s)
    (differentiableAt_Gammaℝ_of hs) hadd.differentiableAt
  rw [show (fun s => Gammaℝ (s + parA χ)) = Gammaℝ ∘ (fun z : ℂ => z + parA χ) from rfl, this,
    hadd.deriv, mul_one, logDeriv_Gammaℝ hs]

lemma differentiableAt_gammaFactor {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : ∀ m : ℕ, (s + parA χ) / 2 ≠ -(m : ℂ)) : DifferentiableAt ℂ (gammaFactor χ) s := by
  rw [gammaFactor_eq_Gammaℝ_add]
  exact (differentiableAt_Gammaℝ_of hs).comp s ((hasDerivAt_id' s).add_const _).differentiableAt

lemma gammaFactor_ne_zero_of {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : ∀ m : ℕ, (s + parA χ) / 2 ≠ -(m : ℂ)) : gammaFactor χ s ≠ 0 := by
  rw [gammaFactor_eq_Gammaℝ_add]; exact Gammaℝ_ne_zero_of hs

/-- A point with `-1 < Re w` and `Re w ≠ 0` is not a non-positive integer. -/
lemma not_neg_nat_of_re {w : ℂ} (h1 : -1 < w.re) (h0 : w.re ≠ 0) : ∀ m : ℕ, w ≠ -(m : ℂ) := by
  intro m h
  have hre := congrArg re h
  simp only [neg_re, natCast_re] at hre
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp at hre; exact h0 hre
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

open scoped Classical in
lemma parA_re {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (parA χ).re = if χ.Even then 0 else 1 := by
  unfold parA; split_ifs <;> simp

lemma parA_im {N : ℕ} (χ : DirichletCharacter ℂ N) : (parA χ).im = 0 := by
  unfold parA; split_ifs <;> simp

/-- In the strip `-1 < Re s < 0`, `(s+a)/2` is not a pole of `Γ`. -/
lemma not_pole_strip {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (h1 : -1 < s.re)
    (h2 : s.re < 0) : ∀ m : ℕ, (s + parA χ) / 2 ≠ -(m : ℂ) := by
  apply not_neg_nat_of_re
  · simp only [div_ofNat_re, add_re, parA_re]; split_ifs <;> linarith
  · simp only [div_ofNat_re, add_re, parA_re]; split_ifs <;> intro h <;> linarith

/-- For `Re s < 0`, `(1-s+a)/2` has positive real part, so it is not a pole of `Γ`. -/
lemma not_pole_refl {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (h2 : s.re < 0) :
    ∀ m : ℕ, (1 - s + parA χ) / 2 ≠ -(m : ℂ) := by
  apply not_neg_nat_of_re_pos
  simp only [div_ofNat_re, add_re, sub_re, one_re, parA_re]; split_ifs <;> linarith

/-! ### Non-vanishing on `Re s = -1/2` (critic 1850 K1) -/

/-- `L(-1/2+it, χ) ≠ 0` for χ primitive (paper Lemma 5.5, first claim; from Lemma Z(2)). -/
theorem LFunction_ne_zero_neg_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (t : ℝ) : LFunction χ ((-1 / 2 : ℂ) + t * I) ≠ 0 := by
  have hre : ((-1 / 2 : ℂ) + t * I).re = -1 / 2 := by simp
  intro h0
  have := (lemmaZ_2_zeros hχ (by rw [hre]) (by rw [hre]; norm_num)).1 h0
  have := congrArg re this.2.2
  rw [hre] at this; norm_num at this

/-! ### The functional equation, logarithmic derivative -/

/-- **Log-derivative of the functional equation** on the strip `-1 < Re s < 0`, χ primitive mod `N`:
`L'/L(s,χ) = -L'/L(1-s,χ⁻¹) - log N + log π - ψ((1-s+a)/2)/2 - ψ((s+a)/2)/2`. -/
theorem logDeriv_LFunction_neg_half_eq {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 0) :
    deriv (LFunction χ) s / LFunction χ s =
      -(deriv (LFunction χ⁻¹) (1 - s) / LFunction χ⁻¹ (1 - s)) - ((Real.log N : ℝ) : ℂ) +
        ((Real.log Real.pi : ℝ) : ℂ) - digamma ((1 - s + parA χ) / 2) / 2 -
          digamma ((s + parA χ) / 2) / 2 := by
  have hχi := isPrimitive_inv hχ
  set V : Set ℂ := {z : ℂ | -1 < z.re ∧ z.re < 0}
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hsV : s ∈ V := ⟨h1, h2⟩
  have hG' : gammaFactor χ⁻¹ = gammaFactor χ := by
    rw [gammaFactor_eq_Gammaℝ_add, gammaFactor_eq_Gammaℝ_add, parA_inv]
  -- facts at every `z ∈ V`
  have hz0 : ∀ z ∈ V, z ≠ 0 := fun z hz h => by
    have h' := hz.2; rw [h, zero_re] at h'; exact lt_irrefl 0 h'
  have hre1 : ∀ z ∈ V, 0 < (1 - z).re := fun z hz => by
    simp only [sub_re, one_re]; linarith [hz.2]
  have h1z : ∀ z ∈ V, (1 : ℂ) - z ≠ 0 := fun z hz => ne_zero_of_re_pos (hre1 z hz)
  -- the functional equation, multiplied out, near `s`
  set ε := rootNumber χ⁻¹
  have hFE : ∀ z ∈ V, LFunction χ⁻¹ (1 - z) * gammaFactor χ (1 - z) =
      (N : ℂ) ^ (z - 1 / 2) * ε * (LFunction χ z * gammaFactor χ z) := by
    intro z hz
    have hfe := hχi.completedLFunction_one_sub z
    rw [inv_inv] at hfe
    rw [completed_eq_LFunction_mul _ (Or.inl (h1z z hz))
      (gammaFactor_ne_zero_of_re_pos _ (hre1 z hz)), hG',
      completed_eq_LFunction_mul _ (Or.inl (hz0 z hz))
        (gammaFactor_ne_zero_of χ (not_pole_strip χ hz.1 hz.2))] at hfe
    exact hfe
  have hev : (fun z => LFunction χ⁻¹ (1 - z) * gammaFactor χ (1 - z)) =ᶠ[𝓝 s]
      (fun z => ((N : ℂ) ^ (z - 1 / 2) * ε) * (LFunction χ z * gammaFactor χ z)) := by
    filter_upwards [hVo.mem_nhds hsV] with z hz
    exact hFE z hz
  have hld := (logDeriv_congr_nhds hev).eq_of_nhds
  -- non-vanishing and differentiability at `s`
  have hpS := not_pole_strip χ h1 h2
  have hpR := not_pole_refl χ h2
  have hs1 : s ≠ 1 := fun h => by rw [h] at h2; simp at h2; linarith
  have h1s1 : (1 : ℂ) - s ≠ 1 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hLs : LFunction χ s ≠ 0 := by
    intro h0
    have := (lemmaZ_2_zeros_wide hχ (s := s) h1 h2.le).1 h0
    exact hz0 s hsV this.2.2
  have hL1s : LFunction χ⁻¹ (1 - s) ≠ 0 :=
    LFunction_ne_zero_of_one_le_re _ (Or.inr h1s1) (by simp only [sub_re, one_re]; linarith)
  have hGs := gammaFactor_ne_zero_of χ hpS
  have hG1s := gammaFactor_ne_zero_of_re_pos χ (hre1 s hsV)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hNc : (N : ℂ) ^ (s - 1 / 2) ≠ 0 := by
    rw [cpow_def_of_ne_zero hN]; exact exp_ne_zero _
  have hε : ε ≠ 0 := by
    intro h0
    have := hFE s hsV
    rw [h0, mul_zero, zero_mul] at this
    exact mul_ne_zero hL1s hG1s this
  have hdLs : DifferentiableAt ℂ (LFunction χ) s := differentiableAt_LFunction χ s (Or.inl hs1)
  have hdL1s : DifferentiableAt ℂ (LFunction χ⁻¹) (1 - s) :=
    differentiableAt_LFunction _ _ (Or.inl h1s1)
  have hsub : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub 1
  have hdG1s : DifferentiableAt ℂ (gammaFactor χ) (1 - s) := differentiableAt_gammaFactor χ hpR
  have hdGs : DifferentiableAt ℂ (gammaFactor χ) s := differentiableAt_gammaFactor χ hpS
  have hcp : HasDerivAt (fun z : ℂ => (N : ℂ) ^ (z - 1 / 2)) ((N : ℂ) ^ (s - 1 / 2) * log N * 1) s :=
    ((hasDerivAt_id' s).sub_const (1 / 2 : ℂ)).const_cpow (Or.inl hN)
  -- left side
  have hLHS : logDeriv (fun z => LFunction χ⁻¹ (1 - z) * gammaFactor χ (1 - z)) s =
      -(logDeriv (LFunction χ⁻¹) (1 - s)) - logDeriv (gammaFactor χ) (1 - s) := by
    have hA1 : DifferentiableAt ℂ (fun z => LFunction χ⁻¹ (1 - z)) s :=
      hdL1s.comp s hsub.differentiableAt
    have hB1 : DifferentiableAt ℂ (fun z => gammaFactor χ (1 - z)) s :=
      hdG1s.comp s hsub.differentiableAt
    rw [logDeriv_fun_mul (f := fun z => LFunction χ⁻¹ (1 - z)) (g := fun z => gammaFactor χ (1 - z))
      s hL1s hG1s hA1 hB1]
    have c1 : logDeriv (fun z => LFunction χ⁻¹ (1 - z)) s =
        logDeriv (LFunction χ⁻¹) (1 - s) * deriv (fun z : ℂ => 1 - z) s :=
      logDeriv_comp hdL1s hsub.differentiableAt
    have c2 : logDeriv (fun z => gammaFactor χ (1 - z)) s =
        logDeriv (gammaFactor χ) (1 - s) * deriv (fun z : ℂ => 1 - z) s :=
      logDeriv_comp hdG1s hsub.differentiableAt
    rw [c1, c2, hsub.deriv]
    ring
  -- right side
  have hRHS : logDeriv (fun z => ((N : ℂ) ^ (z - 1 / 2) * ε) * (LFunction χ z * gammaFactor χ z)) s =
      log N + logDeriv (LFunction χ) s + logDeriv (gammaFactor χ) s := by
    rw [logDeriv_fun_mul (f := fun z : ℂ => (N : ℂ) ^ (z - 1 / 2) * ε)
      (g := fun z => LFunction χ z * gammaFactor χ z) s (mul_ne_zero hNc hε) (mul_ne_zero hLs hGs)
      (hcp.differentiableAt.mul_const ε) (hdLs.mul hdGs),
      logDeriv_fun_mul (f := LFunction χ) (g := gammaFactor χ) s hLs hGs hdLs hdGs,
      logDeriv_mul_const (f := fun z : ℂ => (N : ℂ) ^ (z - 1 / 2)) s ε hε,
      logDeriv_apply (fun z : ℂ => (N : ℂ) ^ (z - 1 / 2)), hcp.deriv, mul_one,
      mul_div_cancel_left₀ _ hNc]
    ring
  rw [hLHS, hRHS, logDeriv_gammaFactor χ hpS, logDeriv_gammaFactor χ hpR] at hld
  rw [logDeriv_apply, logDeriv_apply] at hld
  rw [← natCast_log] at hld
  linear_combination -hld

/-! ### `|L'/L| ≤ c_Λ` on `Re w = 3/2` -/

lemma natCast_rpow_three_halves (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = n * Real.sqrt n := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
    exact Real.zero_rpow (by norm_num)
  · rw [Real.rpow_add (by exact_mod_cast h), Real.rpow_one]

lemma norm_term_three_halves {f : ℕ → ℂ} {w : ℂ} (hw : w.re = 3 / 2) (n : ℕ) :
    ‖LSeries.term f w n‖ = if n = 0 then 0 else ‖f n‖ / (n * Real.sqrt n) := by
  rw [LSeries.norm_term_eq, hw, natCast_rpow_three_halves]

/-- **`|L'/L(w,χ)| ≤ c_Λ` for `Re w = 3/2`** (any Dirichlet character; `c_Λ = ∑ Λ(n) n^{-3/2}`). -/
theorem norm_logDeriv_LFunction_three_halves_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {w : ℂ} (hw : w.re = 3 / 2) :
    ‖deriv (LFunction χ) w / LFunction χ w‖ ≤ Goldbach.Cert.cLambda := by
  have hw1 : 1 < w.re := by rw [hw]; norm_num
  rw [← norm_neg, neg_logDeriv_eq_LSeries χ hw1, LSeries]
  have hs : Summable fun n : ℕ => ‖LSeries.term (chiLam χ) w n‖ :=
    summable_norm_iff.2 (LSeriesSummable_twist_vonMangoldt χ hw1)
  have h32 : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
  have hΛ : Summable fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n / ((n : ℝ) * Real.sqrt n) := by
    have h := summable_norm_iff.2
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by norm_num))
    refine h.congr fun n => ?_
    rw [norm_term_three_halves h32]
    split_ifs with hn
    · subst hn; simp
    · rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  unfold Goldbach.Cert.cLambda
  refine hs.tsum_le_tsum (fun n => ?_) hΛ
  rw [norm_term_three_halves hw]
  split_ifs with hn
  · subst hn; simp
  · have hpos : 0 < (n : ℝ) * Real.sqrt n := by
      have : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      positivity
    gcongr
    simp only [chiLam, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (norm_le_one χ _)

/-! ### Digamma at the four points -/

lemma abs_log_le_log_of {x a B : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxB : x ≤ B) (haB : 1 / a ≤ B) :
    |Real.log x| ≤ Real.log B := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  rw [abs_le]
  constructor
  · rw [neg_le, ← Real.log_inv]
    have h1 : x⁻¹ ≤ 1 / a := by rw [one_div]; exact inv_anti₀ ha hax
    have := Real.log_le_log (by positivity) (h1.trans haB)
    linarith
  · exact Real.log_le_log hx hxB

/-- `‖ψ(σ+iτ)‖ ≤ log B + π/2 + 1/(2σ) + 1/(8σ²)` whenever `σ + |τ| ≤ B` and `1/σ ≤ B`. -/
lemma norm_digamma_point {σ τ B : ℝ} (hσ : 0 < σ) (hB1 : σ + |τ| ≤ B) (hB2 : 1 / σ ≤ B) :
    ‖digamma ((σ : ℂ) + τ * I)‖ ≤
      Real.log B + Real.pi / 2 + 1 / (2 * σ) + 1 / (8 * σ ^ 2) := by
  set w : ℂ := (σ : ℂ) + τ * I
  have hre : w.re = σ := by simp [w]
  have him : w.im = τ := by simp [w]
  have hlo : σ ≤ ‖w‖ := by
    have := Complex.abs_re_le_norm w; rw [hre, abs_of_pos hσ] at this; exact this
  have hhi : ‖w‖ ≤ σ + |τ| := by
    have := norm_le_abs_re_add_abs_im w; rw [hre, him, abs_of_pos hσ] at this; exact this
  have h := norm_digamma_le (w := w) (by rw [hre]; exact hσ)
  rw [hre] at h
  have hlog := abs_log_le_log_of hσ hlo (hhi.trans hB1) hB2
  have hinv : 1 / (2 * ‖w‖) ≤ 1 / (2 * σ) := by gcongr
  linarith

/-! ### Lemma 5.5 -/

/-- **Lemma 5.5 (`lem:L11`) with the certified constant**: `L11_statement` holds, i.e. for every
`q ≥ 1`, every primitive χ mod `q` and every real `t`,
`‖L'/L(-1/2+it, χ)‖ ≤ log(q(|t|+2)) + c_{L11}`. -/
theorem L11_statement_holds : L11_statement := by
  intro q _ χ hχ t
  set s : ℂ := (-1 / 2 : ℂ) + t * I with hsdef
  have hre : s.re = -1 / 2 := by simp [s]
  rw [logDeriv_LFunction_neg_half_eq hχ (by rw [hre]; norm_num) (by rw [hre]; norm_num)]
  have hA := norm_logDeriv_LFunction_three_halves_le χ⁻¹ (w := 1 - s)
    (by simp only [sub_re, one_re, hre]; norm_num)
  set L := Real.log (|t| + 2) with hL
  have ht2 : (0 : ℝ) < |t| + 2 := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hlogq : Real.log (q * (|t| + 2)) = Real.log q + L :=
    Real.log_mul (by positivity) ht2.ne'
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hlπ : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hπ := Real.pi_pos
  -- triangle inequality
  set A := deriv (LFunction χ⁻¹) (1 - s) / LFunction χ⁻¹ (1 - s)
  set ψ1 := digamma ((1 - s + parA χ) / 2)
  set ψ2 := digamma ((s + parA χ) / 2)
  have htri : ‖-A - ((Real.log q : ℝ) : ℂ) + ((Real.log Real.pi : ℝ) : ℂ) - ψ1 / 2 - ψ2 / 2‖ ≤
      (‖A‖ + (Real.log q + Real.log Real.pi)) + (‖ψ1‖ / 2 + ‖ψ2‖ / 2) := by
    have e : -A - ((Real.log q : ℝ) : ℂ) + ((Real.log Real.pi : ℝ) : ℂ) - ψ1 / 2 - ψ2 / 2 =
        (-A + ((Real.log Real.pi - Real.log q : ℝ) : ℂ)) - (ψ1 / 2 + ψ2 / 2) := by
      push_cast; ring
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_)
      ((norm_add_le _ _).trans (le_of_eq ?_)))
    · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have : |Real.log Real.pi - Real.log q| ≤ Real.log q + Real.log Real.pi := by
        rw [abs_le]; constructor <;> linarith
      linarith
    · rw [norm_div, norm_div]; norm_num
  refine htri.trans ?_
  rw [hlogq]
  unfold Goldbach.Cert.Sharp.cL11
  have hlog2 := Real.log_two_lt_d9
  have hlog2' : Real.log (2 * (|t| + 2)) = Real.log 2 + L := Real.log_mul (by norm_num) ht2.ne'
  have hlog23 : Real.log (2 / 3 * (|t| + 2)) = Real.log (2 / 3) + L :=
    Real.log_mul (by norm_num) ht2.ne'
  have hlog23' : Real.log (2 / 3) ≤ 2 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have habs : |t / 2| = |t| / 2 := by rw [abs_div, abs_two]
  have habs' : |-(t / 2)| = |t| / 2 := by rw [abs_neg, habs]
  have ht0 : 0 ≤ |t| := abs_nonneg t
  by_cases he : χ.Even
  · -- even: a = 0; arguments `3/4 - (t/2) i` and `-1/4 + (t/2) i = (3/4 + (t/2) i) - 1`
    have hpa : parA χ = 0 := by simp [parA, he]
    have e1 : (1 - s + parA χ) / 2 = ((3 / 4 : ℝ) : ℂ) + ((-(t / 2) : ℝ) : ℂ) * I := by
      rw [hpa]; apply Complex.ext <;> simp [s] <;> ring
    have e2 : (s + parA χ) / 2 + 1 = ((3 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
      rw [hpa]; apply Complex.ext <;> simp [s]
      all_goals ring
    have hz : ∀ m : ℕ, (s + parA χ) / 2 ≠ -(m : ℂ) :=
      not_pole_strip χ (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    have hrec := digamma_apply_add_one _ hz
    rw [e2] at hrec
    have hzre : ((s + parA χ) / 2).re = -1 / 4 := by rw [hpa]; simp [s]; norm_num
    have hzinv : ‖((s + parA χ) / 2)⁻¹‖ ≤ 4 := by
      have hn : 1 / 4 ≤ ‖(s + parA χ) / 2‖ := by
        have := Complex.abs_re_le_norm ((s + parA χ) / 2); rw [hzre] at this
        norm_num at this ⊢; linarith
      rw [norm_inv]
      calc ‖(s + parA χ) / 2‖⁻¹ ≤ (1 / 4)⁻¹ := inv_anti₀ (by norm_num) hn
        _ = 4 := by norm_num
    have hψ2 : ‖ψ2‖ ≤ ‖digamma (((3 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I)‖ + 4 := by
      have : ψ2 = digamma (((3 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I) - ((s + parA χ) / 2)⁻¹ := by
        rw [hrec]; ring
      rw [this]; exact (norm_sub_le _ _).trans (by linarith)
    have hB1 : ∀ τ : ℝ, |τ| = |t| / 2 → (3 / 4 : ℝ) + |τ| ≤ 2 / 3 * (|t| + 2) := by
      intro τ hτ; rw [hτ]; linarith
    have hd1 := norm_digamma_point (σ := 3 / 4) (τ := -(t / 2)) (B := 2 / 3 * (|t| + 2))
      (by norm_num) (hB1 _ habs') (by linarith)
    have hd2 := norm_digamma_point (σ := 3 / 4) (τ := t / 2) (B := 2 / 3 * (|t| + 2))
      (by norm_num) (hB1 _ habs) (by linarith)
    rw [← e1] at hd1
    rw [hlog23] at hd1 hd2
    have hψ1 : ‖ψ1‖ ≤ _ := hd1
    linarith [hψ1, hψ2, hd2, hA, hlog23']
  · -- odd: a = 1; arguments `5/4 - (t/2) i` and `1/4 + (t/2) i`
    have hpa : parA χ = 1 := by simp [parA, he]
    have e1 : (1 - s + parA χ) / 2 = ((5 / 4 : ℝ) : ℂ) + ((-(t / 2) : ℝ) : ℂ) * I := by
      rw [hpa]; apply Complex.ext <;> simp [s] <;> ring
    have e2 : (s + parA χ) / 2 = ((1 / 4 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
      rw [hpa]; apply Complex.ext <;> simp [s]
      all_goals ring
    have hd1 := norm_digamma_point (σ := 5 / 4) (τ := -(t / 2)) (B := |t| + 2)
      (by norm_num) (by rw [habs']; linarith) (by linarith)
    have hd2 := norm_digamma_point (σ := 1 / 4) (τ := t / 2) (B := 2 * (|t| + 2))
      (by norm_num) (by rw [habs]; linarith) (by norm_num; linarith)
    rw [← e1, ← hL] at hd1
    rw [← e2, hlog2'] at hd2
    have hψ1 : ‖ψ1‖ ≤ _ := hd1
    have hψ2 : ‖ψ2‖ ≤ _ := hd2
    linarith [hψ1, hψ2, hA, hlog2]

end

end Goldbach.Analytic
