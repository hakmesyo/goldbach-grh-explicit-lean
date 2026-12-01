/-
Faz 5 M1. Lemma Z of the paper (Lemma 5.4, `lem:Z`, "Poles in the strip"); notes
`code/notes/lemmas_4c_part1.md`, Lemma Z (zeros and poles of `L(s,χ)` in `-1/2 ≤ Re s ≤ 2`).

Conventions. `χ : DirichletCharacter ℂ N` with `χ.IsPrimitive` (so `N` is the conductor `q`);
`N = 1` is the Riemann zeta case (`LFunction χ = riemannZeta`, Mathlib `LFunction_modOne_eq`).
The parity `a` of the notes is `χ.Even` (`a = 0`) / `¬ χ.Even` (`a = 1`). Mathlib's `LFunction`
is the analytic continuation; at the pole `s = 1` of `ζ` it has a junk value, so every statement
about `N = 1` excludes `s = 1` explicitly.

Proof route (as in the notes): the functional equation for `χ⁻¹` (Mathlib
`IsPrimitive.completedLFunction_one_sub`) shows that the completed L-function is non-zero on
`Re s ≤ 0`; then `L = Λ / gammaFactor` (Mathlib `LFunction_eq_completed_div_gammaFactor`), so on
`Re s ≤ 0` the zeros of `L` are exactly the zeros of the Gamma factor (in Mathlib, `Γ` takes the
value `0` at its poles), i.e. the trivial zeros.
-/
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

open Complex Filter Topology

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- A primitive character of modulus `N ≠ 1` is non-trivial. -/
lemma ne_one_of_isPrimitive {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hN : N ≠ 1) :
    χ ≠ 1 := by
  rintro rfl
  rw [isPrimitive_def, conductor_one] at hχ
  exact hN hχ.symm

omit [NeZero N] in
/-- The inverse of a primitive character is primitive (`conductor_inv`). -/
lemma isPrimitive_inv {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) : χ⁻¹.IsPrimitive := by
  rw [isPrimitive_def, conductor_inv]; exact hχ

omit [NeZero N] in
lemma gammaFactor_ne_zero_of_re_pos (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    gammaFactor χ s ≠ 0 := by
  unfold gammaFactor
  split_ifs
  · exact Gammaℝ_ne_zero_of_re_pos hs
  · exact Gammaℝ_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith)

lemma completed_eq_LFunction_mul (χ : DirichletCharacter ℂ N) {s : ℂ} (h : s ≠ 0 ∨ N ≠ 1)
    (hg : gammaFactor χ s ≠ 0) :
    completedLFunction χ s = LFunction χ s * gammaFactor χ s := by
  rw [LFunction_eq_completed_div_gammaFactor χ s h, div_mul_cancel₀ _ hg]

/-- The completed L-function of a primitive character does not vanish on `Re s ≤ 0`
(except at the pole `s = 0` of the completed zeta function, `N = 1`). Functional equation for
`χ⁻¹` plus non-vanishing of `L(·, χ⁻¹)` on `Re ≥ 1` (notes Lemma Z, proof of (2)–(3)). -/
lemma completedLFunction_ne_zero_of_re_nonpos {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    {s : ℂ} (hs : s.re ≤ 0) (h : s ≠ 0 ∨ N ≠ 1) : completedLFunction χ s ≠ 0 := by
  have hχi := isPrimitive_inv hχ
  have hFE := hχi.completedLFunction_one_sub s
  rw [inv_inv] at hFE
  have hre : 0 < (1 - s).re := by simp only [sub_re, one_re]; linarith
  have h1 : (1 : ℂ) - s ≠ 0 := fun h0 => by
    have := congrArg re h0; simp only [sub_re, one_re, zero_re] at this; linarith
  have hL : LFunction χ⁻¹ (1 - s) ≠ 0 := by
    apply LFunction_ne_zero_of_one_le_re
    · rcases h with h | h
      · right; intro h'; apply h; linear_combination -h'
      · left; exact ne_one_of_isPrimitive hχi h
    · simp only [sub_re, one_re]; linarith
  have hc : completedLFunction χ⁻¹ (1 - s) ≠ 0 := by
    rw [completed_eq_LFunction_mul _ (Or.inl h1) (gammaFactor_ne_zero_of_re_pos _ hre)]
    exact mul_ne_zero hL (gammaFactor_ne_zero_of_re_pos _ hre)
  rw [hFE] at hc
  exact right_ne_zero_of_mul hc

/-- On `Re s ≤ 0`, the zeros of `L(·, χ)` (χ primitive) are exactly the zeros of the Gamma
factor (Mathlib convention `Γ = 0` at its poles). -/
lemma LFunction_eq_zero_iff_gammaFactor_of_re_nonpos {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0) (h : s ≠ 0 ∨ N ≠ 1) :
    LFunction χ s = 0 ↔ gammaFactor χ s = 0 := by
  rw [LFunction_eq_completed_div_gammaFactor χ s h, div_eq_zero_iff]
  simp [completedLFunction_ne_zero_of_re_nonpos hχ hs h]

omit [NeZero N] in
/-- The Gamma factor has only real zeros. -/
lemma gammaFactor_ne_zero_of_im_ne_zero (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s.im ≠ 0) :
    gammaFactor χ s ≠ 0 := by
  unfold gammaFactor
  split_ifs
  · intro h
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.1 h
    apply hs; rw [hn]; simp
  · intro h
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.1 h
    apply hs
    have := congrArg im hn
    simpa using this

omit [NeZero N] in
/-- In the strip `-1/2 ≤ Re s ≤ 0`, the Gamma factor vanishes only at `s = 0` and only for even
`χ`. -/
lemma gammaFactor_eq_zero_iff_of_strip (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 0) :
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

/-! ### Lemma Z, parts (1)–(4) -/

/-- **Lemma Z(1)** — paper Lemma 5.4(1), notes Lemma Z.1: `L(s,χ) ≠ 0` for `Re s ≥ 1`
(`s ≠ 1` if `χ` is trivial). (Mathlib `LFunction_ne_zero_of_one_le_re`; any Dirichlet character.) -/
theorem lemmaZ_1 (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 ≤ s.re) (h : χ ≠ 1 ∨ s ≠ 1) :
    LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_one_le_re χ h hs

/-- **Lemma Z(1), second clause** (notes Lemma Z.1): `ζ` has a simple pole at `s = 1` with
residue `1` (Mathlib `riemannZeta_residue_one`). -/
theorem lemmaZ_1_residue :
    Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 1) :=
  riemannZeta_residue_one

/-- **Lemma Z(2), holomorphy** — paper Lemma 5.4(2), notes Lemma Z.2: `L(·, χ)` is holomorphic at
every `s` with `Re s ≤ 0` (indeed at every `s ≠ 1`, and everywhere if `χ ≠ 1`). -/
theorem lemmaZ_2_differentiableAt (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : s.re ≤ 0) :
    DifferentiableAt ℂ (LFunction χ) s :=
  differentiableAt_LFunction χ s (Or.inl fun h => by rw [h] at hs; simp at hs; linarith)

/-- **Lemma Z(2), zeros** — paper Lemma 5.4(2), notes Lemma Z.2: for `χ` primitive mod `N`
and `-1/2 ≤ Re s ≤ 0`, `L(s, χ) = 0` iff `N > 1`, `χ` is even and `s = 0`. In particular
`ζ(s) ≠ 0` in the strip (including `ζ(0) ≠ 0`) and `L(0, χ) ≠ 0` for odd `χ`. -/
theorem lemmaZ_2_zeros {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 0) :
    LFunction χ s = 0 ↔ N ≠ 1 ∧ χ.Even ∧ s = 0 := by
  by_cases hc : s ≠ 0 ∨ N ≠ 1
  · rw [LFunction_eq_zero_iff_gammaFactor_of_re_nonpos hχ h2 hc,
      gammaFactor_eq_zero_iff_of_strip χ h1 h2]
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

/-- `ζ(0) ≠ 0` (notes Lemma Z.2; `ζ(0) = -1/2`, Mathlib `riemannZeta_zero`). -/
theorem riemannZeta_zero_ne_zero : riemannZeta 0 ≠ 0 := by
  rw [riemannZeta_zero]; norm_num

/-- For `N ≠ 1`, `L(s,χ) = s · H(s)` with `H` entire and `H(0) = Λ(0,χ)/2`, `χ` even. -/
lemma LFunction_eq_mul_of_even {χ : DirichletCharacter ℂ N} (hN : N ≠ 1) (he : χ.Even)
    (s : ℂ) :
    LFunction χ s = s * (completedLFunction χ s *
      ((Real.pi : ℂ) ^ (s / 2) * ((1 / 2) * (Gamma (s / 2 + 1))⁻¹))) := by
  rw [LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN), he.gammaFactor_def, Gammaℝ_def,
    div_eq_mul_inv, mul_inv]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e1 : ((Real.pi : ℂ) ^ (-s / 2))⁻¹ = (Real.pi : ℂ) ^ (s / 2) := by
    rw [neg_div, cpow_neg, inv_inv]
  have e2 : (Gamma (s / 2))⁻¹ = s / 2 * (Gamma (s / 2 + 1))⁻¹ := by
    by_cases hs : s / 2 = 0
    · rw [hs, Gamma_zero, inv_zero, zero_mul]
    · rw [Gamma_add_one _ hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  rw [e1, e2]
  ring

/-- **Lemma Z(2), simplicity** — paper Lemma 5.4(2), notes Lemma Z.2: for `χ` primitive and even
of modulus `N > 1`, `s = 0` is a **simple** zero of `L(·, χ)`. -/
theorem lemmaZ_2_simple_zero {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) (hN : N ≠ 1)
    (he : χ.Even) : analyticOrderAt (LFunction χ) 0 = 1 := by
  have hχ1 := ne_one_of_isPrimitive hχ hN
  set H : ℂ → ℂ := fun s => completedLFunction χ s *
      ((Real.pi : ℂ) ^ (s / 2) * ((1 / 2) * (Gamma (s / 2 + 1))⁻¹)) with hH
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hHd : Differentiable ℂ H := by
    refine (differentiable_completedLFunction hχ1).mul ?_
    refine Differentiable.mul ?_ ?_
    · exact (differentiable_id.div_const 2).const_cpow (Or.inl hpi)
    · exact (differentiable_one_div_Gamma.comp
        ((differentiable_id.div_const 2).add_const 1)).const_mul _
  have hLd : Differentiable ℂ (LFunction χ) := differentiable_LFunction hχ1
  have hH0 : H 0 ≠ 0 := by
    simp only [hH, zero_div, cpow_zero, zero_add, Gamma_one, inv_one, mul_one, one_mul]
    refine mul_ne_zero ?_ (by norm_num)
    exact completedLFunction_ne_zero_of_re_nonpos hχ (by simp) (Or.inr hN)
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, (hLd.analyticAt 0).analyticOrderAt_eq_natCast]
  refine ⟨H, hHd.analyticAt 0, hH0, Eventually.of_forall fun s => ?_⟩
  rw [LFunction_eq_mul_of_even hN he s]
  simp [hH, smul_eq_mul]

/-- **Lemma Z(3)** — paper Lemma 5.4(3): for `χ` primitive, `Re s ≤ 0` and `Im s ≠ 0`,
`L(s, χ) ≠ 0`; hence every zero off the real axis has `0 < Re s < 1` (with Z(1)).
(Notes Lemma Z.3 states the equivalent: the zeros of `ξ` are exactly `𝒵(χ)`.) -/
theorem lemmaZ_3 {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ} (hs : s.re ≤ 0)
    (him : s.im ≠ 0) : LFunction χ s ≠ 0 := by
  have h : s ≠ 0 ∨ N ≠ 1 := Or.inl fun h0 => him (by rw [h0]; simp)
  rw [ne_eq, LFunction_eq_zero_iff_gammaFactor_of_re_nonpos hχ hs h]
  exact gammaFactor_ne_zero_of_im_ne_zero χ him

/-- **Lemma Z(3), consequence** (paper Lemma 5.4(3), second clause): every non-real zero of
`L(·, χ)` (χ primitive) lies in the critical strip `0 < Re s < 1`. -/
theorem lemmaZ_3_critical {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (him : s.im ≠ 0) (hz : LFunction χ s = 0) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra h; push Not at h; exact lemmaZ_3 hχ h him hz
  · by_contra h; push Not at h
    exact lemmaZ_1 χ h (Or.inr fun h1 => him (by rw [h1]; simp)) hz

/-- **Lemma Z(4), location of the zeros in the strip** — paper Lemma 5.4(4), notes Lemma Z.4: a
zero `s ≠ 0` of `L(·, χ)` (χ primitive; `s ≠ 1` if `N = 1`) with `-1/2 ≤ Re s ≤ 2` lies in
`0 < Re s < 1`, i.e. it is a point of `𝒵(χ)`. -/
theorem lemmaZ_4_zero_mem {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (h1 : -1 / 2 ≤ s.re) (h0 : s ≠ 0) (hpole : N = 1 → s ≠ 1) (hz : LFunction χ s = 0) :
    0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra h; push Not at h
    have := (lemmaZ_2_zeros hχ h1 h).1 hz
    exact h0 this.2.2
  · by_contra h; push Not at h
    refine lemmaZ_1 χ h ?_ hz
    by_cases hN : N = 1
    · exact Or.inr (hpole hN)
    · exact Or.inl (ne_one_of_isPrimitive hχ hN)

/-- `F(s) = -(L'/L)(s, χ) Γ(s) Y^{-s}` (notes Lemma Z.4, P3c). -/
def explicitIntegrand (χ : DirichletCharacter ℂ N) (Y : ℂ) (s : ℂ) : ℂ :=
  -(deriv (LFunction χ) s / LFunction χ s) * Gamma s * Y ^ (-s)

/-- **Lemma Z(4), holomorphy** — paper Lemma 5.4(4), notes Lemma Z.4: in the strip
`-1/2 ≤ Re s ≤ 2`, `F(s) = -(L'/L)(s,χ)Γ(s)Y^{-s}` (`Y ≠ 0`) is holomorphic at every point
other than `s = 0`, `s = 1` (if `N = 1`) and the zeros of `L(·, χ)`; by `lemmaZ_4_zero_mem`
those zeros are the points of `𝒵(χ)` (`0 < Re ρ < 1`). -/
theorem lemmaZ_4_differentiableAt {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {Y : ℂ} (hY : Y ≠ 0) {s : ℂ}
    (h1 : -1 / 2 ≤ s.re) (h0 : s ≠ 0) (hpole : N = 1 → s ≠ 1) (hL : LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (explicitIntegrand χ Y) s := by
  -- `L(·, χ)` is holomorphic on an open neighbourhood of `s`
  set U : Set ℂ := if N = 1 then {1}ᶜ else Set.univ with hU
  have hUo : IsOpen U := by
    rw [hU]; split_ifs
    · exact isOpen_compl_singleton
    · exact isOpen_univ
  have hsU : s ∈ U := by
    rw [hU]; split_ifs with hN
    · exact hpole hN
    · trivial
  have hLU : DifferentiableOn ℂ (LFunction χ) U := by
    intro z hz
    refine (differentiableAt_LFunction χ z ?_).differentiableWithinAt
    by_cases hN : N = 1
    · left; rw [hU, if_pos hN] at hz; exact hz
    · exact Or.inr (ne_one_of_isPrimitive hχ hN)
  have hLs : DifferentiableAt ℂ (LFunction χ) s := hLU.differentiableAt (hUo.mem_nhds hsU)
  have hdL : DifferentiableAt ℂ (deriv (LFunction χ)) s :=
    (hLU.deriv hUo).differentiableAt (hUo.mem_nhds hsU)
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

end

end Goldbach.Analytic
