/-
Faz 5 M3. Paper Lemma 5.8 (`lem:P3c`), proof step "Starting integral" (notes
`lemmas_4c_part1.md` P3c step 1): for χ primitive and `Re Y > 0`,
`f_χ(Y) = ∑_{n≥1} χ(n) Λ(n) e^{-nY} = (1/2π) ∫_ℝ F(2+it) dt`, `F(s) = -(L'/L)(s,χ) Γ(s) Y^{-s}`,
the integral converging absolutely. Inputs: Lemma G(4) (`cahen_mellin`, M1) with `W = nY`,
K7 (`natCast_mul_cpow_neg`), `-L'/L = ∑ χ(n)Λ(n) n^{-s}` on `Re s > 1` (Mathlib
`LSeries_twist_vonMangoldt_eq`), and Fubini for sums (`integral_tsum_of_summable_integral_norm`).
-/
import Goldbach.Analytic.ExplicitPrereq
import Goldbach.Analytic.CahenMellin

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- `f_χ(Y) = ∑_{n ≥ 1} χ(n) Λ(n) e^{-nY}` (the `n = 0` term is `0` since `Λ(0) = 0`). -/
def fchi (χ : DirichletCharacter ℂ N) (Y : ℂ) : ℂ :=
  ∑' n : ℕ, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * exp (-((n : ℂ) * Y))

/-- The coefficients `χ(n) Λ(n)`. -/
def chiLam (χ : DirichletCharacter ℂ N) : ℕ → ℂ :=
  (fun n : ℕ => χ n) * fun n => (ArithmeticFunction.vonMangoldt n : ℂ)

/-- (EP) on `Re s > 1`: `-L'/L(s,χ) = ∑ χ(n) Λ(n) n^{-s}`. -/
lemma neg_logDeriv_eq_LSeries (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    -(deriv (LFunction χ) s / LFunction χ s) = LSeries (chiLam χ) s := by
  rw [chiLam, LSeries_twist_vonMangoldt_eq χ hs]
  have hev : LFunction χ =ᶠ[𝓝 s] LSeries (fun n : ℕ => χ n) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact LFunction_eq_LSeries χ hz
  rw [hev.deriv_eq, hev.self_of_nhds, neg_div]

omit [NeZero N] in
/-- The norms of the terms on `Re s = 2` are summable; `‖term‖ = ‖χ(n)Λ(n)‖ n^{-2}`. -/
lemma summable_norm_term (χ : DirichletCharacter ℂ N) :
    Summable fun n : ℕ => ‖LSeries.term (chiLam χ) 2 n‖ :=
  summable_norm_iff.2 (LSeriesSummable_twist_vonMangoldt χ (by norm_num))

omit [NeZero N] in
lemma norm_term_line (χ : DirichletCharacter ℂ N) (t : ℝ) (n : ℕ) :
    ‖LSeries.term (chiLam χ) ((2 : ℂ) + t * I) n‖ = ‖LSeries.term (chiLam χ) 2 n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  simp

/-- `F(2+it) = ∑ₙ term_n(2+it) Γ(2+it) Y^{-(2+it)}`. -/
lemma explicitIntegrand_line_eq (χ : DirichletCharacter ℂ N) (Y : ℂ) (t : ℝ) :
    explicitIntegrand χ Y ((2 : ℂ) + t * I) = ∑' n : ℕ, LSeries.term (chiLam χ) ((2 : ℂ) + t * I) n *
      (Gamma ((2 : ℂ) + t * I) * Y ^ (-((2 : ℂ) + t * I))) := by
  have hs : 1 < ((2 : ℂ) + t * I).re := by simp
  rw [tsum_mul_right, ← LSeries, ← neg_logDeriv_eq_LSeries χ hs]
  simp only [explicitIntegrand]
  ring

omit [NeZero N] in
/-- The `n`-th term on the line: `χ(n)Λ(n) Γ(2+it) (nY)^{-(2+it)}` (K7), for `n ≥ 1`. -/
lemma term_line_eq (χ : DirichletCharacter ℂ N) {Y : ℂ} (hY : Y ≠ 0) (t : ℝ) {n : ℕ}
    (hn : 0 < n) :
    LSeries.term (chiLam χ) ((2 : ℂ) + t * I) n *
        (Gamma ((2 : ℂ) + t * I) * Y ^ (-((2 : ℂ) + t * I))) =
      chiLam χ n * (Gamma (((2 : ℝ) : ℂ) + t * I) *
        ((n : ℂ) * Y) ^ (-(((2 : ℝ) : ℂ) + t * I))) := by
  rw [LSeries.term_of_ne_zero hn.ne', natCast_mul_cpow_neg hn hY, div_eq_mul_inv,
    ← cpow_neg]
  push_cast
  ring

/-- **Right edge** (paper Lemma 5.8, proof, "Starting integral"; notes P3c step 1): for χ
primitive and `Re Y > 0`, `t ↦ F(2+it)` is integrable and `f_χ(Y) = (1/2π) ∫_ℝ F(2+it) dt`. -/
theorem right_edge {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {Y : ℂ} (hYre : 0 < Y.re) :
    Integrable (fun t : ℝ => explicitIntegrand χ Y ((2 : ℂ) + t * I)) ∧
      fchi χ Y = 1 / (2 * Real.pi) * ∫ t : ℝ, explicitIntegrand χ Y ((2 : ℂ) + t * I) := by
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  set a : ℕ → ℝ := fun n => ‖LSeries.term (chiLam χ) 2 n‖ with ha
  have hasum : Summable a := summable_norm_term χ
  set G : ℝ → ℂ := fun t => Gamma (((2 : ℝ) : ℂ) + t * I) * Y ^ (-(((2 : ℝ) : ℂ) + t * I)) with hG
  have hGi : Integrable G := (cahen_mellin (c := 2) (by norm_num) hYre).1
  have hGeq : ∀ t : ℝ, Gamma ((2 : ℂ) + t * I) * Y ^ (-((2 : ℂ) + t * I)) = G t := by
    intro t; simp only [hG]; push_cast; rfl
  -- the summands
  set g : ℕ → ℝ → ℂ := fun n t => LSeries.term (chiLam χ) ((2 : ℂ) + t * I) n *
    (Gamma ((2 : ℂ) + t * I) * Y ^ (-((2 : ℂ) + t * I))) with hg
  have hgnorm : ∀ n t, ‖g n t‖ = a n * ‖G t‖ := by
    intro n t
    simp only [hg, norm_mul, norm_term_line, ha, hGeq]
  have hnY : ∀ n : ℕ, 0 < n → 0 < ((n : ℂ) * Y).re := by
    intro n hn
    have : ((n : ℂ) * Y).re = n * Y.re := by simp
    rw [this]; exact mul_pos (by exact_mod_cast hn) hYre
  have hgint : ∀ n, Integrable (g n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have : g 0 = fun _ => 0 := by funext t; simp [hg]
      rw [this]; exact integrable_zero _ _ _
    · have h1 := (cahen_mellin (c := 2) (by norm_num) (hnY n hn)).1
      have : g n = fun t : ℝ => chiLam χ n * (Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
          ((n : ℂ) * Y) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I))) := by
        funext t; exact term_line_eq χ hY t hn
      rw [this]; exact h1.const_mul _
  have hgintval : ∀ n, ∫ t, g n t = 2 * Real.pi *
      (χ n * (ArithmeticFunction.vonMangoldt n : ℂ) * exp (-((n : ℂ) * Y))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; simp [hg]
    · have h2 := (cahen_mellin (c := 2) (by norm_num) (hnY n hn)).2
      have : g n = fun t : ℝ => chiLam χ n * (Gamma (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
          ((n : ℂ) * Y) ^ (-(((2 : ℝ) : ℂ) + (t : ℂ) * I))) := by
        funext t; exact term_line_eq χ hY t hn
      rw [this, integral_const_mul]
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have e : ∫ t : ℝ, Gamma (((2 : ℝ) : ℂ) + t * I) * ((n : ℂ) * Y) ^ (-(((2 : ℝ) : ℂ) + t * I))
          = 2 * Real.pi * exp (-((n : ℂ) * Y)) := by
        rw [h2, ← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero hpi), one_mul]
      rw [e, chiLam, Pi.mul_apply]
      ring
  have hsumint : Summable fun n => ∫ t, ‖g n t‖ := by
    have : (fun n => ∫ t, ‖g n t‖) = fun n => a n * ∫ t, ‖G t‖ := by
      funext n; simp_rw [hgnorm]; exact integral_const_mul _ _
    rw [this]; exact hasum.mul_right _
  have hFeq : (fun t : ℝ => explicitIntegrand χ Y ((2 : ℂ) + t * I)) = fun t => ∑' n, g n t := by
    funext t; exact explicitIntegrand_line_eq χ Y t
  -- integrability of `F` on the line
  have hFint : Integrable (fun t : ℝ => explicitIntegrand χ Y ((2 : ℂ) + t * I)) := by
    refine (hGi.norm.const_mul (∑' n, a n)).mono' ?_ (Eventually.of_forall fun t => ?_)
    · refine Continuous.aestronglyMeasurable (continuous_iff_continuousAt.2 fun t => ?_)
      have hre : ((2 : ℂ) + t * I).re = 2 := by simp
      have hd := lemmaZ_4_differentiableAt_wide hχ hY (s := (2 : ℂ) + t * I) (by rw [hre]; norm_num)
        (fun h => by have := congrArg re h; rw [hre] at this; simp at this)
        (fun _ h => by have := congrArg re h; rw [hre] at this; simp at this)
        (lemmaZ_1 χ (by rw [hre]; norm_num) (Or.inr fun h => by
          have := congrArg re h; rw [hre] at this; simp at this))
      exact ContinuousAt.comp (g := explicitIntegrand χ Y) hd.continuousAt
        (by fun_prop : ContinuousAt (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) t)
    · have hFt := congrFun hFeq t
      rw [hFt]
      have hs : Summable fun n => ‖g n t‖ := by
        simp_rw [hgnorm]; exact hasum.mul_right _
      refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
      simp_rw [hgnorm]
      rw [tsum_mul_right]
  refine ⟨hFint, ?_⟩
  rw [hFeq, ← integral_tsum_of_summable_integral_norm hgint hsumint]
  simp_rw [hgintval]
  rw [tsum_mul_left, fchi]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  congr 1
  funext n
  rw [mul_comm Y]

end

end Goldbach.Analytic
