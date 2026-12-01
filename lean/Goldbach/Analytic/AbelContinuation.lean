/-
Faz 5 M1. (AS) — Abel-summation continuation and growth bounds: paper Lemma B.1 (`lem:AS`),
parts (a)–(c); part (d) is (EP′) (`Goldbach.Analytic.LFunction_norm_ge`, module `LowerBoundL`).
Notes `code/notes/lemmas_4c_part3.md` §11.1 (AS), (EP′).

Route (as in the notes): Mathlib's Abel-summation formula for L-series
(`LSeries_eq_mul_integral`) on `Re s > 1`, holomorphy of `s ↦ ∫_1^∞ g(t) t^{-s-1} dt` on
`Re s > 0` for bounded measurable `g` (differentiation under the integral sign), and the
identity theorem on the connected half-plane `Re s > 0`. For `ζ` the pole at `s = 1` is handled
through `(s-1)ζ(s)`, whose singularity at `1` is removable (Mathlib `riemannZeta_residue_one`).
-/
import Goldbach.Analytic.LowerBoundL
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Function.Floor

open Complex Set MeasureTheory Filter Topology

namespace Goldbach.Analytic

noncomputable section

/-! ### Holomorphy of `∫_1^∞ g(t) t^{-s-1} dt` on `Re s > 0` -/

/-- `I_g(s) := ∫_1^∞ g(t) t^{-(s+1)} dt`. -/
def abelInt (g : ℝ → ℂ) (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), g t * (t : ℂ) ^ (-(s + 1))

lemma norm_abelIntegrand_le {g : ℝ → ℂ} {B : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) (s : ℂ) {t : ℝ}
    (ht : 0 < t) : ‖g t * (t : ℂ) ^ (-(s + 1))‖ ≤ B * t ^ (-(s.re + 1)) := by
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht]
  simp only [neg_re, add_re, one_re]
  exact mul_le_mul_of_nonneg_right (hg t) (Real.rpow_nonneg ht.le _)

lemma aestronglyMeasurable_abelIntegrand {g : ℝ → ℂ} (hgm : Measurable g) (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => g t * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi (1 : ℝ))) :=
  (hgm.mul (measurable_ofReal.pow_const _)).aestronglyMeasurable

lemma integrableOn_abelIntegrand {g : ℝ → ℂ} {B : ℝ} (hgm : Measurable g)
    (hg : ∀ t, ‖g t‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => g t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) zero_lt_one).const_mul B)
    (aestronglyMeasurable_abelIntegrand hgm s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_abelIntegrand_le hg s (lt_trans zero_lt_one ht)

/-- `‖I_g(s)‖ ≤ B / Re s` for `‖g‖ ≤ B`, `Re s > 0`. -/
lemma norm_abelInt_le {g : ℝ → ℂ} {B : ℝ} (hg : ∀ t, ‖g t‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    ‖abelInt g s‖ ≤ B / s.re := by
  have ha : -(s.re + 1) < -1 := by linarith
  have hint := (integrableOn_Ioi_rpow_of_lt ha zero_lt_one).const_mul B
  calc ‖abelInt g s‖ ≤ ∫ t in Ioi (1 : ℝ), B * t ^ (-(s.re + 1)) := by
        refine norm_integral_le_of_norm_le hint ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact norm_abelIntegrand_le hg s (lt_trans zero_lt_one ht)
    _ = B / s.re := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt ha zero_lt_one, Real.one_rpow]
        have : -(s.re + 1) + 1 = -s.re := by ring
        rw [this, div_neg, neg_div, neg_neg, mul_one_div]

/-- `I_g` is holomorphic on `Re s > 0` for bounded measurable `g`. -/
lemma differentiableOn_abelInt {g : ℝ → ℂ} {B : ℝ} (hgm : Measurable g) (hB : 0 ≤ B)
    (hg : ∀ t, ‖g t‖ ≤ B) : DifferentiableOn ℂ (abelInt g) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  set c : ℝ := s₀.re / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  have hball : ∀ s ∈ Metric.ball s₀ c, c < s.re := by
    intro s hs
    have h1 : |s.re - s₀.re| < c := by
      have := abs_re_le_norm (s - s₀)
      rw [Metric.mem_ball, dist_eq_norm] at hs
      simp only [sub_re] at this; linarith
    rw [abs_lt] at h1; rw [hc] at h1 ⊢; linarith
  set F' : ℂ → ℝ → ℂ := fun s t => g t * ((t : ℂ) ^ (-(s + 1)) * Complex.log t * (-1)) with hF'
  have hexp : -(c / 2) - 1 < -1 := by linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1 : ℝ)))
    (F := fun s t => g t * (t : ℂ) ^ (-(s + 1))) (F' := F')
    (bound := fun t : ℝ => B * (2 / c) * t ^ (-(c / 2) - 1))
    (x₀ := s₀) (Metric.ball_mem_nhds s₀ hcpos)
    (Eventually.of_forall fun s => aestronglyMeasurable_abelIntegrand hgm s)
    (integrableOn_abelIntegrand hgm hg hs₀')
    ((hgm.mul (((measurable_ofReal.pow_const _).mul
      (measurable_ofReal.clog)).mul_const _)).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      have ht1 : (1 : ℝ) < t := ht
      have ht0 : (0 : ℝ) < t := by linarith
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
      have hcs := hball s hs
      have e1 : ‖F' s t‖ = ‖g t‖ * (t ^ (-(s.re + 1)) * Real.log t) := by
        simp only [hF', norm_mul, norm_neg, norm_one, mul_one, norm_cpow_eq_rpow_re_of_pos ht0,
          neg_re, add_re, one_re]
        rw [← ofReal_log ht0.le, norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
      rw [e1]
      have hlog : Real.log t ≤ t ^ (c / 2) / (c / 2) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(c + 1)) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have hprod : t ^ (-(s.re + 1)) * Real.log t ≤ (2 / c) * t ^ (-(c / 2) - 1) := by
        calc t ^ (-(s.re + 1)) * Real.log t ≤ t ^ (-(c + 1)) * (t ^ (c / 2) / (c / 2)) :=
              mul_le_mul hpow hlog hlog0 (Real.rpow_nonneg ht0.le _)
          _ = (2 / c) * (t ^ (-(c + 1)) * t ^ (c / 2)) := by field_simp
          _ = (2 / c) * t ^ (-(c / 2) - 1) := by
              rw [← Real.rpow_add ht0]; congr 2; ring
      calc ‖g t‖ * (t ^ (-(s.re + 1)) * Real.log t) ≤ B * ((2 / c) * t ^ (-(c / 2) - 1)) :=
            mul_le_mul (hg t) hprod (mul_nonneg (Real.rpow_nonneg ht0.le _) hlog0) hB
        _ = B * (2 / c) * t ^ (-(c / 2) - 1) := by ring)
    ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul (B * (2 / c)))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
      have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      exact (h1.const_cpow (Or.inl (ofReal_ne_zero.2 ht0.ne'))).const_mul (g t))
  exact key.2.differentiableAt.differentiableWithinAt

/-! ### Bounded partial sums of a non-trivial character -/

variable {N : ℕ} [NeZero N]

/-- Sum of a non-trivial character over `N` consecutive integers vanishes. -/
lemma sum_range_block {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ∑ k ∈ Finset.range N, χ ((n + k : ℕ) : ZMod N) = 0 := by
  have h : ∑ k ∈ Finset.range N, χ ((n + k : ℕ) : ZMod N) = ∑ a : ZMod N, χ a := by
    rw [Finset.sum_range (fun k => χ ((n + k : ℕ) : ZMod N))]
    refine Fintype.sum_bijective (fun i : Fin N => ((n + i : ℕ) : ZMod N)) ?_ _ _
      (fun i => rfl)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j hij => ?_, by simp [ZMod.card]⟩
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hij
    have h2 : (i : ℕ) ≡ (j : ℕ) [MOD N] := Nat.ModEq.add_left_cancel' n h1
    unfold Nat.ModEq at h2
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h2
    exact Fin.ext h2
  rw [h]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- `P(m) = ∑_{k < m} χ(k)`. -/
def charPartialSum (χ : DirichletCharacter ℂ N) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range m, χ (k : ZMod N)

lemma charPartialSum_mul_add {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (q r : ℕ) :
    charPartialSum χ (N * q + r) = charPartialSum χ r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show N * (q + 1) + r = (N * q + r) + N by ring, charPartialSum, Finset.sum_range_add,
      ← charPartialSum, ih, sum_range_block hχ, add_zero]

lemma norm_charPartialSum_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (m : ℕ) :
    ‖charPartialSum χ m‖ ≤ N := by
  rw [← Nat.div_add_mod m N, charPartialSum_mul_add hχ]
  calc ‖charPartialSum χ (m % N)‖ ≤ ∑ k ∈ Finset.range (m % N), ‖χ (k : ZMod N)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (m % N), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => DirichletCharacter.norm_le_one χ _
    _ = (m % N : ℕ) := by simp
    _ ≤ N := by exact_mod_cast (Nat.mod_lt m (Nat.pos_of_ne_zero (NeZero.ne N))).le

/-- `|S_χ(n)| ≤ N` for `χ ≠ 1`, `S_χ(n) = ∑_{1 ≤ k ≤ n} χ(k)` (notes (AS)(a), `|S_χ| ≤ q`). -/
lemma norm_charSum_Icc_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)‖ ≤ N := by
  have hN : N ≠ 1 := fun h => hχ (DirichletCharacter.level_one' χ h)
  have e : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N) = charPartialSum χ (n + 1) := by
    intro n
    induction n with
    | zero => simp [charPartialSum, χ.map_zero' hN]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, charPartialSum, charPartialSum,
        Finset.sum_range_succ _ (n + 1)]
  rw [e]; exact norm_charPartialSum_le hχ _

/-! ### (AS)(a) -/

/-- `S_χ(t) = ∑_{1 ≤ k ≤ t} χ(k)` as a function of real `t`. -/
def charSumFloor (χ : DirichletCharacter ℂ N) (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod N)

omit [NeZero N] in
lemma measurable_charSumFloor (χ : DirichletCharacter ℂ N) : Measurable (charSumFloor χ) :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N))).comp
    Nat.measurable_floor

/-- **(AS)(a)** — paper Lemma B.1(a) (`lem:AS`), notes `lemmas_4c_part3.md` §11.1 (AS)(a): for a
non-trivial character `χ` mod `N` (in particular χ primitive of conductor `N > 1`) and
`Re s > 0`: `L(s,χ) = s ∫_1^∞ S_χ(x) x^{-s-1} dx` and `|L(s,χ)| ≤ N|s|/Re s`. -/
theorem AS_a {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = s * abelInt (charSumFloor χ) s ∧
      ‖DirichletCharacter.LFunction χ s‖ ≤ N * ‖s‖ / s.re := by
  have hgB : ∀ t, ‖charSumFloor χ t‖ ≤ N := fun t => norm_charSum_Icc_le hχ _
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hUo
  have hG : AnalyticOnNhd ℂ (fun s => s * abelInt (charSumFloor χ) s) U :=
    (differentiableOn_id.mul (differentiableOn_abelInt (measurable_charSumFloor χ)
      (Nat.cast_nonneg N) hgB)).analyticOnNhd hUo
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun m : ℕ => χ (m : ZMod N)) k)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (N : ℝ) (Eventually.of_forall fun n => ?_)
    simp only [Real.rpow_zero, norm_one, mul_one]
    exact norm_charSum_Icc_le hχ n
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 2] fun s => s * abelInt (charSumFloor χ) s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz,
      LSeries_eq_mul_integral _ le_rfl (by linarith : (0 : ℝ) < z.re)
        (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz) hO]
    rfl
  have h2U : (2 : ℂ) ∈ U := by simp [hU]
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG
    (convex_halfSpace_re_gt 0).isPreconnected h2U hev hs
  refine ⟨heq, ?_⟩
  rw [heq, norm_mul]
  calc ‖s‖ * ‖abelInt (charSumFloor χ) s‖ ≤ ‖s‖ * (N / s.re) :=
        mul_le_mul_of_nonneg_left (norm_abelInt_le hgB hs) (norm_nonneg _)
    _ = N * ‖s‖ / s.re := by ring

/-! ### (AS)(b) -/

/-- `(s-1)ζ(s)`, extended by its limit `1` at `s = 1`. -/
def zetaResidueFun : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

lemma differentiable_zetaResidueFun : Differentiable ℂ zetaResidueFun := by
  have hne : ∀ z : ℂ, z ≠ 1 → DifferentiableAt ℂ zetaResidueFun z := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) z :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact Function.update_of_ne hw _ _
  intro z
  by_cases hz : z = 1
  · subst hz
    refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with w hw using hne w hw
    · exact continuousAt_update_same.2 riemannZeta_residue_one
  · exact hne z hz

/-- `{t}` as a complex-valued function. -/
def fractC (t : ℝ) : ℂ := ((Int.fract t : ℝ) : ℂ)

lemma norm_fractC_le (t : ℝ) : ‖fractC t‖ ≤ 1 := by
  rw [fractC, norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg t)]
  exact (Int.fract_lt_one t).le

lemma measurable_fractC : Measurable fractC :=
  show Measurable (fun t : ℝ => ((Int.fract t : ℝ) : ℂ)) from measurable_ofReal.comp measurable_fract

/-- The identity on `Re s > 1`. -/
lemma zeta_eq_abel_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * abelInt fractC s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k)
      =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp
  rw [← LSeries_one_eq_riemannZeta hs,
    LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_one_iff.2 hs) hO]
  have hs0 : (0 : ℝ) < s.re := by linarith
  have hfl : ∀ t ∈ Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s + 1))
      = (t : ℂ) ^ (-s) - fractC t * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have hsum : (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℕ) : ℂ) := by simp
    have hfloor : ((⌊t⌋₊ : ℕ) : ℝ) = t - Int.fract t := by
      rw [Int.self_sub_fract, natCast_floor_eq_intCast_floor ht0.le]
    have hpow : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      have htne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
      calc (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
            rw [cpow_one]
        _ = (t : ℂ) ^ ((1 : ℂ) + -(s + 1)) := (cpow_add _ _ htne).symm
        _ = (t : ℂ) ^ (-s) := by congr 1; ring
    rw [hsum, show ((⌊t⌋₊ : ℕ) : ℂ) = (((⌊t⌋₊ : ℕ) : ℝ) : ℂ) by push_cast; rfl, hfloor, fractC]
    push_cast
    rw [sub_mul, hpow]
  rw [setIntegral_congr_fun measurableSet_Ioi hfl, integral_sub]
  · rw [integral_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one]
    have hs1 : s - 1 ≠ 0 := fun h => by
      have := congrArg re h; simp at this; linarith
    have h1s : -s + 1 ≠ 0 := fun h => hs1 (by linear_combination -h)
    simp only [ofReal_one, one_cpow]
    rw [abelInt]
    field_simp
    ring
  · exact integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  · exact integrableOn_abelIntegrand measurable_fractC norm_fractC_le hs0

/-- **(AS)(b)** — paper Lemma B.1(b) (`lem:AS`), notes `lemmas_4c_part3.md` §11.1 (AS)(b): for
`Re s > 0`, `s ≠ 1`: `ζ(s) = s/(s-1) - s ∫_1^∞ {x} x^{-s-1} dx` and
`|ζ(s)| ≤ |s|/|s-1| + |s|/Re s`. -/
theorem AS_b {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * abelInt fractC s ∧
      ‖riemannZeta s‖ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by
  set U : Set ℂ := {s : ℂ | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : AnalyticOnNhd ℂ zetaResidueFun U :=
    differentiable_zetaResidueFun.differentiableOn.analyticOnNhd hUo
  have hG : AnalyticOnNhd ℂ (fun s => s - s * (s - 1) * abelInt fractC s) U := by
    refine DifferentiableOn.analyticOnNhd ?_ hUo
    refine differentiableOn_id.sub ?_
    exact (differentiableOn_id.mul (differentiableOn_id.sub_const 1)).mul
      (differentiableOn_abelInt measurable_fractC zero_le_one norm_fractC_le)
  have hev : zetaResidueFun =ᶠ[𝓝 2] fun s => s - s * (s - 1) * abelInt fractC s := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz1 : z ≠ 1 := fun h => by rw [h] at hz; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    rw [zetaResidueFun, Function.update_of_ne hz1, zeta_eq_abel_of_one_lt_re hz]
    field_simp
  have h2U : (2 : ℂ) ∈ U := by simp [hU]
  have heq := hF.eqOn_of_preconnected_of_eventuallyEq hG
    (convex_halfSpace_re_gt 0).isPreconnected h2U hev hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have hz : riemannZeta s = s / (s - 1) - s * abelInt fractC s := by
    have h := heq
    simp only [zetaResidueFun, Function.update_of_ne hs1] at h
    field_simp
    linear_combination h
  refine ⟨hz, ?_⟩
  rw [hz]
  calc ‖s / (s - 1) - s * abelInt fractC s‖ ≤ ‖s / (s - 1)‖ + ‖s * abelInt fractC s‖ :=
        norm_sub_le _ _
    _ ≤ ‖s‖ / ‖s - 1‖ + ‖s‖ * (1 / s.re) := by
        rw [norm_div, norm_mul]
        gcongr
        exact norm_abelInt_le norm_fractC_le hs
    _ = ‖s‖ / ‖s - 1‖ + ‖s‖ / s.re := by ring

/-! ### (AS)(c), (d) -/

/-- **(AS)(c)** — paper Lemma B.1(c) (`lem:AS`), notes §11.1 (AS)(c): for `χ` primitive mod `N`,
`Re s ≥ 1/2` and `|Im s| ≥ 2`: `|L(s,χ)| ≤ 2N(1 + |s|)`. -/
theorem AS_c {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ} (hσ : 1 / 2 ≤ s.re)
    (ht : 2 ≤ |s.im|) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 2 * N * (1 + ‖s‖) := by
  have hs0 : 0 < s.re := by linarith
  have hsn : 0 ≤ ‖s‖ := norm_nonneg s
  by_cases hN : N = 1
  · subst hN
    rw [DirichletCharacter.LFunction_modOne_eq]
    have hs1 : s ≠ 1 := fun h => by rw [h] at ht; simp at ht; linarith
    have h1 : 2 ≤ ‖s - 1‖ := by
      calc (2 : ℝ) ≤ |s.im| := ht
        _ = |(s - 1).im| := by simp
        _ ≤ ‖s - 1‖ := abs_im_le_norm _
    have hb := (AS_b hs0 hs1).2
    have hA : ‖s‖ / ‖s - 1‖ ≤ 3 / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : ‖s‖ ≤ ‖s - 1‖ + 1 := by
        calc ‖s‖ = ‖(s - 1) + 1‖ := by ring_nf
          _ ≤ ‖s - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ = ‖s - 1‖ + 1 := by simp
      linarith
    have hB : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
      rw [div_le_iff₀ hs0]; nlinarith
    push_cast
    linarith
  · have hχ1 : χ ≠ 1 := by
      intro h; subst h
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
      exact hN hχ.symm
    have ha := (AS_a hχ1 hs0).2
    have hB : (N : ℝ) * ‖s‖ / s.re ≤ 2 * N * ‖s‖ := by
      rw [div_le_iff₀ hs0]
      have : (0 : ℝ) ≤ N * ‖s‖ := by positivity
      nlinarith
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith

/-- **(AS)(d) = (EP′)** — paper Lemma B.1(d) (`lem:AS`), notes §11.1 (EP′): for every Dirichlet
character and `Re s ≥ 2`, `|L(s,χ)| ≥ 1/ζ(2) = 6/π²` (proved in module `LowerBoundL`). -/
theorem AS_d (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 2 ≤ s.re) :
    6 / Real.pi ^ 2 ≤ ‖DirichletCharacter.LFunction χ s‖ :=
  LFunction_norm_ge χ hs

end

end Goldbach.Analytic
