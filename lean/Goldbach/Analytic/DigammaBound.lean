/-
Faz 5 M3b. An explicit bound for the digamma function `ψ = Γ'/Γ` (Mathlib `Complex.digamma`) on the
right half-plane, used in the proof of paper Lemma 5.5 (`lem:L11`):

  `‖ψ(w)‖ ≤ |log ‖w‖| + π/2 + 1/(2‖w‖) + 1/(8 σ²)`,  `σ = Re w > 0`   (`norm_digamma_le`).

The paper states the Binet form with `1/(12σ²)`; the Lean proof gives `1/(8σ²)` (weaker; the
proof of Lemma 5.5 has room for it, see `L11.lean`). Route (Mathlib has no Binet/Stirling bound
for complex `ψ`):

* `gT z = log(z+1) - log z - 1/(2z) - 1/(2(z+1))` (trapezoid defect of `∫ dx/(z+x)` on `[0,1]`);
  `gT z = -∫₀¹ x(1-x)/(z+x)³ dx` (FTC), hence `‖gT z‖ ≤ (1/8)(σ⁻² - (σ+1)⁻²)`.
* `Dψ w = ψ(w) - log w + 1/(2w)` satisfies `Dψ w - Dψ (w+1) = gT w` (`digamma_apply_add_one`).
* On the positive reals, log-convexity of `Γ` (Mathlib `Real.convexOn_log_Gamma`) gives
  `log y - 1/y ≤ ψ(y) ≤ log y`, so `Dψ(y+n) → 0` and `Dψ y = ∑ₖ gT(y+k)`.
* Both sides are holomorphic on `{Re w > δ}`; the identity theorem gives `Dψ w = ∑ₖ gT(w+k)` there.
* Summing the bound for `gT` (telescoping) gives `‖Dψ w‖ ≤ 1/(8σ²)`.
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.PSeries

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

/-! ### The trapezoid defect `gT` -/

/-- `gT z = log(z+1) - log z - 1/(2z) - 1/(2(z+1))`. -/
def gT (z : ℂ) : ℂ := log (z + 1) - log z - 1 / (2 * z) - 1 / (2 * (z + 1))

lemma ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl; simp at hz

lemma mem_slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl hz)

lemma re_add_ofReal_pos {z : ℂ} (hz : 0 < z.re) {x : ℝ} (hx : 0 ≤ x) : 0 < (z + x).re := by
  simp only [add_re, ofReal_re]; linarith

/-- FTC: `∫₀¹ x(1-x)/(z+x)³ dx = -gT z` for `Re z > 0`. -/
lemma integral_gT {z : ℂ} (hz : 0 < z.re) :
    ∫ x in (0 : ℝ)..1, ((x * (1 - x) : ℝ) : ℂ) / (z + x) ^ 3 = -gT z := by
  set F : ℝ → ℂ := fun x => -log (z + x) - (1 + 2 * z) * (z + (x : ℂ))⁻¹ +
    z * (1 + z) / 2 * ((z + (x : ℂ)) ^ 2)⁻¹
  have hne : ∀ x : ℝ, 0 ≤ x → z + x ≠ 0 := fun x hx => ne_zero_of_re_pos (re_add_ofReal_pos hz hx)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (((x * (1 - x) : ℝ) : ℂ) / (z + x) ^ 3) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hx0 : 0 ≤ x := hx.1
    have h0 := hne x hx0
    have hlin : HasDerivAt (fun y : ℝ => z + (y : ℂ)) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_add z
    have hlog := hlin.clog_real (mem_slitPlane_of_re_pos (re_add_ofReal_pos hz hx0))
    have hinv := hlin.inv h0
    have hsq : HasDerivAt (fun y : ℝ => (z + (y : ℂ)) ^ 2) (2 * (z + x) * 1) x := by
      have := hlin.mul hlin
      convert this using 1
      · funext y; simp only [Pi.mul_apply]; ring
      · ring
    have hinv2 := hsq.inv (pow_ne_zero 2 h0)
    have hF : HasDerivAt F (-(1 / (z + x)) - (1 + 2 * z) * (-(1) / (z + x) ^ 2) +
        z * (1 + z) / 2 * (-(2 * (z + x) * 1) / ((z + x) ^ 2) ^ 2)) x := by
      exact ((hlog.neg).sub (hinv.const_mul _)).add (hinv2.const_mul _)
    convert hF using 1
    push_cast
    field_simp
    ring
  have hcont : ContinuousOn (fun x : ℝ => ((x * (1 - x) : ℝ) : ℂ) / (z + x) ^ 3) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    exact ((by fun_prop : Continuous fun x : ℝ => ((x * (1 - x) : ℝ) : ℂ)).continuousAt.div
      ((continuous_const.add continuous_ofReal).pow 3).continuousAt
      (pow_ne_zero 3 (hne x hx.1))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have h1 : z + 1 ≠ 0 := by simpa using hne 1 zero_le_one
  have h0 : z ≠ 0 := ne_zero_of_re_pos hz
  simp only [F, gT, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

/-- `∫₀¹ (σ+x)⁻³ dx = (σ⁻² - (σ+1)⁻²)/2`. -/
lemma integral_inv_cube {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in (0 : ℝ)..1, 1 / (σ + x) ^ 3 = (1 / σ ^ 2 - 1 / (σ + 1) ^ 2) / 2 := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => -(1 / 2) * ((σ + y) ^ 2)⁻¹) (1 / (σ + x) ^ 3) x := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hp : 0 < σ + x := by linarith [hx.1]
    have hlin : HasDerivAt (fun y : ℝ => σ + y) 1 x := (hasDerivAt_id x).const_add σ
    have hsq : HasDerivAt (fun y : ℝ => (σ + y) ^ 2) (2 * (σ + x) ^ 1 * 1) x := hlin.pow 2
    have h := (hsq.inv (by positivity)).const_mul (-(1 / 2 : ℝ))
    convert h using 1
    field_simp
  have hcont : ContinuousOn (fun x : ℝ => 1 / (σ + x) ^ 3) (uIcc 0 1) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    have hp : 0 < σ + x := by linarith [hx.1]
    exact (continuousAt_const.div (by fun_prop) (by positivity)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  field_simp
  simp only [add_zero]
  ring

/-- `‖gT z‖ ≤ (σ⁻² - (σ+1)⁻²)/8`, `σ = Re z > 0`. -/
lemma norm_gT_le {z : ℂ} (hz : 0 < z.re) :
    ‖gT z‖ ≤ (1 / z.re ^ 2 - 1 / (z.re + 1) ^ 2) / 8 := by
  have hI := integral_gT hz
  rw [← norm_neg, ← hI]
  have hb : ‖∫ x in (0 : ℝ)..1, ((x * (1 - x) : ℝ) : ℂ) / (z + x) ^ 3‖ ≤
      ∫ x in (0 : ℝ)..1, (1 / 4) * (1 / (z.re + x) ^ 3) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun x hx => ?_) ?_
    · have hx0 : 0 ≤ x := hx.1.le
      have hx1 : x ≤ 1 := hx.2
      have hp : 0 < z.re + x := by linarith
      have hre : z.re + x ≤ ‖z + x‖ := by
        have := Complex.re_le_norm (z + x)
        simpa using this
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith)]
      have hpow : (z.re + x) ^ 3 ≤ ‖z + (x : ℂ)‖ ^ 3 := pow_le_pow_left₀ hp.le hre 3
      have hq : 0 < (z.re + x) ^ 3 := by positivity
      rw [div_le_iff₀ (lt_of_lt_of_le hq hpow)]
      calc x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
        _ = (1 / 4) * (1 / (z.re + x) ^ 3) * (z.re + x) ^ 3 := by field_simp
        _ ≤ (1 / 4) * (1 / (z.re + x) ^ 3) * ‖z + (x : ℂ)‖ ^ 3 := by gcongr
    · refine ContinuousOn.intervalIntegrable fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      have hp : 0 < z.re + x := by linarith [hx.1]
      exact (continuousAt_const.mul (continuousAt_const.div (by fun_prop) (by positivity))).continuousWithinAt
  refine hb.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_inv_cube hz]
  ring

/-- Coarser form used for uniform summability: `‖gT z‖ ≤ 1/(4σ³)`. -/
lemma norm_gT_le' {z : ℂ} (hz : 0 < z.re) : ‖gT z‖ ≤ 1 / (4 * z.re ^ 3) := by
  refine (norm_gT_le hz).trans ?_
  set a := z.re
  have ha : 0 < a := hz
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have : 1 / a ^ 2 - 1 / (a + 1) ^ 2 = (2 * a + 1) / (a ^ 2 * (a + 1) ^ 2) := by
    field_simp; ring
  rw [this, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [pow_pos ha 3, pow_pos ha 4, pow_pos ha 5, pow_pos ha 2]

/-! ### The Binet remainder `Dψ` -/

/-- `Dψ w = ψ(w) - log w + 1/(2w)`. -/
def Dpsi (w : ℂ) : ℂ := digamma w - log w + 1 / (2 * w)

lemma not_neg_nat_of_re_pos {w : ℂ} (hw : 0 < w.re) : ∀ m : ℕ, w ≠ -(m : ℂ) := by
  intro m h
  have := congrArg re h
  simp at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma Dpsi_sub_Dpsi_add_one {w : ℂ} (hw : 0 < w.re) : Dpsi w - Dpsi (w + 1) = gT w := by
  have h0 := ne_zero_of_re_pos hw
  have h1 : w + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  rw [Dpsi, Dpsi, digamma_apply_add_one w (not_neg_nat_of_re_pos hw), gT]
  field_simp
  ring

lemma Dpsi_eq_sum_add {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    Dpsi w = ∑ k ∈ Finset.range n, gT (w + k) + Dpsi (w + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hwn : 0 < (w + n).re := by
      simp only [add_re, natCast_re]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [ih, Finset.sum_range_succ, ← Dpsi_sub_Dpsi_add_one hwn]
    push_cast
    ring_nf

/-! ### Real points -/

/-- At a positive real point, `ψ` is real: `ψ(y) = Γ'(y)/Γ(y)` (real Gamma). -/
lemma digamma_ofReal {y : ℝ} (hy : 0 < y) :
    digamma (y : ℂ) = ((deriv Real.Gamma y / Real.Gamma y : ℝ) : ℂ) := by
  have hm : ∀ m : ℕ, (y : ℂ) ≠ -(m : ℂ) := not_neg_nat_of_re_pos (by simpa using hy)
  have hC : HasDerivAt Gamma (deriv Gamma (y : ℂ)) (y : ℂ) :=
    (differentiableAt_Gamma _ hm).hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => Gamma (x : ℂ)) (deriv Gamma (y : ℂ)) y := hC.comp_ofReal
  have hmR : ∀ m : ℕ, y ≠ -(m : ℝ) := by
    intro m h; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h2 : HasDerivAt (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) ((deriv Real.Gamma y : ℝ) : ℂ) y :=
    (Real.differentiableAt_Gamma hmR).hasDerivAt.ofReal_comp
  have h1' : HasDerivAt (fun x : ℝ => ((Real.Gamma x : ℝ) : ℂ)) (deriv Gamma (y : ℂ)) y := by
    simpa only [Complex.Gamma_ofReal] using h1
  have he : deriv Gamma (y : ℂ) = ((deriv Real.Gamma y : ℝ) : ℂ) := h1'.unique h2
  rw [digamma_def, logDeriv_apply, he, Complex.Gamma_ofReal]
  push_cast; rfl

/-- Log-convexity of `Γ`: for `y > 0`, `log y - 1/y ≤ ψ(y) ≤ log y` (real `ψ = Γ'/Γ`). -/
lemma digamma_real_bounds {y : ℝ} (hy : 0 < y) :
    Real.log y - 1 / y ≤ deriv Real.Gamma y / Real.Gamma y ∧
      deriv Real.Gamma y / Real.Gamma y ≤ Real.log y := by
  set f : ℝ → ℝ := Real.log ∘ Real.Gamma
  have hconv : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have hmR : ∀ x : ℝ, 0 < x → ∀ m : ℕ, x ≠ -(m : ℝ) := by
    intro x hx m h; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (deriv Real.Gamma x / Real.Gamma x) x := by
    intro x hx
    exact (Real.differentiableAt_Gamma (hmR x hx)).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne'
  have hslope : ∀ x : ℝ, 0 < x → slope f x (x + 1) = Real.log x := by
    intro x hx
    rw [slope_def_field]
    simp only [f, Function.comp, Real.Gamma_add_one hx.ne']
    rw [Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
    ring
  have hy1 : 0 < y + 1 := by linarith
  have hup := hconv.deriv_le_slope (mem_Ioi.2 hy) (mem_Ioi.2 hy1) (by linarith)
    (hderiv y hy).differentiableAt
  have hlo := hconv.slope_le_deriv (mem_Ioi.2 hy) (mem_Ioi.2 hy1) (by linarith)
    (hderiv (y + 1) hy1).differentiableAt
  rw [(hderiv y hy).deriv, hslope y hy] at hup
  rw [(hderiv (y + 1) hy1).deriv, hslope y hy] at hlo
  -- `ψ(y+1) = ψ(y) + 1/y`
  have hrec : deriv Real.Gamma (y + 1) / Real.Gamma (y + 1) =
      deriv Real.Gamma y / Real.Gamma y + 1 / y := by
    have h := digamma_apply_add_one (y : ℂ) (not_neg_nat_of_re_pos (by simpa using hy))
    rw [digamma_ofReal hy, show (y : ℂ) + 1 = ((y + 1 : ℝ) : ℂ) by push_cast; ring,
      digamma_ofReal hy1] at h
    have h' := congrArg re h
    simpa using h'
  rw [hrec] at hlo
  exact ⟨by linarith, hup⟩

lemma norm_Dpsi_ofReal_le {y : ℝ} (hy : 0 < y) : ‖Dpsi (y : ℂ)‖ ≤ 1 / (2 * y) := by
  obtain ⟨hlo, hup⟩ := digamma_real_bounds hy
  have : Dpsi (y : ℂ) = ((deriv Real.Gamma y / Real.Gamma y - Real.log y + 1 / (2 * y) : ℝ) : ℂ) := by
    rw [Dpsi, digamma_ofReal hy, ← ofReal_log hy.le]; push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have h2 : 1 / y = 2 * (1 / (2 * y)) := by field_simp
  constructor <;> linarith

/-! ### Summability of `k ↦ gT(w+k)` -/

lemma summable_inv_cube {δ : ℝ} (hδ : 0 < δ) :
    Summable fun k : ℕ => 1 / (4 * (δ + k) ^ 3) := by
  have h := (Real.summable_one_div_nat_add_rpow δ 3).2 (by norm_num)
  refine (h.mul_left (1 / 4)).congr fun k => ?_
  have hp : 0 < (k : ℝ) + δ := by positivity
  rw [abs_of_pos hp, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  ring

lemma norm_gT_add_le {w : ℂ} {δ : ℝ} (hδ : 0 < δ) (hw : δ < w.re) (k : ℕ) :
    ‖gT (w + k)‖ ≤ 1 / (4 * (δ + k) ^ 3) := by
  have hwk : 0 < (w + k).re := by
    simp only [add_re, natCast_re]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine (norm_gT_le' hwk).trans ?_
  have hre : (w + k).re = w.re + k := by simp
  rw [hre]
  gcongr

lemma summable_gT {w : ℂ} (hw : 0 < w.re) : Summable fun k : ℕ => gT (w + k) :=
  Summable.of_norm_bounded (summable_inv_cube (half_pos hw))
    (norm_gT_add_le (half_pos hw) (by linarith))

/-- `T w = ∑ₖ gT(w+k)`. -/
def Tsum (w : ℂ) : ℂ := ∑' k : ℕ, gT (w + k)

lemma Dpsi_ofReal_eq_Tsum {y : ℝ} (hy : 0 < y) : Dpsi (y : ℂ) = Tsum y := by
  have hw : 0 < (y : ℂ).re := by simpa using hy
  have ht := (summable_gT hw).hasSum.tendsto_sum_nat
  have hD : Tendsto (fun n : ℕ => Dpsi ((y : ℂ) + n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n : ℕ => 1 / (2 * (y + n))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      refine Tendsto.const_mul_atTop (by norm_num) ?_
      exact tendsto_atTop_add_const_left _ y tendsto_natCast_atTop_atTop
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    have hyn : 0 < y + n := by positivity
    have := norm_Dpsi_ofReal_le hyn
    push_cast at this
    exact this
  have hP : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT ((y : ℂ) + k)) atTop
      (𝓝 (Dpsi (y : ℂ))) := by
    have e : (fun n : ℕ => ∑ k ∈ Finset.range n, gT ((y : ℂ) + k)) =
        fun n : ℕ => Dpsi (y : ℂ) - Dpsi ((y : ℂ) + n) := by
      funext n; rw [Dpsi_eq_sum_add hw n]; ring
    rw [e]; simpa using (tendsto_const_nhds (x := Dpsi (y : ℂ))).sub hD
  exact tendsto_nhds_unique hP ht

/-! ### Holomorphy and the identity theorem -/

lemma differentiableOn_Tsum {δ : ℝ} (hδ : 0 < δ) :
    DifferentiableOn ℂ Tsum {w : ℂ | δ < w.re} := by
  have hU : IsOpen {w : ℂ | δ < w.re} := isOpen_lt continuous_const continuous_re
  show DifferentiableOn ℂ (fun w => ∑' k : ℕ, gT (w + k)) _
  refine differentiableOn_tsum_of_summable_norm (summable_inv_cube hδ) (fun k => ?_) hU
    (fun k w hw => norm_gT_add_le hδ hw k)
  intro w hw
  have hw' : δ < w.re := hw
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hw0 : 0 < (w + k).re := by simp only [add_re, natCast_re]; linarith
  have hw1 : 0 < (w + k + 1).re := by simp only [add_re, natCast_re, one_re]; linarith
  have h0 := ne_zero_of_re_pos hw0
  have h1 := ne_zero_of_re_pos hw1
  have hA : DifferentiableAt ℂ (fun w : ℂ => w + (k : ℂ)) w := by fun_prop
  have hB : DifferentiableAt ℂ (fun w : ℂ => w + (k : ℂ) + 1) w := by fun_prop
  apply DifferentiableAt.differentiableWithinAt
  simp only [gT]
  exact (((hB.clog (mem_slitPlane_of_re_pos hw1)).sub (hA.clog (mem_slitPlane_of_re_pos hw0))).sub
    ((differentiableAt_const _).div (hA.const_mul 2) (mul_ne_zero two_ne_zero h0))).sub
    ((differentiableAt_const _).div (hB.const_mul 2) (mul_ne_zero two_ne_zero h1))

lemma differentiableOn_Dpsi : DifferentiableOn ℂ Dpsi {w : ℂ | 0 < w.re} := by
  have hU : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hG : DifferentiableOn ℂ Gamma {w : ℂ | 0 < w.re} := fun w hw =>
    (differentiableAt_Gamma w (not_neg_nat_of_re_pos hw)).differentiableWithinAt
  have hG' := hG.deriv hU
  intro w hw
  have hw' : 0 < w.re := hw
  have h0 := ne_zero_of_re_pos hw'
  have e : Dpsi = fun w => deriv Gamma w / Gamma w - log w + 1 / (2 * w) := by
    funext z; rw [Dpsi, digamma_def, logDeriv_apply]
  rw [e]
  apply DifferentiableAt.differentiableWithinAt
  exact ((((hG'.differentiableAt (hU.mem_nhds hw)).div
    ((hG.differentiableAt (hU.mem_nhds hw))) (Gamma_ne_zero (not_neg_nat_of_re_pos hw')))).sub
    (differentiableAt_id.clog (mem_slitPlane_of_re_pos hw'))).add
    ((differentiableAt_const _).div (differentiableAt_id.const_mul 2) (mul_ne_zero two_ne_zero h0))

/-- **Binet-type series** `ψ(w) - log w + 1/(2w) = ∑ₖ gT(w+k)` on `Re w > 0` (identity theorem). -/
theorem Dpsi_eq_Tsum {w : ℂ} (hw : 0 < w.re) : Dpsi w = Tsum w := by
  set δ : ℝ := min (w.re / 2) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (half_pos hw) (by norm_num)
  set U : Set ℂ := {z : ℂ | δ < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hwU : w ∈ U := show δ < w.re from lt_of_le_of_lt (min_le_left _ _) (half_lt_self hw)
  have h1U : (1 : ℂ) ∈ U := show δ < (1 : ℂ).re from by
    simp only [one_re]; linarith [min_le_right (w.re / 2) (1 / 2 : ℝ)]
  have hf : AnalyticOnNhd ℂ Dpsi U :=
    (differentiableOn_Dpsi.mono fun z (hz : δ < z.re) => show 0 < z.re by linarith).analyticOnNhd hUo
  have hg : AnalyticOnNhd ℂ Tsum U := (differentiableOn_Tsum hδ).analyticOnNhd hUo
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt δ).isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), Dpsi z = Tsum z := by
    have ht : Tendsto (fun n : ℕ => (((1 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h
        have h2 := (continuous_ofReal.tendsto 1).comp h
        simp only [Function.comp_def, ofReal_one] at h2
        exact h2
      · show _ ∈ ({1}ᶜ : Set ℂ)
        rw [mem_compl_iff, mem_singleton_iff]
        intro h
        have h' := congrArg re h
        simp only [ofReal_re, one_re] at h'
        have : 0 < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    refine ht.frequently (Frequently.of_forall fun n => ?_)
    exact Dpsi_ofReal_eq_Tsum (by positivity)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hpre h1U hfreq hwU

/-- `‖ψ(w) - log w + 1/(2w)‖ ≤ 1/(8σ²)`, `σ = Re w > 0`. -/
theorem norm_Dpsi_le {w : ℂ} (hw : 0 < w.re) : ‖Dpsi w‖ ≤ 1 / (8 * w.re ^ 2) := by
  rw [Dpsi_eq_Tsum hw, Tsum]
  have hk : ∀ k : ℕ, 0 < (w + k).re := fun k => by
    simp only [add_re, natCast_re]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hsn : Summable fun k : ℕ => ‖gT (w + k)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_gT_add_le (half_pos hw) (by linarith))
      (summable_inv_cube (half_pos hw))
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  refine Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun n => ?_
  set f : ℕ → ℝ := fun k => 1 / (w.re + k) ^ 2
  have hterm : ∀ k : ℕ, ‖gT (w + k)‖ ≤ (f k - f (k + 1)) / 8 := by
    intro k
    have h := norm_gT_le (hk k)
    simp only [add_re, natCast_re] at h
    simp only [f]
    push_cast
    convert h using 3
    ring
  calc ∑ k ∈ Finset.range n, ‖gT (w + k)‖ ≤ ∑ k ∈ Finset.range n, (f k - f (k + 1)) / 8 :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = (f 0 - f n) / 8 := by rw [← Finset.sum_div, Finset.sum_range_sub']
    _ ≤ 1 / (8 * w.re ^ 2) := by
        have : 0 ≤ f n := by simp only [f]; positivity
        simp only [f, Nat.cast_zero, add_zero]
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
        have e : 1 / (8 * w.re ^ 2) * 8 = 1 / w.re ^ 2 := by field_simp
        rw [e]
        simp only [f] at this
        linarith

/-- **Digamma bound** on the right half-plane:
`‖ψ(w)‖ ≤ |log ‖w‖| + π/2 + 1/(2‖w‖) + 1/(8σ²)`, `σ = Re w > 0`. -/
theorem norm_digamma_le {w : ℂ} (hw : 0 < w.re) :
    ‖digamma w‖ ≤ |Real.log ‖w‖| + Real.pi / 2 + 1 / (2 * ‖w‖) + 1 / (8 * w.re ^ 2) := by
  have e : digamma w = log w - 1 / (2 * w) + Dpsi w := by rw [Dpsi]; ring
  rw [e]
  have hlog : ‖log w‖ ≤ |Real.log ‖w‖| + Real.pi / 2 := by
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [log_re, log_im]
    gcongr
    exact abs_arg_le_pi_div_two_iff.2 hw.le
  have hinv : ‖1 / (2 * w)‖ = 1 / (2 * ‖w‖) := by
    rw [norm_div, norm_one, norm_mul]; norm_num
  have h3 := norm_Dpsi_le hw
  calc ‖log w - 1 / (2 * w) + Dpsi w‖ ≤ ‖log w‖ + ‖1 / (2 * w)‖ + ‖Dpsi w‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ _ := by rw [hinv]; linarith

end

end Goldbach.Analytic
