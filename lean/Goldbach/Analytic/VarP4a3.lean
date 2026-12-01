/-
Faz 5 M7d (Z3). Paper §8, Lemma `lem:P4a`(3): for `N ≥ N_*` and `0 < t₀ ≤ 1`,
`A₁ ≤ (λN/2)(log(λN/2) − γ_E) + ε_{A1}` (GRH, D1, D2); then `A1bound_holds`, `P4a5` (Lemma `lem:P4a`(5)) and
`Imaj_holds : Imaj` (Lemma `lem:sharpmaj`, second inequality; `VarAssembly.lean` statement unchanged).

Notation: `x = 2/(λN) ≤ 1/2`, `F(y) = Σ Λ(n)e^{−ny}` (`Fr`), `E₁(a) = ∫_a^∞ e^{−t}t^{−1}dt` (`E1i`), `C = 𝗓₀x^{−1/2} + 𝖽₀`.
The proof follows the six steps of the paper with three local differences (same statement, same constants; the
bound obtained is at most `ε_{A1}`):
* Steps 1+3 (Frullani + the range `t ≤ t₀`) are done per `n` on `[t₀, ∞)` only: `log n ≤ nt₀ + E₁(t₀) − E₁(nt₀)`
  (`E₁(t₀) − E₁(nt₀) = ∫_{t₀}^{nt₀} e^{−u}u^{−1}du ≥ log n − (n−1)t₀`), which is the integrated form of
  `e^{−t} − e^{−nt} ≤ nt` on `(0, t₀]`; the exchange of `Σ_n` and `∫_{t₀}^∞` (Tonelli in the paper) is
  `integral_tsum_of_summable_integral_norm`.
* Step 4: instead of the closed form `∫₀^∞ m = (log(1/x) − γ_E)/x` (with `m ≥ 0` on `(0,1]`), the equivalent bound
  `E₁(t₀) + log t₀ + γ_E ≤ t₀` is proved from `γ_E = −∫₀^∞ log t e^{−t}dt` (Mathlib), integration by parts on
  `(t₀, ∞)` and `(log t − log t₀)(e^{−t} − 1) ≥ 0` on `(0, t₀]`; together with
  `∫_{t₀}^∞ dt/(t(x+t)) = log(1 + x/t₀)/x` and `log(1 + t₀/x) ≥ t₀` (`e^{t₀} − 1 ≤ (e−1)t₀ ≤ t₀/x`, the paper's
  argument for `m ≥ 0`) this gives `∫_{t₀}^∞ m ≤ (log(1/x) − γ_E)/x`.
* Step 5, range `t > 1 − x`: the paper uses `|Δ(y)| ≤ F(y) + 1/y` and `∫F(x+t)/t ≤ c_e`; here only the lower bound
  `F(y) ≥ 0` is needed (the term `−∫F(x+t)/t` enters with a minus sign), so this range contributes
  `∫_{1−x}^∞ dt/(t(x+t)) ≤ 2` and the term `c_e ≥ 0` of `ε_{A1}` is not used.
Step 2 (`|Δ(y)| ≤ 𝗓₀y^{−1/2} + 𝖽₀`, `0 < y ≤ 1`) is `norm_fzeta_sub_inv_le` (P3c, P3c*, P3d with `q = 1`) at the real
point `Y = y`.
-/
import Goldbach.Analytic.VarImaj
import Mathlib.NumberTheory.Harmonic.GammaDeriv

open Real MeasureTheory Set Filter Topology

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Analytic Goldbach.Elementary
open scoped ArithmeticFunction.vonMangoldt

/-! ## Step 4: the exponential integral and Euler's constant -/

/-- `E₁(a) = ∫_a^∞ e^{−t}/t dt`. -/
def E1i (a : ℝ) : ℝ := ∫ t in Ioi a, Real.exp (-t) / t

lemma integrableOn_exp_neg (a : ℝ) : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi a) := by
  simpa using exp_neg_integrableOn_Ioi a one_pos

lemma integrableOn_exp_neg_div {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Ioi a) := by
  refine Integrable.mono' ((integrableOn_exp_neg a).div_const a) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
      (fun t ht => (ha.trans ht).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ha.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ha ht.le

lemma E1i_nonneg (a : ℝ) (ha : 0 < a) : 0 ≤ E1i a :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => by have : 0 < t := ha.trans ht; positivity

/-- `t ↦ log t · e^{−t}` is integrable on `(0, ∞)` (otherwise `γ_E = 0`). -/
lemma integrableOn_log_mul_exp : IntegrableOn (fun t : ℝ => Real.log t * Real.exp (-t)) (Ioi 0) := by
  by_contra h
  have h1 := Real.eulerMascheroniConstant_eq_neg_integral_log
  rw [integral_undef h, neg_zero] at h1
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith

lemma hasDerivAt_neg_exp_neg (x : ℝ) : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := by
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  convert h2.neg using 1
  ring

/-- **The Euler-constant bound** (replaces `∫₀^∞ m = (log(1/x) − γ_E)/x`): `E₁(t₀) + log t₀ + γ_E ≤ t₀`, `t₀ > 0`. -/
theorem E1i_add_log_add_euler_le {t0 : ℝ} (ht0 : 0 < t0) :
    E1i t0 + Real.log t0 + Real.eulerMascheroniConstant ≤ t0 := by
  have hI := integrableOn_log_mul_exp
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hI ht0.le
  -- integration by parts on `(t₀, ∞)`
  have hbp : ∫ t in Ioi t0, Real.log t * Real.exp (-t) = Real.log t0 * Real.exp (-t0) + E1i t0 := by
    have hu : ∀ x ∈ Ioi t0, HasDerivAt Real.log x⁻¹ x := fun x hx => Real.hasDerivAt_log (ht0.trans hx).ne'
    have hv : ∀ x ∈ Ioi t0, HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x :=
      fun x _ => hasDerivAt_neg_exp_neg x
    have huv' : IntegrableOn (Real.log * fun t : ℝ => Real.exp (-t)) (Ioi t0) :=
      hI.mono_set (Ioi_subset_Ioi ht0.le)
    have hu'v : IntegrableOn ((fun t : ℝ => t⁻¹) * fun t : ℝ => -Real.exp (-t)) (Ioi t0) := by
      refine ((integrableOn_exp_neg_div ht0).neg).congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp only [Pi.mul_apply, Pi.neg_apply]; ring
    have h0 : Tendsto (Real.log * fun t : ℝ => -Real.exp (-t)) (𝓝[>] t0)
        (𝓝 (Real.log t0 * -Real.exp (-t0))) := by
      have hc : ContinuousAt (fun t : ℝ => Real.log t * -Real.exp (-t)) t0 :=
        (Real.continuousAt_log ht0.ne').mul (by fun_prop)
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have hinf : Tendsto (Real.log * fun t : ℝ => -Real.exp (-t)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      simp only [Pi.mul_apply, norm_mul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, pow_one]
      have hl0 : 0 ≤ Real.log t := Real.log_nonneg ht
      rw [abs_of_nonneg hl0]
      exact mul_le_mul_of_nonneg_right (Real.log_le_self (by linarith)) (Real.exp_pos _).le
    have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v h0 hinf
    rw [h]
    have e : ∫ x in Ioi t0, x⁻¹ * -Real.exp (-x) = -E1i t0 := by
      unfold E1i
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      ring
    rw [e]; ring
  -- the range `(0, t₀]`
  have hlow : Real.log t0 * (1 - Real.exp (-t0)) - t0 ≤ ∫ t in (0 : ℝ)..t0, Real.log t * Real.exp (-t) := by
    have hf : IntervalIntegrable (fun t : ℝ => Real.log t * Real.exp (-t)) volume 0 t0 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
      exact hI.mono_set Ioc_subset_Ioi_self
    have hexp : IntervalIntegrable (fun t : ℝ => Real.exp (-t)) volume 0 t0 :=
      (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).intervalIntegrable _ _
    have hg : IntervalIntegrable (fun t : ℝ => Real.log t0 * Real.exp (-t) + Real.log t - Real.log t0) volume 0 t0 :=
      ((hexp.const_mul _).add intervalIntegral.intervalIntegrable_log').sub intervalIntegrable_const
    have hpt : ∀ t ∈ Ioo (0 : ℝ) t0,
        Real.log t0 * Real.exp (-t) + Real.log t - Real.log t0 ≤ Real.log t * Real.exp (-t) := by
      intro t ht
      have h1 : Real.log t - Real.log t0 ≤ 0 := by linarith [Real.log_le_log ht.1 ht.2.le]
      have h2 : Real.exp (-t) - 1 ≤ 0 := by
        have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
        linarith
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo ht0.le hg hf hpt
    have hi1 : ∫ t in (0 : ℝ)..t0, Real.exp (-t) = 1 - Real.exp (-t0) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_neg_exp_neg x) hexp]
      simp
      ring
    have hint : ∫ t in (0 : ℝ)..t0, (Real.log t0 * Real.exp (-t) + Real.log t - Real.log t0) =
        Real.log t0 * (1 - Real.exp (-t0)) - t0 := by
      rw [intervalIntegral.integral_sub ((hexp.const_mul _).add intervalIntegral.intervalIntegrable_log')
          intervalIntegrable_const,
        intervalIntegral.integral_add (hexp.const_mul _) intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_const_mul, hi1, integral_log]
      simp
      ring
    rw [hint] at hm
    exact hm
  have hγ := Real.eulerMascheroniConstant_eq_neg_integral_log
  linarith

/-! ## `∫_a^∞ dt/(t(x+t))` -/

lemma integrableOn_inv_mul_add {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1 / (t * (x + t))) (Ioi a) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ha) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine continuousOn_const.div (continuousOn_id.mul (continuousOn_const.add continuousOn_id)) ?_
    intro t ht; have : 0 < t := ha.trans ht; positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ha.trans ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg ht0.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)

/-- `∫_a^∞ dt/(t(x+t)) = (log(x+a) − log a)/x` (`a, x > 0`). -/
theorem integral_inv_mul_add {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    ∫ t in Ioi a, 1 / (t * (x + t)) = (Real.log (x + a) - Real.log a) / x := by
  have hder : ∀ t ∈ Ioi a, HasDerivAt (fun s : ℝ => (Real.log s - Real.log (x + s)) / x) (1 / (t * (x + t))) t := by
    intro t ht
    have ht0 : 0 < t := ha.trans ht
    have h1 := Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun s : ℝ => Real.log (x + s)) (1 / (x + t)) t :=
      ((hasDerivAt_id' t).const_add x).log (by linarith)
    have h3 := (h1.sub h2).div_const x
    convert h3 using 1
    field_simp
    ring
  have hint := integrableOn_inv_mul_add hx ha
  have hlim : Tendsto (fun s : ℝ => (Real.log s - Real.log (x + s)) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => 1 + x / s) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := x)).div_atTop tendsto_id
      simpa using this.const_add 1
    have h2 : Tendsto (fun s : ℝ => -Real.log (1 + x / s) / x) atTop (𝓝 0) := by
      have := ((Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1).neg.div_const x
      simpa using this
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    rw [show x + s = s * (1 + x / s) by field_simp; ring, Real.log_mul hs.ne' (by positivity)]
    ring
  have hcont : ContinuousWithinAt (fun s : ℝ => (Real.log s - Real.log (x + s)) / x) (Ici a) a := by
    refine ContinuousAt.continuousWithinAt ?_
    exact ((Real.continuousAt_log ha.ne').sub
      ((Real.continuousAt_log (by linarith : x + a ≠ 0)).comp (by fun_prop))).div_const x
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hder hint hlim]
  ring

/-- **Step 4, the main integral**: for `0 < t₀ ≤ 1` and `0 < x ≤ 1/2`,
`E₁(t₀)/x − ∫_{t₀}^∞ dt/(t(x+t)) ≤ (log(1/x) − γ_E)/x`. -/
theorem main_integral_le {x t0 : ℝ} (hx : 0 < x) (hx2 : x ≤ 1 / 2) (ht0 : 0 < t0) (ht1 : t0 ≤ 1) :
    E1i t0 / x - ∫ t in Ioi t0, 1 / (t * (x + t)) ≤ (Real.log (1 / x) - Real.eulerMascheroniConstant) / x := by
  rw [integral_inv_mul_add hx ht0]
  have hE := E1i_add_log_add_euler_le ht0
  -- `log(1 + t₀/x) ≥ t₀`: `e^{t₀} ≤ 1 + (e − 1)t₀ ≤ 1 + t₀/x`
  have hconv : Real.exp t0 ≤ 1 + (Real.exp 1 - 1) * t0 := by
    have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ 1) (by linarith : (0 : ℝ) ≤ 1 - t0) ht0.le
      (by ring : (1 - t0) + t0 = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
    linarith
  have he : Real.exp 1 - 1 ≤ 1 / x := by
    have h1 := Real.exp_one_lt_d9
    have h2 : 2 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
    linarith
  have hlog : t0 ≤ Real.log (x + t0) - Real.log x := by
    rw [← Real.log_div (by linarith) hx.ne', Real.le_log_iff_exp_le (by positivity)]
    have : 1 + (Real.exp 1 - 1) * t0 ≤ (x + t0) / x := by
      rw [show (x + t0) / x = 1 + t0 * (1 / x) by field_simp]
      nlinarith
    linarith
  rw [div_sub_div_same, div_le_div_iff_of_pos_right hx]
  have h1x : Real.log (1 / x) = -Real.log x := by rw [one_div, Real.log_inv]
  rw [h1x]
  linarith

/-- `E₁(t₀) ≤ log(1/t₀) + e^{−1}` (`0 < t₀ ≤ 1`). -/
theorem E1i_le {t0 : ℝ} (ht0 : 0 < t0) (ht1 : t0 ≤ 1) : E1i t0 ≤ Real.log (1 / t0) + 1 / Real.exp 1 := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_neg_div ht0) ht1
  have h1 : ∫ t in t0..1, Real.exp (-t) / t ≤ Real.log (1 / t0) := by
    have hc : ContinuousOn (fun t : ℝ => Real.exp (-t) / t) (Set.uIcc t0 1) := by
      refine (by fun_prop : Continuous fun t : ℝ => Real.exp (-t)).continuousOn.div continuousOn_id ?_
      intro t ht; rw [Set.uIcc_of_le ht1] at ht; exact (by linarith [ht.1] : (0:ℝ) < t).ne'
    calc ∫ t in t0..1, Real.exp (-t) / t ≤ ∫ t in t0..1, t⁻¹ := by
          refine intervalIntegral.integral_mono_on ht1 hc.intervalIntegrable
            (intervalIntegral.intervalIntegrable_inv (fun t ht => by
              rw [Set.uIcc_of_le ht1] at ht; linarith [ht.1]) continuousOn_id) fun t ht => ?_
          have ht0' : 0 < t := by linarith [ht.1]
          rw [div_eq_mul_inv]
          have : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
          nlinarith [inv_pos.2 ht0']
      _ = Real.log (1 / t0) := integral_inv_of_pos ht0 one_pos
  have h2 : ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t ≤ 1 / Real.exp 1 := by
    calc ∫ t in Ioi (1 : ℝ), Real.exp (-t) / t ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-t) := by
          refine setIntegral_mono_on (integrableOn_exp_neg_div one_pos) (integrableOn_exp_neg 1)
            measurableSet_Ioi fun t ht => ?_
          exact div_le_self (Real.exp_pos _).le (le_of_lt ht)
      _ = 1 / Real.exp 1 := by rw [integral_exp_neg_Ioi, Real.exp_neg, one_div]
  unfold E1i
  linarith

/-! ## Steps 1, 3: Frullani on `[t₀, ∞)` -/

/-- `∫_a^∞ e^{−nt}/t dt = E₁(na)` (`n ≥ 1`, `a > 0`). -/
lemma integral_exp_mul_div {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi a, Real.exp (-(n * t)) / t = E1i (n * a) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => Real.exp (-u) / u) a hn0
  have e : ∫ t in Ioi a, Real.exp (-(n * t)) / t = ∫ t in Ioi a, (n : ℝ) * (Real.exp (-(n * t)) / (n * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ha.trans ht
    field_simp
  rw [e, integral_const_mul, h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
  rfl

/-- **Steps 1 and 3 per `n`**: `log n ≤ nt₀ + E₁(t₀) − E₁(nt₀)` (`n ≥ 1`, `t₀ > 0`). -/
theorem log_le_frullani {n : ℕ} (hn : 1 ≤ n) {t0 : ℝ} (ht0 : 0 < t0) :
    Real.log n ≤ n * t0 + E1i t0 - E1i (n * t0) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : t0 ≤ n * t0 := by nlinarith
  have hs := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_exp_neg_div ht0) hle
  have hc : ContinuousOn (fun u : ℝ => Real.exp (-u) / u) (Set.uIcc t0 (n * t0)) := by
    refine (by fun_prop : Continuous fun u : ℝ => Real.exp (-u)).continuousOn.div continuousOn_id ?_
    intro u hu; rw [Set.uIcc_of_le hle] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne'
  have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume t0 (n * t0) :=
    intervalIntegral.intervalIntegrable_inv (fun u hu => by
      rw [Set.uIcc_of_le hle] at hu; exact (by linarith [hu.1] : (0 : ℝ) < u).ne') continuousOn_id
  have hm : ∫ u in t0..(n * t0), (u⁻¹ - 1) ≤ ∫ u in t0..(n * t0), Real.exp (-u) / u := by
    refine intervalIntegral.integral_mono_on hle (hinv.sub intervalIntegrable_const) hc.intervalIntegrable
      fun u hu => ?_
    have hu0 : 0 < u := by linarith [hu.1]
    have h1 := Real.add_one_le_exp (-u)
    rw [sub_le_iff_le_add, div_add_one hu0.ne', inv_eq_one_div, div_le_div_iff_of_pos_right hu0]
    linarith
  have hv : ∫ u in t0..(n * t0), (u⁻¹ - 1) = Real.log n - (n * t0 - t0) := by
    rw [intervalIntegral.integral_sub hinv intervalIntegrable_const, integral_inv_of_pos ht0 (by positivity),
      intervalIntegral.integral_const, smul_eq_mul, mul_one, mul_div_assoc, div_self ht0.ne', mul_one]
  unfold E1i at hs ⊢
  linarith

/-! ## The function `F` and Step 2 -/

/-- `F(y) = Σ_n Λ(n) e^{−ny}`. -/
def Fr (y : ℝ) : ℝ := ∑' n : ℕ, Λ n * Real.exp (-(n * y))

lemma summable_Lam_exp {y : ℝ} (hy : 0 < y) : Summable fun n : ℕ => Λ n * Real.exp (-(n * y)) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le)
    (fun n => mul_le_mul_of_nonneg_right (vonMangoldt_le_self n) (Real.exp_pos _).le) ?_
  refine (Real.summable_pow_mul_exp_neg_nat_mul 1 hy).congr fun n => ?_
  rw [pow_one, neg_mul, mul_comm y]

lemma summable_Lam_n_exp {y : ℝ} (hy : 0 < y) : Summable fun n : ℕ => Λ n * n * Real.exp (-(n * y)) := by
  refine Summable.of_nonneg_of_le (fun n => by have := ArithmeticFunction.vonMangoldt_nonneg (n := n); positivity)
    (fun n => ?_) ((Real.summable_pow_mul_exp_neg_nat_mul 2 hy).congr fun n => by rw [neg_mul, mul_comm y])
  have h := vonMangoldt_le_self n
  have : 0 ≤ (n : ℝ) * Real.exp (-(n * y)) := by positivity
  calc Λ n * n * Real.exp (-(n * y)) = Λ n * ((n : ℝ) * Real.exp (-(n * y))) := by ring
    _ ≤ (n : ℝ) * ((n : ℝ) * Real.exp (-(n * y))) := mul_le_mul_of_nonneg_right h this
    _ = (n : ℝ) ^ 2 * Real.exp (-(n * y)) := by ring

lemma Fr_nonneg (y : ℝ) : 0 ≤ Fr y :=
  tsum_nonneg fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le

/-- `F(x+t) ≤ e^{−t}F(x)` (`x > 0`, `t ≥ 0`). -/
lemma Fr_shift_le {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : Fr (x + t) ≤ Real.exp (-t) * Fr x := by
  unfold Fr
  rw [← tsum_mul_left]
  refine (summable_Lam_exp (by linarith)).tsum_le_tsum (fun n => ?_) ((summable_Lam_exp hx).mul_left _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
  have h : Real.exp (-(n * (x + t))) ≤ Real.exp (-t) * Real.exp (-(n * x)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
  calc Λ n * Real.exp (-(n * (x + t))) ≤ Λ n * (Real.exp (-t) * Real.exp (-(n * x))) :=
        mul_le_mul_of_nonneg_left h hΛ
    _ = Real.exp (-t) * (Λ n * Real.exp (-(n * x))) := by ring

/-- **Step 2** (P3c, P3c*, P3d with `q = 1`, at the real point `Y = y`): `|F(y) − 1/y| ≤ 𝗓₀y^{−1/2} + 𝖽₀` for
`0 < y ≤ 1` (GRH, D1, D2). -/
theorem Fr_sub_inv_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {y : ℝ}
    (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |Fr y - 1 / y| ≤ Goldbach.Cert.Estar.Ifin.z0 * y ^ (-(1 / 2 : ℝ)) + d0 Goldbach.Cert.Estar.Ifin := by
  have hYre : 0 < ((y : ℂ)).re := by simpa using hy0
  have h := norm_fzeta_sub_inv_le hGRH hD1 hD2 (n := 1) rfl (1 : DirichletCharacter ℂ 1) hYre
  have hf : fchi (1 : DirichletCharacter ℂ 1) (y : ℂ) = ((Fr y : ℝ) : ℂ) := by
    unfold fchi Fr
    rw [Complex.ofReal_tsum]
    congr 1; funext n
    rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
    push_cast
    ring_nf
  rw [hf, Complex.norm_real, Complex.arg_ofReal_of_nonneg hy0.le, abs_zero, ZplusZeta_zero_eq_z0,
    Jcal_one_zero_Ifin, Rcal_one_eq_R1, Real.norm_of_nonneg hy0.le] at h
  have e : ‖((Fr y : ℝ) : ℂ) - (y : ℂ)⁻¹‖ = |Fr y - 1 / y| := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_div]
  rw [e] at h
  have hJ0 : 0 ≤ Goldbach.Cert.Estar.Ifin.J10 := by
    rw [← Jcal_one_zero_Ifin]
    have := Jcal_nonneg (q := 1) cL11_nonneg 0
    simpa using this
  have hs1 : y ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hy0.le hy1 (by norm_num)
  have hz : Cert.Box.z0 = Goldbach.Cert.Estar.Ifin.z0 := rfl
  have := mul_le_mul_of_nonneg_right hs1 hJ0
  unfold d0
  unfold R1 at h
  rw [hz] at h
  nlinarith

/-! ## Lemma `lem:P4a`(3) -/

/-- **Lemma `lem:P4a`(3)**: for `N ≥ N_*` and `0 < t₀ ≤ 1`, `A₁ ≤ (λN/2)(log(λN/2) − γ_E) + ε_{A1}` (GRH, D1, D2). -/
theorem P4a3 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ} (hN : Nst ≤ N)
    {t0 : ℝ} (ht0 : 0 < t0) (ht1 : t0 ≤ 1) :
    A1var N ≤ lam * N / 2 * (Real.log (lam * N / 2) - Real.eulerMascheroniConstant) + epsA1 N t0 := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hl4 := S1 hN
  set x := xA N with hxdef
  have hx : 0 < x := by rw [hxdef]; unfold xA; positivity
  have hx2 : x ≤ 1 / 2 := by rw [hxdef]; unfold xA; rw [div_le_iff₀ hlamp]; linarith
  have hx1 : x ≤ 1 := by linarith
  set z0 := Goldbach.Cert.Estar.Ifin.z0 with hz0
  set dd := d0 Goldbach.Cert.Estar.Ifin with hdd
  set C := z0 * x ^ (-(1 / 2 : ℝ)) + dd with hC
  have hz00 : 0 ≤ z0 := Cert.Sharp.z0_nonneg
  have hJ0 : 0 ≤ Goldbach.Cert.Estar.Ifin.J10 := by
    rw [← Jcal_one_zero_Ifin]
    have := Jcal_nonneg (q := 1) cL11_nonneg 0
    simpa using this
  have hdd0 : 0 ≤ dd := by
    rw [hdd]; unfold d0
    have : (1 : ℝ) ≤ f1 := le_max_left _ _
    have : z0 = Goldbach.Cert.Estar.Ifin.z0 := rfl
    linarith
  have hC0 : 0 ≤ C := by have := Real.rpow_nonneg hx.le (-(1 / 2 : ℝ)); rw [hC]; positivity
  -- `A₁ = Σ Λ(n)² e^{−nx}`
  have hA1 : HasSum (fun n : ℕ => Λ n ^ 2 * Real.exp (-(n * x))) (A1var N) := by
    have h := A1var_hasSum hlamp
    have e : (fun n : ℕ => Λ n ^ 2 * Real.exp (-(2 * (n : ℝ) * nu N))) =
        fun n : ℕ => Λ n ^ 2 * Real.exp (-(n * x)) := by
      funext n; rw [hxdef]; unfold xA nu; congr 3; field_simp
    rw [e] at h; exact h
  -- the functions `F_n(t) = Λ(n) e^{−n(x+t)}/t` on `(t₀, ∞)`
  set Fn : ℕ → ℝ → ℝ := fun n t => Λ n * Real.exp (-(n * (x + t))) / t with hFn
  have hFn_bound : ∀ n : ℕ, ∀ t ∈ Ioi t0, ‖Fn n t‖ ≤ Λ n * Real.exp (-(n * x)) * (Real.exp (-t) / t) := by
    intro n t ht
    have ht0' : 0 < t := ht0.trans ht
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [hFn]; positivity)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hFn]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h : Real.exp (-(n * (x + t))) ≤ Real.exp (-(n * x)) * Real.exp (-t) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    simp only [hFn]
    rw [div_le_iff₀ ht0', mul_assoc, mul_assoc, div_mul_cancel₀ _ ht0'.ne']
    rw [mul_comm (Real.exp (-(n * x)))] at h
    calc Λ n * Real.exp (-(n * (x + t))) ≤ Λ n * (Real.exp (-t) * Real.exp (-(n * x))) :=
          mul_le_mul_of_nonneg_left h hΛ
      _ = Λ n * (Real.exp (-(n * x)) * Real.exp (-t)) := by ring
  have hFn_meas : ∀ n : ℕ, AEStronglyMeasurable (Fn n) (volume.restrict (Ioi t0)) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    simp only [hFn]
    exact (by fun_prop : Continuous fun t : ℝ => Λ n * Real.exp (-(n * (x + t)))).continuousOn.div continuousOn_id
      (fun t ht => (ht0.trans ht).ne')
  have hFn_int : ∀ n : ℕ, Integrable (Fn n) (volume.restrict (Ioi t0)) := fun n =>
    Integrable.mono' (((integrableOn_exp_neg_div ht0).const_mul (Λ n * Real.exp (-(n * x)))))
      (hFn_meas n) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => hFn_bound n t ht)
  have hFn_val : ∀ n : ℕ, ∫ t in Ioi t0, Fn n t = Λ n * Real.exp (-(n * x)) * E1i (n * t0) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hFn]
    have e : ∫ t in Ioi t0, Fn n t = ∫ t in Ioi t0, Λ n * Real.exp (-(n * x)) * (Real.exp (-(n * t)) / t) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [hFn]
      rw [mul_add, neg_add, Real.exp_add]; ring
    rw [e, integral_const_mul, integral_exp_mul_div hn ht0]
  have hFn_sum : Summable fun n : ℕ => ∫ t in Ioi t0, ‖Fn n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) (fun n => ?_)
      ((summable_Lam_exp hx).mul_right (E1i t0))
    calc ∫ t in Ioi t0, ‖Fn n t‖ ≤ ∫ t in Ioi t0, Λ n * Real.exp (-(n * x)) * (Real.exp (-t) / t) :=
          setIntegral_mono_on (hFn_int n).norm ((integrableOn_exp_neg_div ht0).const_mul _) measurableSet_Ioi
            fun t ht => hFn_bound n t ht
      _ = Λ n * Real.exp (-(n * x)) * E1i t0 := by rw [integral_const_mul]; rfl
  have hex := hasSum_integral_of_summable_integral_norm hFn_int hFn_sum
  -- the integrand of the exchanged sum is `F(x+t)/t`
  have hG : ∫ t in Ioi t0, (∑' n : ℕ, Fn n t) = ∫ t in Ioi t0, Fr (x + t) / t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hFn]; unfold Fr; rw [tsum_div_const]
  rw [hG] at hex
  -- the sum of `a_n`
  have hS1 := (summable_Lam_n_exp hx).hasSum
  have hS0 := (summable_Lam_exp hx).hasSum
  have hsumA := ((hS1.mul_left t0).add (hS0.mul_left (E1i t0))).sub hex
  have hle := hasSum_le (fun n => ?_) hA1 hsumA
  swap
  · -- `Λ(n)² e^{−nx} ≤ t₀Λ(n)n e^{−nx} + E₁(t₀)Λ(n)e^{−nx} − ∫F_n`
    rw [hFn_val n]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hΛl := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hfr := log_le_frullani hn ht0
    have he := (Real.exp_pos (-(n * x))).le
    have h1 : Λ n ^ 2 * Real.exp (-(n * x)) ≤ Λ n * Real.exp (-(n * x)) * Real.log n := by
      have := mul_le_mul_of_nonneg_left hΛl hΛ
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left hfr (mul_nonneg hΛ he)
    have e : t0 * (Λ n * n * Real.exp (-(n * x))) + E1i t0 * (Λ n * Real.exp (-(n * x))) -
        Λ n * Real.exp (-(n * x)) * E1i (n * t0) =
        Λ n * Real.exp (-(n * x)) * (n * t0 + E1i t0 - E1i (n * t0)) := by ring
    rw [e]; linarith
  -- bounds
  set S1 := ∑' n : ℕ, Λ n * n * Real.exp (-(n * x)) with hS1def
  have hS1le : S1 ≤ 2 / (Real.exp 1 * x) * Fr (x / 2) := by
    unfold Fr
    rw [← tsum_mul_left]
    refine (summable_Lam_n_exp hx).tsum_le_tsum (fun n => ?_) ((summable_Lam_exp (by linarith)).mul_left _)
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    have hk : (n : ℝ) * Real.exp (-(n * x)) ≤ 2 / (Real.exp 1 * x) * Real.exp (-(n * (x / 2))) := by
      have h1 := Real.add_one_le_exp (n * x / 2 - 1)
      have e1 : Real.exp (n * x / 2 - 1) = Real.exp (n * (x / 2)) / Real.exp 1 := by
        rw [Real.exp_sub]; ring_nf
      rw [e1] at h1
      have he := Real.exp_pos 1
      have hE := Real.exp_pos (n * (x / 2))
      have e2 : Real.exp (-(n * x)) = Real.exp (-(n * (x / 2))) * Real.exp (-(n * (x / 2))) := by
        rw [← Real.exp_add]; ring_nf
      have e3 : Real.exp (n * (x / 2)) * Real.exp (-(n * (x / 2))) = 1 := by
        rw [← Real.exp_add]; simp
      rw [e2]
      have hn' : (n : ℝ) ≤ 2 / (Real.exp 1 * x) * Real.exp (n * (x / 2)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : n * x / 2 ≤ Real.exp (n * (x / 2)) / Real.exp 1 := by linarith
        rw [le_div_iff₀ he] at this
        nlinarith
      have hEm := (Real.exp_pos (-(n * (x / 2)))).le
      calc (n : ℝ) * (Real.exp (-(n * (x / 2))) * Real.exp (-(n * (x / 2))))
          ≤ 2 / (Real.exp 1 * x) * Real.exp (n * (x / 2)) * (Real.exp (-(n * (x / 2))) *
              Real.exp (-(n * (x / 2)))) := mul_le_mul_of_nonneg_right hn' (by positivity)
        _ = 2 / (Real.exp 1 * x) * Real.exp (-(n * (x / 2))) * (Real.exp (n * (x / 2)) *
              Real.exp (-(n * (x / 2)))) := by ring
        _ = 2 / (Real.exp 1 * x) * Real.exp (-(n * (x / 2))) := by rw [e3, mul_one]
    calc Λ n * n * Real.exp (-(n * x)) = Λ n * ((n : ℝ) * Real.exp (-(n * x))) := by ring
      _ ≤ Λ n * (2 / (Real.exp 1 * x) * Real.exp (-(n * (x / 2)))) := mul_le_mul_of_nonneg_left hk hΛ
      _ = 2 / (Real.exp 1 * x) * (Λ n * Real.exp (-(n * (x / 2)))) := by ring
  have hFx2 : Fr (x / 2) ≤ Fplus (x / 2) := by
    have h := Fr_sub_inv_le hGRH hD1 hD2 (by linarith : 0 < x / 2) (by linarith)
    unfold Fplus
    have := (abs_le.1 h).2
    linarith
  have hFx : Fr x ≤ 1 / x + C := by
    have h := Fr_sub_inv_le hGRH hD1 hD2 hx hx1
    have := (abs_le.1 h).2
    rw [hC]; linarith
  have hE0 := E1i_nonneg t0 ht0
  have hEle := E1i_le ht0 ht1
  have hmain := main_integral_le hx hx2 ht0 ht1
  -- the lower bound for `∫_{t₀}^∞ F(x+t)/t`
  have hGint : IntegrableOn (fun t => Fr (x + t) / t) (Ioi t0) := by
    refine Integrable.mono' ((integrableOn_exp_neg_div ht0).const_mul (Fr x)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      have hc : ContinuousOn (fun t => Fr (x + t)) (Ioi t0) := by
        unfold Fr
        refine continuousOn_tsum (u := fun n : ℕ => Λ n * Real.exp (-(n * x))) (fun n => by fun_prop)
          (summable_Lam_exp hx) fun n t ht => ?_
        have ht0' : 0 < t := ht0.trans ht
        have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hΛ
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      exact hc.div continuousOn_id fun t ht => (ht0.trans ht).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0' : 0 < t := ht0.trans ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Fr_nonneg _) ht0'.le)]
      have h := Fr_shift_le hx ht0'.le
      calc Fr (x + t) / t ≤ Real.exp (-t) * Fr x / t := div_le_div_of_nonneg_right h ht0'.le
        _ = Fr x * (Real.exp (-t) / t) := by ring
  set s := max t0 (1 - x) with hsdef
  have hts : t0 ≤ s := le_max_left _ _
  have hs1 : s ≤ 1 := max_le ht1 (by linarith)
  have hs2 : 1 / 2 ≤ s := le_trans (by linarith) (le_max_right _ _)
  have hs0 : 0 < s := by linarith
  have hsplitG := intervalIntegral.integral_Ioi_sub_Ioi hGint hts
  have hsplitR := intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_inv_mul_add hx ht0) hts
  have hGs0 : 0 ≤ ∫ t in Ioi s, Fr (x + t) / t :=
    setIntegral_nonneg measurableSet_Ioi fun t ht => div_nonneg (Fr_nonneg _) (hs0.trans ht).le
  have hRs : ∫ t in Ioi s, 1 / (t * (x + t)) ≤ 2 := by
    rw [integral_inv_mul_add hx hs0]
    have h1 : Real.log (x + s) - Real.log s ≤ x / s := by
      rw [← Real.log_div (by linarith) hs0.ne']
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < (x + s) / s)
      have e : (x + s) / s - 1 = x / s := by field_simp; ring
      linarith
    have h2 : x / s / x ≤ 2 := by
      have e : x / s / x = 1 / s := by field_simp
      rw [e, div_le_iff₀ hs0]; linarith
    calc (Real.log (x + s) - Real.log s) / x ≤ x / s / x := div_le_div_of_nonneg_right h1 hx.le
      _ ≤ 2 := h2
  have hmid : ∫ t in t0..s, (1 / (t * (x + t)) - C * t⁻¹) ≤ ∫ t in t0..s, Fr (x + t) / t := by
    have hcont : ContinuousOn (fun t : ℝ => 1 / (t * (x + t)) - C * t⁻¹) (Set.uIcc t0 s) := by
      rw [Set.uIcc_of_le hts]
      refine ContinuousOn.sub (continuousOn_const.div (continuousOn_id.mul (continuousOn_const.add continuousOn_id))
        ?_) (continuousOn_const.mul (continuousOn_inv₀.mono ?_))
      · intro t ht; have : 0 < t := by linarith [ht.1]
        positivity
      · intro t ht; exact (by linarith [ht.1] : (0 : ℝ) < t).ne'
    have hGi : IntervalIntegrable (fun t => Fr (x + t) / t) volume t0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hts]
      exact hGint.mono_set Ioc_subset_Ioi_self
    refine intervalIntegral.integral_mono_on_of_le_Ioo hts hcont.intervalIntegrable hGi fun t ht => ?_
    have ht0' : 0 < t := ht0.trans ht.1
    have htx : x + t ≤ 1 := by
      rcases lt_max_iff.1 ht.2 with h | h
      · linarith [ht.1]
      · linarith
    have hF := (abs_le.1 (Fr_sub_inv_le hGRH hD1 hD2 (by linarith : 0 < x + t) htx)).1
    have hp : (x + t) ^ (-(1 / 2 : ℝ)) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hx (by linarith) (by norm_num)
    have hF' : 1 / (x + t) - C ≤ Fr (x + t) := by
      have := mul_le_mul_of_nonneg_left hp hz00
      rw [hC]; linarith
    have e : 1 / (t * (x + t)) - C * t⁻¹ = (1 / (x + t) - C) / t := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hF' ht0'.le
  have hmidv : ∫ t in t0..s, (1 / (t * (x + t)) - C * t⁻¹) =
      (∫ t in t0..s, 1 / (t * (x + t))) - C * Real.log (s / t0) := by
    have hi1 : IntervalIntegrable (fun t : ℝ => 1 / (t * (x + t))) volume t0 s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hts]
      exact (integrableOn_inv_mul_add hx ht0).mono_set Ioc_subset_Ioi_self
    have hi2 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume t0 s :=
      intervalIntegral.intervalIntegrable_inv (fun t ht => by
        rw [Set.uIcc_of_le hts] at ht; exact (by linarith [ht.1] : (0 : ℝ) < t).ne') continuousOn_id
    rw [intervalIntegral.integral_sub hi1 (hi2.const_mul C), intervalIntegral.integral_const_mul,
      integral_inv_of_pos ht0 hs0]
  have hlogs : Real.log (s / t0) ≤ Real.log (1 / t0) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hs1 ht0.le)
  have hlow : (∫ t in Ioi t0, 1 / (t * (x + t))) - C * Real.log (1 / t0) - 2 ≤ ∫ t in Ioi t0, Fr (x + t) / t := by
    have := mul_le_mul_of_nonneg_left hlogs hC0
    linarith
  -- assembly
  have hce : 0 ≤ c_e := tsum_nonneg fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  have hS1' : t0 * S1 ≤ t0 * (2 / (Real.exp 1 * x)) * Fplus (x / 2) := by
    have h2 : 0 ≤ 2 / (Real.exp 1 * x) := by positivity
    have := mul_le_mul_of_nonneg_left hFx2 h2
    calc t0 * S1 ≤ t0 * (2 / (Real.exp 1 * x) * Fr (x / 2)) := mul_le_mul_of_nonneg_left hS1le ht0.le
      _ ≤ t0 * (2 / (Real.exp 1 * x) * Fplus (x / 2)) := mul_le_mul_of_nonneg_left this ht0.le
      _ = t0 * (2 / (Real.exp 1 * x)) * Fplus (x / 2) := by ring
  have hEF : E1i t0 * Fr x ≤ E1i t0 / x + C * (Real.log (1 / t0) + 1 / Real.exp 1) := by
    have h1 := mul_le_mul_of_nonneg_left hFx hE0
    have h2 := mul_le_mul_of_nonneg_left hEle hC0
    have e : E1i t0 * (1 / x + C) = E1i t0 / x + C * E1i t0 := by ring
    linarith
  have hfin : (Real.log (1 / x) - Real.eulerMascheroniConstant) / x =
      lam * N / 2 * (Real.log (lam * N / 2) - Real.eulerMascheroniConstant) := by
    have e : 1 / x = lam * N / 2 := by rw [hxdef]; unfold xA; field_simp
    rw [div_eq_mul_one_div, e]; ring
  have heps : epsA1 N t0 = t0 * (2 / (Real.exp 1 * x)) * Fplus (x / 2) +
      C * (2 * Real.log (1 / t0) + 1 / Real.exp 1) + 2 + c_e := by
    unfold epsA1; rw [← hxdef, hC]; ring
  have hFrx : ∑' n : ℕ, Λ n * Real.exp (-(n * x)) = Fr x := rfl
  rw [hFrx] at hle
  rw [heps, ← hfin]
  linarith

/-- **Lemma `lem:P4a`(3)** in the named form `A1bound`. -/
theorem A1bound_holds : A1bound := fun hGRH hD1 hD2 _N hN _t0 ht0 ht1 => P4a3 hGRH hD1 hD2 hN ht0 ht1

/-- **Lemma `lem:P4a`(5)**: for `N ≥ N_*` and `0 < t₀ ≤ 1`, `I ≤ (λ/4)NL + i₀N + ε_I(N)` (GRH, D1, D2). -/
theorem P4a5 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ} (hN : Nst ≤ N)
    {t0 : ℝ} (ht0 : 0 < t0) (ht1 : t0 ≤ 1) :
    Ivar N ≤ lam / 4 * N * Real.log N + i0fun * N + epsI N t0 :=
  P4a5_of_A1bound A1bound_holds hGRH hD1 hD2 hN ht0 ht1

/-- **Lemma `lem:sharpmaj`, second inequality** (`Imaj`, statement of `VarAssembly.lean` unchanged):
`I ≤ 𝔦^♯(N) N L` for every `N ≥ N_*` (GRH, D1, D2). -/
theorem Imaj_holds : Imaj := Imaj_of_A1bound A1bound_holds

end

end Goldbach.Analytic.LowOrder
