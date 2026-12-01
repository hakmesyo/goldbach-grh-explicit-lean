/-
Faz 5 M7c (Y3, Y4). Paper §8, Lemma `lem:P4e`(3) and the third inequality of Lemma `lem:sharpmaj`,
`Jmaj`.

* `lstar` (`𝔩*(N) = n₁log((e+1)Q + U^c) + n₁ + n₀^∨/e`), `JZplus`
  (`J_Z⁺ = 2(λN)²/π c_{8b}(1+log Q)(c_A log Q + 𝔞_{1,n₀^∨} + √π𝔩*(N)(arsinh U^c)^{1/2})²`), `JHplus`
  (`J_H⁺ = (λN/2) c_{8b}(1+log Q) 𝔥_Q(N)²`), with the true Euler product `c_{8b}` (M6a `c8b`), `c_A = cAf n₀^{D1}`,
  `n₀^∨ = max(n₀^{D1}, n₀^ζ)`.
* `P4e3` (**Lemma `lem:P4e`(3)**): `√𝕁 ≤ √J_Z⁺ + √J_H⁺` (GRH, D1, D2, `N ≥ N_*`). Proof as in the paper: (1), (2); on the
  core `Ẑ_q(arctan u) ≤ c_A log Q + 𝔞 + √(π/2)(1+u)𝔩*(N)` (A6(c), `Zhat_core_le`); Lemma A1 with `s = 3` and the
  continuous `Ψ = (A6(c) majorant)²` (critic 1730 (d): A3 is applied to the pointwise A6 majorant, not to `Z⁺`);
  `∫₀^U(1+u²)^{−3/2} ≤ 1`, `(1+u)² ≤ 2(1+u²)`, `∫₀^U(1+u²)^{−1/2} = arsinh U`; `∫_{|β|≤δ_q}|Y|^{−2} ≤ λN/2`;
  A4(b). The paper's two Minkowski steps are done with the equivalent elementary form
  `(A+B)² ≤ (1+t)A² + (1+t⁻¹)B²` for every `t > 0`, then the infimum over `t` (`le_add_sq_of_forall`).
* `hQfun_le_hQN`, `JZplus_le_JZN`, `JHplus_le_JHN` (Lemma `lem:sharpmaj` proof), `Jmaj_holds : Jmaj`.
-/
import Goldbach.Analytic.VarP4e
import Goldbach.Analytic.ZeroMajorantsA6
import Goldbach.Analytic.A8Jsharp
import Goldbach.Elementary.ArithSums

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Analytic Goldbach.Elementary
open scoped ArithmeticFunction.vonMangoldt

/-! ## Definitions -/

/-- `𝔩*(N) = n₁ log((e+1)Q + U^c) + n₁ + n₀^∨/e`. -/
def lstar (N : ℝ) : ℝ :=
  n1 * Real.log ((Real.exp 1 + 1) * (Qn N : ℝ) + Ucore N) + n1 +
    max Cert.Box.n0D1 Cert.Box.n0Zeta / Real.exp 1

/-- `c_A log Q + 𝔞_{1,n₀^∨} + √π 𝔩*(N) (arsinh U^c)^{1/2}`. -/
def KZ (N : ℝ) : ℝ :=
  cAf Cert.Box.n0D1 * Real.log (Qn N : ℝ) + a1n (max Cert.Box.n0D1 Cert.Box.n0Zeta) +
    √Real.pi * lstar N * √(Real.arsinh (Ucore N))

/-- `J_Z⁺ = 2(λN)²/π c_{8b}(1+log Q)(c_A log Q + 𝔞_{1,n₀^∨} + √π𝔩*(N)(arsinh U^c)^{1/2})²`. -/
def JZplus (N : ℝ) : ℝ :=
  2 * (lam * N) ^ 2 / Real.pi * c8b * (1 + Real.log (Qn N : ℝ)) *
    (cAf Cert.Box.n0D1 * Real.log (Qn N : ℝ) + a1n (max Cert.Box.n0D1 Cert.Box.n0Zeta) +
      √Real.pi * lstar N * √(Real.arsinh (Ucore N))) ^ 2

/-- `J_H⁺ = (λN/2) c_{8b}(1+log Q) 𝔥_Q(N)²`. -/
def JHplus (N : ℝ) : ℝ := lam * N / 2 * c8b * (1 + Real.log (Qn N : ℝ)) * hQfun N ^ 2

lemma JZplus_eq (N : ℝ) : JZplus N = 2 * (lam * N) ^ 2 / Real.pi * c8b * (1 + Real.log (Qn N : ℝ)) * KZ N ^ 2 :=
  rfl

/-! ## Elementary inequalities -/

/-- `(x+y)² ≤ (1+s)x² + (1+1/s)y²` for `s > 0`. -/
lemma add_sq_le_weighted (x y : ℝ) {s : ℝ} (hs : 0 < s) :
    (x + y) ^ 2 ≤ (1 + s) * x ^ 2 + (1 + 1 / s) * y ^ 2 := by
  have h : (1 + s) * x ^ 2 + (1 + 1 / s) * y ^ 2 - (x + y) ^ 2 = (s * x - y) ^ 2 / s := by
    field_simp
    ring
  have : 0 ≤ (s * x - y) ^ 2 / s := div_nonneg (sq_nonneg _) hs.le
  linarith

/-- If `W ≤ (1+s)A² + (1+1/s)B²` for every `s > 0` (`A, B ≥ 0`), then `W ≤ (A+B)²` (the Minkowski step). -/
lemma le_add_sq_of_forall {W A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ s : ℝ, 0 < s → W ≤ (1 + s) * A ^ 2 + (1 + 1 / s) * B ^ 2) : W ≤ (A + B) ^ 2 := by
  rcases hA.eq_or_lt with hA0 | hApos
  · subst hA0
    rw [zero_add]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hs : 0 < (B ^ 2 + 1) / ε := by positivity
    have h1 := h _ hs
    have hz : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hz, mul_zero, zero_add, one_div_div, add_mul, one_mul] at h1
    have : ε / (B ^ 2 + 1) * B ^ 2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rcases hB.eq_or_lt with hB0 | hBpos
  · subst hB0
    rw [add_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hs : 0 < ε / (A ^ 2 + 1) := by positivity
    have h1 := h _ hs
    have hz : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hz, mul_zero, add_zero, add_mul, one_mul] at h1
    have : ε / (A ^ 2 + 1) * A ^ 2 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h1 := h (B / A) (div_pos hBpos hApos)
    have e : (1 + B / A) * A ^ 2 + (1 + 1 / (B / A)) * B ^ 2 = (A + B) ^ 2 := by
      field_simp
      ring
    linarith

/-! ## The `u`-integrals -/

lemma rpow_neg_three_halves {x : ℝ} (hx : 0 < x) : x ^ (-3 / 2 : ℝ) = (x * √x)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx.le (by norm_num), ← Real.rpow_neg hx.le]
  norm_num

lemma continuous_w3 : Continuous fun u : ℝ => ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ :=
  Continuous.inv₀ (by fun_prop) (fun u => by positivity)

lemma continuous_w1 : Continuous fun u : ℝ => (√(1 + u ^ 2))⁻¹ :=
  Continuous.inv₀ (by fun_prop) (fun u => by positivity)

lemma hasDerivAt_w3_anti (x : ℝ) :
    HasDerivAt (fun u : ℝ => u / √(1 + u ^ 2)) (((1 + x ^ 2) * √(1 + x ^ 2))⁻¹) x := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 hp
  have hr2 : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hp.le
  have h1 : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h2 := h1.sqrt hp.ne'
  have h3 := (hasDerivAt_id' x).div h2 hs.ne'
  convert h3 using 1
  have e1 : 1 * √(1 + x ^ 2) - x * (2 * x / (2 * √(1 + x ^ 2))) = 1 / √(1 + x ^ 2) := by
    field_simp
    nlinarith [hr2]
  rw [e1, hr2]
  field_simp

/-- `∫₀^U (1+u²)^{−3/2} du ≤ 1`. -/
lemma integral_w3_le (U : ℝ) : ∫ u in (0 : ℝ)..U, ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ ≤ 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_w3_anti x)
    (continuous_w3.intervalIntegrable _ _)]
  simp only [zero_div, sub_zero]
  have hs : 0 < √(1 + U ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_one hs]
  exact (le_abs_self U).trans (Real.abs_le_sqrt (by linarith))

/-- `∫₀^U (1+u²)^{−1/2} du = arsinh U`. -/
lemma integral_w1 (U : ℝ) : ∫ u in (0 : ℝ)..U, (√(1 + u ^ 2))⁻¹ = Real.arsinh U := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_arsinh x)
    (continuous_w1.intervalIntegrable _ _), Real.arsinh_zero, sub_zero]

/-- **The inner Minkowski step** (proof of Lemma `lem:P4e`(3)): for `C, L ≥ 0`, `0 ≤ U ≤ V`,
`∫₀^U (1+u²)^{−3/2}(C + √(π/2)(1+u)L)² du ≤ (C + √π L (arsinh V)^{1/2})²`. -/
lemma inner_integral_le {C L U V : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hU : 0 ≤ U) (hUV : U ≤ V) :
    ∫ u in (0 : ℝ)..U, ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ * (C + √(Real.pi / 2) * (1 + u) * L) ^ 2 ≤
      (C + √Real.pi * L * √(Real.arsinh V)) ^ 2 := by
  have hpi := Real.pi_pos
  have hash0 : 0 ≤ Real.arsinh V := Real.arsinh_nonneg_iff.2 (hU.trans hUV)
  refine le_add_sq_of_forall hC (by positivity) fun s hs => ?_
  have hcont : Continuous fun u : ℝ => ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ * (C + √(Real.pi / 2) * (1 + u) * L) ^ 2 :=
    continuous_w3.mul (by fun_prop)
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) U,
      ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ * (C + √(Real.pi / 2) * (1 + u) * L) ^ 2 ≤
        (1 + s) * C ^ 2 * ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ + (1 + 1 / s) * (Real.pi * L ^ 2) * (√(1 + u ^ 2))⁻¹ := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hp : 0 < 1 + u ^ 2 := by positivity
    have hs1 : 0 < √(1 + u ^ 2) := Real.sqrt_pos.2 hp
    have hw3 : 0 ≤ ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ := by positivity
    have h1 := add_sq_le_weighted C (√(Real.pi / 2) * (1 + u) * L) hs
    have h2 : (√(Real.pi / 2) * (1 + u) * L) ^ 2 = Real.pi / 2 * (1 + u) ^ 2 * L ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    have h3 : ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ * (Real.pi / 2 * (1 + u) ^ 2 * L ^ 2) ≤
        Real.pi * L ^ 2 * (√(1 + u ^ 2))⁻¹ := by
      have hq : (1 + u) ^ 2 ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (1 - u)]
      rw [mul_inv]
      have e : (1 + u ^ 2)⁻¹ * (√(1 + u ^ 2))⁻¹ * (Real.pi / 2 * (1 + u) ^ 2 * L ^ 2) =
          (Real.pi / 2 * L ^ 2 * (√(1 + u ^ 2))⁻¹) * ((1 + u) ^ 2 / (1 + u ^ 2)) := by
        field_simp
      rw [e]
      have hq' : (1 + u) ^ 2 / (1 + u ^ 2) ≤ 2 := by rw [div_le_iff₀ hp]; linarith
      have hnn : 0 ≤ Real.pi / 2 * L ^ 2 * (√(1 + u ^ 2))⁻¹ := by positivity
      calc (Real.pi / 2 * L ^ 2 * (√(1 + u ^ 2))⁻¹) * ((1 + u) ^ 2 / (1 + u ^ 2))
          ≤ (Real.pi / 2 * L ^ 2 * (√(1 + u ^ 2))⁻¹) * 2 := mul_le_mul_of_nonneg_left hq' hnn
        _ = Real.pi * L ^ 2 * (√(1 + u ^ 2))⁻¹ := by ring
    calc ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ * (C + √(Real.pi / 2) * (1 + u) * L) ^ 2
        ≤ ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ * ((1 + s) * C ^ 2 + (1 + 1 / s) * (√(Real.pi / 2) * (1 + u) * L) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 hw3
      _ = (1 + s) * C ^ 2 * ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ +
            (1 + 1 / s) * (((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ * (Real.pi / 2 * (1 + u) ^ 2 * L ^ 2)) := by
          rw [h2]; ring
      _ ≤ _ := by
          have : 0 ≤ 1 + 1 / s := by positivity
          have := mul_le_mul_of_nonneg_left h3 this
          linarith
  have hint2 : IntervalIntegrable (fun u : ℝ => (1 + s) * C ^ 2 * ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ +
      (1 + 1 / s) * (Real.pi * L ^ 2) * (√(1 + u ^ 2))⁻¹) volume 0 U :=
    ((continuous_const.mul continuous_w3).add (continuous_const.mul continuous_w1)).intervalIntegrable _ _
  calc ∫ u in (0 : ℝ)..U, ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ * (C + √(Real.pi / 2) * (1 + u) * L) ^ 2
      ≤ ∫ u in (0 : ℝ)..U, ((1 + s) * C ^ 2 * ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ +
          (1 + 1 / s) * (Real.pi * L ^ 2) * (√(1 + u ^ 2))⁻¹) :=
        intervalIntegral.integral_mono_on hU (hcont.intervalIntegrable _ _) hint2 hpt
    _ = (1 + s) * C ^ 2 * (U / √(1 + U ^ 2)) + (1 + 1 / s) * (Real.pi * L ^ 2) * Real.arsinh U := by
        have hd : ∀ x ∈ Set.uIcc (0 : ℝ) U, HasDerivAt
            (fun u : ℝ => (1 + s) * C ^ 2 * (u / √(1 + u ^ 2)) + (1 + 1 / s) * (Real.pi * L ^ 2) * Real.arsinh u)
            ((1 + s) * C ^ 2 * ((1 + x ^ 2) * √(1 + x ^ 2))⁻¹ + (1 + 1 / s) * (Real.pi * L ^ 2) * (√(1 + x ^ 2))⁻¹) x :=
          fun x _ => ((hasDerivAt_w3_anti x).const_mul _).add ((Real.hasDerivAt_arsinh x).const_mul _)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint2]
        simp only [zero_div, mul_zero, Real.arsinh_zero, add_zero, sub_zero]
    _ ≤ (1 + s) * C ^ 2 * 1 + (1 + 1 / s) * (Real.pi * L ^ 2) * Real.arsinh V := by
        have hs0 : 0 < √(1 + U ^ 2) := Real.sqrt_pos.2 (by positivity)
        have h1 : U / √(1 + U ^ 2) ≤ 1 := by
          rw [div_le_one hs0]; exact (le_abs_self U).trans (Real.abs_le_sqrt (by linarith))
        have h2 : Real.arsinh U ≤ Real.arsinh V := Real.arsinh_le_arsinh.2 hUV
        have c1 : 0 ≤ (1 + s) * C ^ 2 := by positivity
        have c2 : 0 ≤ (1 + 1 / s) * (Real.pi * L ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_left h1 c1
        have := mul_le_mul_of_nonneg_left h2 c2
        linarith
    _ = (1 + s) * C ^ 2 + (1 + 1 / s) * (√Real.pi * L * √(Real.arsinh V)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hpi.le, Real.sq_sqrt hash0]
        ring

/-! ## The core majorant of `Ẑ_q` (A6(c)) -/

lemma cAf_nonneg : 0 ≤ cAf Cert.Box.n0D1 := by
  unfold Cert.Sharp.cAf Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Box.n0D1 Cert.Sharp.n1; positivity

lemma a1n_nonneg : 0 ≤ a1n (max Cert.Box.n0D1 Cert.Box.n0Zeta) := by
  have h : (0 : ℝ) ≤ max Cert.Box.n0D1 Cert.Box.n0Zeta := le_max_of_le_left (by unfold Cert.Box.n0D1; norm_num)
  have hlep : 0 ≤ Cert.Sharp.lep := by
    unfold Cert.Sharp.lep
    have h1 := Real.add_one_le_exp 1
    have h2 : 0 ≤ 2 / Real.pi := by have := Real.pi_pos; positivity
    exact Real.log_nonneg (by linarith)
  unfold Cert.Sharp.a1n Cert.Sharp.sqpi Cert.Sharp.s2p Cert.Sharp.n1
  positivity

lemma lstar_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ lstar N := by
  have hQ : (1 : ℝ) ≤ Qn N := by have := S2 hN; exact_mod_cast (by omega : 1 ≤ Qn N)
  have hU := (Ucore_pos hN).le
  have he := Real.exp_pos 1
  have hl : 0 ≤ Real.log ((Real.exp 1 + 1) * (Qn N : ℝ) + Ucore N) := Real.log_nonneg (by nlinarith)
  have hn1 : 0 ≤ n1 := by unfold Cert.Sharp.n1; have := Real.pi_pos; positivity
  have h : (0 : ℝ) ≤ max Cert.Box.n0D1 Cert.Box.n0Zeta := le_max_of_le_left (by unfold Cert.Box.n0D1; norm_num)
  unfold lstar
  have := mul_nonneg hn1 hl
  have := div_nonneg h he.le
  linarith

/-- On the core (`1 ≤ q ≤ Q`, `|β| ≤ δ_q`, `N ≥ N_*`), A6(c): `Ẑ_q(arctan u) ≤ c_A log Q + 𝔞_{1,n₀^∨} + √(π/2)(1+u)𝔩*(N)`,
`u = 2πλN|β|`. -/
lemma Zhat_core_le {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) {β : ℝ}
    (hβ : |β| ≤ Farey.delta (Qn N) q) :
    Zhat (q : ℝ) (Real.arctan (uOf N β)) ≤
      cAf Cert.Box.n0D1 * Real.log (Qn N : ℝ) + a1n (max Cert.Box.n0D1 Cert.Box.n0Zeta) +
        √(Real.pi / 2) * (1 + uOf N β) * lstar N := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqQ' : (q : ℝ) ≤ Qn N := by exact_mod_cast hqQ
  have hQ0 : (0 : ℝ) < Qn N := by linarith
  have hu0 := uOf_nonneg hlamp β
  have he := Real.exp_pos 1
  have hpi := Real.pi_pos
  have hA := A6c hq hu0
  -- `q u ≤ U^c`
  have hqu : (q : ℝ) * uOf N β ≤ Ucore N := by
    have hd : Farey.delta (Qn N) q = 1 / (2 * (q : ℝ) * Qn N) := rfl
    have h1 : uOf N β ≤ 2 * Real.pi * lam * N * Farey.delta (Qn N) q := by
      unfold uOf
      refine mul_le_mul_of_nonneg_left hβ ?_
      rw [show 2 * Real.pi * lam * N = (2 * Real.pi) * (lam * N) by ring]
      exact mul_nonneg (by positivity) hlamp.le
    have h2 : (q : ℝ) * (2 * Real.pi * lam * N * Farey.delta (Qn N) q) = Ucore N := by
      rw [hd]; unfold Ucore; field_simp
    calc (q : ℝ) * uOf N β ≤ (q : ℝ) * (2 * Real.pi * lam * N * Farey.delta (Qn N) q) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = Ucore N := h2
  have hlog : Real.log ((q : ℝ) * (Real.exp 1 + 1 + uOf N β)) ≤
      Real.log ((Real.exp 1 + 1) * (Qn N : ℝ) + Ucore N) := by
    refine Real.log_le_log (by positivity) ?_
    nlinarith
  have hlq : Real.log q ≤ Real.log (Qn N : ℝ) := Real.log_le_log (by linarith) hqQ'
  have hn1 : 0 ≤ n1 := by unfold Cert.Sharp.n1; positivity
  have hsp : 0 ≤ √(Real.pi / 2) * (1 + uOf N β) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hlq cAf_nonneg
  have h2 : n1 * Real.log ((q : ℝ) * (Real.exp 1 + 1 + uOf N β)) + n1 + max Cert.Box.n0D1 Cert.Box.n0Zeta / Real.exp 1
      ≤ lstar N := by
    unfold lstar
    have := mul_le_mul_of_nonneg_left hlog hn1
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hsp
  linarith

/-! ## Lemma `lem:P4e`(3) -/

lemma continuous_normYb (N : ℝ) : Continuous fun β : ℝ => ‖Farey.Yb N β‖ := by
  have : (fun β : ℝ => Farey.Yb N β) = fun β : ℝ => (nu N : ℂ) - 2 * Real.pi * I * β := rfl
  have hc : Continuous fun β : ℝ => Farey.Yb N β := by
    rw [this]; fun_prop
  exact hc.norm

lemma hQfun_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ hQfun N := by
  rw [hQfun_eq]; have := Hcore_nonneg hN; have := ThetaQ_nonneg hN; linarith

lemma KZ_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ KZ N := by
  have hQ : (1 : ℝ) ≤ Qn N := by have := S2 hN; exact_mod_cast (by omega : 1 ≤ Qn N)
  have := mul_nonneg cAf_nonneg (Real.log_nonneg hQ)
  have := a1n_nonneg
  have := lstar_nonneg hN
  have hash : 0 ≤ √(Real.arsinh (Ucore N)) := Real.sqrt_nonneg _
  have : 0 ≤ √Real.pi * lstar N * √(Real.arsinh (Ucore N)) := by positivity
  unfold KZ
  linarith

/-- The `q`-th integral of Lemma `lem:P4e`(1), bounded with (2), A6(c), A1/A3 and `∫|Y|^{−2} ≤ λN/2` (every `t > 0`). -/
theorem core_integral_le (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ}
    (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) {t : ℝ} (ht : 0 < t) :
    ∫ β in (-Farey.delta (Qn N) q)..(Farey.delta (Qn N) q), (‖Farey.Yb N β‖ ^ 2)⁻¹ *
        ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖Efun N ((a : ℝ) / q + β)‖ ^ 2 ≤
      (Nat.totient q : ℝ) * ((1 + t) * (2 * (lam * N) ^ 2 / Real.pi * KZ N ^ 2) +
        (1 + 1 / t) * (lam * N / 2 * hQfun N ^ 2)) := by
  haveI : NeZero q := ⟨by omega⟩
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hν := nu_pos_of hlamp
  have hpi := Real.pi_pos
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  set δ := Farey.delta (Qn N) q with hδ
  have hδ0 : 0 < δ := Farey.delta_pos (by omega) hq1
  set C := cAf Cert.Box.n0D1 * Real.log (Qn N : ℝ) + a1n (max Cert.Box.n0D1 Cert.Box.n0Zeta) with hC
  have hC0 : 0 ≤ C := by
    have hQ1 : (1 : ℝ) ≤ Qn N := by exact_mod_cast (by omega : 1 ≤ Qn N)
    have := mul_nonneg cAf_nonneg (Real.log_nonneg hQ1); have := a1n_nonneg; rw [hC]; linarith
  set L := lstar N with hL
  have hL0 : 0 ≤ L := lstar_nonneg hN
  set H := hQfun N with hH
  have hH0 : 0 ≤ H := hQfun_nonneg hN
  set Mf : ℝ → ℝ := fun u => C + √(Real.pi / 2) * (1 + u) * L with hMf
  have hYn0 : ∀ β, 0 < ‖Farey.Yb N β‖ := fun β => norm_pos_iff.2 (Farey.Yb_ne_zero hlamp β)
  set g1 : ℝ → ℝ := fun β => (‖Farey.Yb N β‖ ^ 2)⁻¹ * ‖Farey.Yb N β‖⁻¹ * Mf (2 * Real.pi * |β| / nu N) ^ 2 with hg1
  set g2 : ℝ → ℝ := fun β => (‖Farey.Yb N β‖ ^ 2)⁻¹ with hg2
  have hcY := continuous_normYb N
  have hcg2 : Continuous g2 := (hcY.pow 2).inv₀ fun β => pow_ne_zero 2 (hYn0 β).ne'
  have hcg1 : Continuous g1 :=
    (hcg2.mul (hcY.inv₀ fun β => (hYn0 β).ne')).mul (by simp only [hMf]; fun_prop)
  -- pointwise
  have hpt : ∀ β ∈ Set.Icc (-δ) δ, (‖Farey.Yb N β‖ ^ 2)⁻¹ *
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖Efun N ((a : ℝ) / q + β)‖ ^ 2 ≤
      (Nat.totient q : ℝ) * ((1 + t) * 2 * g1 β + (1 + 1 / t) * H ^ 2 * g2 β) := by
    intro β hβI
    have hβ : |β| ≤ δ := abs_le.2 ⟨hβI.1, hβI.2⟩
    set Y := Farey.Yb N β with hYdef
    have hYp := hYn0 β
    set Sa := ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖Efun N ((a : ℝ) / q + β)‖ ^ 2 with hSa
    have hSa0 : 0 ≤ Sa := Finset.sum_nonneg fun a _ => sq_nonneg _
    have h2 := P4e2 hGRH hD1 hD2 hN hqQ hβ
    set p := ‖Y‖ ^ (-(1 / 2 : ℝ)) with hp
    have hp0 : 0 ≤ p := Real.rpow_nonneg (norm_nonneg _) _
    have hp2 : p ^ 2 = ‖Y‖⁻¹ := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
      exact Real.rpow_neg_one _
    have hθ : |arg Y| = Real.arctan (uOf N β) := abs_arg_Yb hlamp β
    have hZ := Zhat_core_le hN hq1 hqQ hβ
    rw [← hθ] at hZ
    have hZ0 : 0 ≤ Zhat (q : ℝ) |arg Y| :=
      le_max_of_le_right (Zplusq_nonneg (by rw [abs_abs]; exact (abs_arg_lt_pi_div_two_iff.2
        (Or.inl (by rw [hYdef, Farey.Yb_re]; exact hν))).le))
    have hu : uOf N β = 2 * Real.pi * |β| / nu N := uOf_eq_div_nu N β
    have hMu : Zhat (q : ℝ) |arg Y| ≤ Mf (2 * Real.pi * |β| / nu N) := by
      rw [← hu]; simp only [hMf]; exact hZ
    -- `Σ_a ≤ φ(√2 p Ẑ + 𝔥)²`
    have hsq : Sa ≤ (Nat.totient q : ℝ) * (√2 * p * Zhat (q : ℝ) |arg Y| + H) ^ 2 := by
      have hR0 : 0 ≤ √2 * p * Zhat (q : ℝ) |arg Y| + H := by positivity
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rw [Real.sq_sqrt hSa0, mul_pow, Real.sq_sqrt hφ.le] at this
      exact this
    have hmono : (√2 * p * Zhat (q : ℝ) |arg Y| + H) ^ 2 ≤ (√2 * p * Mf (2 * Real.pi * |β| / nu N) + H) ^ 2 := by
      have hR0 : 0 ≤ √2 * p * Zhat (q : ℝ) |arg Y| + H := by positivity
      refine pow_le_pow_left₀ hR0 ?_ 2
      have := mul_le_mul_of_nonneg_left hMu (by positivity : (0 : ℝ) ≤ √2 * p)
      linarith
    have hw := add_sq_le_weighted (√2 * p * Mf (2 * Real.pi * |β| / nu N)) H ht
    have hsq2 : (√2 * p * Mf (2 * Real.pi * |β| / nu N)) ^ 2 = 2 * ‖Y‖⁻¹ * Mf (2 * Real.pi * |β| / nu N) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hp2]
    have hinv0 : 0 ≤ (‖Y‖ ^ 2)⁻¹ := by positivity
    calc (‖Y‖ ^ 2)⁻¹ * Sa ≤ (‖Y‖ ^ 2)⁻¹ * ((Nat.totient q : ℝ) *
          ((1 + t) * (2 * ‖Y‖⁻¹ * Mf (2 * Real.pi * |β| / nu N) ^ 2) + (1 + 1 / t) * H ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ hinv0
          rw [← hsq2]
          exact hsq.trans (mul_le_mul_of_nonneg_left (hmono.trans hw) hφ.le)
      _ = (Nat.totient q : ℝ) * ((1 + t) * 2 * g1 β + (1 + 1 / t) * H ^ 2 * g2 β) := by
          simp only [hg1, hg2]; ring
  -- integrability of the left side
  have hf : IntervalIntegrable (fun β => (‖Farey.Yb N β‖ ^ 2)⁻¹ *
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖Efun N ((a : ℝ) / q + β)‖ ^ 2) volume (-δ) δ := by
    have hsum : IntervalIntegrable (fun β => ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ‖Efun N ((a : ℝ) / q + β)‖ ^ 2) volume (-δ) δ := by
      have h : IntervalIntegrable (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
          fun β : ℝ => ‖Efun N ((a : ℝ) / q + β)‖ ^ 2) volume (-δ) δ := by
        refine IntervalIntegrable.sum _ fun a _ => ?_
        refine intervalIntegrable_of_bound
          (((measurable_Efun hlamp).comp (measurable_const_add _)).norm.pow_const 2).aestronglyMeasurable
          (C := ((∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N))) + lam * N) ^ 2) (fun x => ?_) _ _
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_Efun_le hlamp hQ _) 2
      have e : (∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), fun β : ℝ => ‖Efun N ((a : ℝ) / q + β)‖ ^ 2) =
          fun β => ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖Efun N ((a : ℝ) / q + β)‖ ^ 2 := by
        funext β; simp only [Finset.sum_apply]
      rw [e] at h
      exact h
    exact hsum.continuousOn_mul hcg2.continuousOn
  have hg : IntervalIntegrable (fun β => (Nat.totient q : ℝ) * ((1 + t) * 2 * g1 β + (1 + 1 / t) * H ^ 2 * g2 β))
      volume (-δ) δ := (continuous_const.mul ((continuous_const.mul hcg1).add (continuous_const.mul hcg2))).intervalIntegrable _ _
  have hmain := intervalIntegral.integral_mono_on (by linarith) hf hg hpt
  -- `∫ g1 ≤ (λN)²/π · K²` (A1/A3 with `s = 3`)
  have hint1 : ∫ β in (-δ)..δ, g1 β ≤ (lam * N) ^ 2 / Real.pi * KZ N ^ 2 := by
    have hΨ : IntervalIntegrable (fun u => Mf u ^ 2) volume 0 (2 * Real.pi * δ / nu N) :=
      (by simp only [hMf]; fun_prop : Continuous fun u => Mf u ^ 2).intervalIntegrable _ _
    have hA3 := Farey.lemmaA3 hlamp (s := 3) hδ0.le hΨ
    have hcongr : ∫ β in (-δ)..δ, g1 β = ∫ β in (-δ)..δ, ‖Farey.Yb N β‖ ^ (-(3 : ℝ)) * Mf (2 * Real.pi * |β| / nu N) ^ 2 := by
      refine intervalIntegral.integral_congr fun β _ => ?_
      simp only [hg1]
      rw [Real.rpow_neg (norm_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← mul_inv]
      ring
    have hν2 : nu N ^ (1 - (3 : ℝ)) = (lam * N) ^ 2 := by
      rw [show (1 : ℝ) - 3 = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hν.le, Real.rpow_natCast]
      unfold nu
      field_simp
    have hU0 : 0 ≤ 2 * Real.pi * δ / nu N := by positivity
    have hUV : 2 * Real.pi * δ / nu N ≤ Ucore N := by
      have hd : δ = 1 / (2 * (q : ℝ) * Qn N) := rfl
      have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      have hQ0 : (0 : ℝ) < Qn N := by have : (2 : ℝ) ≤ Qn N := by exact_mod_cast hQ
                                      linarith
      have hq0 : (q : ℝ) ≠ 0 := by linarith
      have hQ0' : (Qn N : ℝ) ≠ 0 := hQ0.ne'
      have hlN : lam * N ≠ 0 := hlamp.ne'
      have e : 2 * Real.pi * δ / nu N = Ucore N / q := by
        rw [hd]; unfold Ucore nu; field_simp <;> ring
      rw [e]
      exact div_le_self (Ucore_pos hN).le hq
    have hinner : ∫ u in (0 : ℝ)..(2 * Real.pi * δ / nu N), (1 + u ^ 2) ^ (-(3 : ℝ) / 2) * Mf u ^ 2 ≤ KZ N ^ 2 := by
      have hcg : ∫ u in (0 : ℝ)..(2 * Real.pi * δ / nu N), (1 + u ^ 2) ^ (-(3 : ℝ) / 2) * Mf u ^ 2 =
          ∫ u in (0 : ℝ)..(2 * Real.pi * δ / nu N), ((1 + u ^ 2) * √(1 + u ^ 2))⁻¹ *
            (C + √(Real.pi / 2) * (1 + u) * L) ^ 2 := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        simp only [hMf]
        rw [show (-(3 : ℝ) / 2) = (-3 / 2 : ℝ) by norm_num, rpow_neg_three_halves (by positivity)]
      rw [hcg]
      have := inner_integral_le hC0 hL0 hU0 hUV
      unfold KZ
      rw [← hC, ← hL]
      exact this
    rw [hcongr, hA3, hν2]
    exact mul_le_mul_of_nonneg_left hinner (by positivity)
  have hint2 : ∫ β in (-δ)..δ, g2 β ≤ lam * N / 2 := by
    have := Farey.integral_core_normYb_sq_le hlamp δ
    have e : 1 / (2 * nu N) = lam * N / 2 := by unfold nu; field_simp
    simp only [hg2]
    rw [← e]; exact this
  have hsplit : ∫ β in (-δ)..δ, (Nat.totient q : ℝ) * ((1 + t) * 2 * g1 β + (1 + 1 / t) * H ^ 2 * g2 β) =
      (Nat.totient q : ℝ) * ((1 + t) * 2 * (∫ β in (-δ)..δ, g1 β) + (1 + 1 / t) * H ^ 2 * ∫ β in (-δ)..δ, g2 β) := by
    have i1 : IntervalIntegrable (fun β => (1 + t) * 2 * g1 β) volume (-δ) δ :=
      (continuous_const.mul hcg1).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun β => (1 + 1 / t) * H ^ 2 * g2 β) volume (-δ) δ :=
      (continuous_const.mul hcg2).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hsplit] at hmain
  refine hmain.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hφ.le
  have c1 : 0 ≤ (1 + t) * 2 := by positivity
  have c2 : 0 ≤ (1 + 1 / t) * H ^ 2 := by positivity
  have h12 := add_le_add (mul_le_mul_of_nonneg_left hint1 c1) (mul_le_mul_of_nonneg_left hint2 c2)
  refine h12.trans (le_of_eq ?_)
  ring

/-- `Σ_{q≤Q} μ²(q)/φ(q) ≤ c_{8b}(1 + log Q)` (A4(b)). -/
lemma sum_mu_sq_div_totient_le {N : ℝ} (hN : Nst ≤ N) :
    ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤
      c8b * (1 + Real.log (Qn N : ℝ)) := by
  have hQ1 : (1 : ℝ) ≤ Qn N := by have := S2 hN; exact_mod_cast (by omega : 1 ≤ Qn N)
  have h1 := A4b_mu_le_inv (Qn N : ℝ)
  have h2 := A4b_inv_totient hQ1
  rw [Nat.floor_natCast] at h1 h2
  exact h1.trans h2

/-- **Lemma `lem:P4e`(3)**: `√𝕁 ≤ √J_Z⁺ + √J_H⁺` (GRH, D1, D2, `N ≥ N_*`). -/
theorem P4e3 (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {N : ℝ} (hN : Nst ≤ N) :
    √(Jvar N) ≤ √(JZplus N) + √(JHplus N) := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hpi := Real.pi_pos
  have hc8b := one_le_c8b
  have hQ1 : (1 : ℝ) ≤ Qn N := by exact_mod_cast (by omega : 1 ≤ Qn N)
  have hlQ : 0 ≤ 1 + Real.log (Qn N : ℝ) := by have := Real.log_nonneg hQ1; linarith
  have hZ0 : 0 ≤ JZplus N := by
    rw [JZplus_eq]; have := KZ_nonneg hN; positivity
  have hH0 : 0 ≤ JHplus N := by unfold JHplus; positivity
  have hS := sum_mu_sq_div_totient_le hN
  have hall : ∀ t : ℝ, 0 < t → Jvar N ≤ (1 + t) * √(JZplus N) ^ 2 + (1 + 1 / t) * √(JHplus N) ^ 2 := by
    intro t ht
    rw [Real.sq_sqrt hZ0, Real.sq_sqrt hH0, Jvar_formula hlamp hQ]
    set B : ℝ := (1 + t) * (2 * (lam * N) ^ 2 / Real.pi * KZ N ^ 2) + (1 + 1 / t) * (lam * N / 2 * hQfun N ^ 2)
      with hB
    have hB0 : 0 ≤ B := by
      have := KZ_nonneg hN
      rw [hB]; positivity
    calc ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
          ∫ β in (-Farey.delta (Qn N) q)..(Farey.delta (Qn N) q), (‖Farey.Yb N β‖ ^ 2)⁻¹ *
            ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ‖Efun N ((a : ℝ) / q + β)‖ ^ 2
        ≤ ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
            ((Nat.totient q : ℝ) * B) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
          have hqQ : q ≤ Qn N := (Finset.mem_Icc.1 hq).2
          exact mul_le_mul_of_nonneg_left (core_integral_le hGRH hD1 hD2 hN hq1 hqQ ht) (by positivity)
      _ = (∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ)) * B := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q hq => ?_
          have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
          have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
          field_simp
      _ ≤ c8b * (1 + Real.log (Qn N : ℝ)) * B := mul_le_mul_of_nonneg_right hS hB0
      _ = (1 + t) * JZplus N + (1 + 1 / t) * JHplus N := by
          rw [hB, JZplus_eq]; unfold JHplus; ring
  have h := le_add_sq_of_forall (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hall
  calc √(Jvar N) ≤ √((√(JZplus N) + √(JHplus N)) ^ 2) := Real.sqrt_le_sqrt h
    _ = √(JZplus N) + √(JHplus N) := Real.sqrt_sq (by positivity)

/-! ## Lemma `lem:sharpmaj`, third inequality (`Jmaj`) -/

/-- For `x ≥ 0`: `arsinh x ≤ log(1 + 2x)`. -/
lemma arsinh_le_log {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ Real.log (1 + 2 * x) := by
  unfold Real.arsinh
  have hs : √(1 + x ^ 2) ≤ 1 + x := by
    rw [show (1 : ℝ) + x = √((1 + x) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs0 : 0 < x + √(1 + x ^ 2) := by
    have : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
    linarith
  exact Real.log_le_log hs0 (by linarith)

/-- `log x ≤ L/2 + log c` whenever `0 < x ≤ √N c` (`N > 0`, `c > 0`). -/
lemma log_le_half_add {N x c : ℝ} (hN0 : 0 < N) (hc : 0 < c) (hx : 0 < x) (h : x ≤ √N * c) :
    Real.log x ≤ Real.log N / 2 + Real.log c := by
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  rw [← Real.log_sqrt hN0.le, ← Real.log_mul hs.ne' hc.ne']
  exact Real.log_le_log hx h

/-- `U^c ≤ πλ√N/κ₋` and `1 ≤ √N N_*^{−1/2}` (`N ≥ N_*`). -/
lemma Ucore_le {N : ℝ} (hN : Nst ≤ N) : Ucore N ≤ √N * (Real.pi * lam / kapm) ∧ 1 ≤ √N * iNs := by
  have hN0 := N_pos hN
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hkm := kapm_pos
  have hl := lam_pos
  have hpi := Real.pi_pos
  have hQl := S3_lower hN
  have hQ0 : (0 : ℝ) < Qn N := lt_trans (by positivity) hQl
  have hsN : 0 < sqN := by unfold sqN Nst; positivity
  refine ⟨?_, ?_⟩
  · unfold Ucore
    rw [div_le_iff₀ hQ0]
    have hNs : √N * √N = N := Real.mul_self_sqrt hN0.le
    have e : √N * (Real.pi * lam / kapm) * (kapm * √N) = Real.pi * lam * N := by
      have e0 : √N * (Real.pi * lam / kapm) * (kapm * √N) = Real.pi * lam * (√N * √N) := by
        field_simp <;> ring
      rw [e0, hNs]
    have h1 : √N * (Real.pi * lam / kapm) * (kapm * √N) ≤ √N * (Real.pi * lam / kapm) * (Qn N : ℝ) :=
      mul_le_mul_of_nonneg_left hQl.le (by positivity)
    linarith
  · unfold iNs
    rw [mul_one_div, le_div_iff₀ hsN, one_mul]
    exact Real.sqrt_le_sqrt hN

/-- **Lemma `lem:sharpmaj`**: `𝔥_Q(N) ≤ 𝔥_Q^♯(N)` (`hQN Ifin N`; `N ≥ N_*`). -/
theorem hQfun_le_hQN {N : ℝ} (hN : Nst ≤ N) : hQfun N ≤ Goldbach.Cert.Estar.hQN Goldbach.Cert.Estar.Ifin N := by
  have hN0 := N_pos hN
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  haveI : NeZero (Qn N) := ⟨by omega⟩
  have hQ1 : (1 : ℝ) ≤ Qn N := by exact_mod_cast (by omega : 1 ≤ Qn N)
  have hpi := Real.pi_pos
  have hkm := kapm_pos
  have hl := lam_pos
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hU := Ucore_pos hN
  obtain ⟨hUle, h1N⟩ := Ucore_le hN
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN (q := Qn N) (by omega) le_rfl
  have hQl := S3_lower hN
  have hQ0 : (0 : ℝ) < Qn N := by linarith
  -- `ℛ_Q ≤ ℛ^♯(L_κ)`
  have hR : Rcal (Qn N : ℝ) ≤ Rsh Goldbach.Cert.Estar.Ifin (Goldbach.Cert.Estar.fLk (Real.log N)) :=
    (A8_3 hQ1).trans (Rsh_mono hl0 hlL)
  -- `ℓ_λ = fll`
  have hell := ell_eq hN
  -- `arctan U^c ≤ π/2`
  have hat := (Real.arctan_lt_pi_div_two (Ucore N)).le
  -- `𝒥_Q(arctan U^c) ≤ 𝒥^♯(L_κ + a_J, 𝒫^♯)`
  have haJ : 0 ≤ aJ := by
    unfold Cert.Sharp.aJ Cert.Sharp.log3
    have := cL11_nonneg
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  have hP : Real.log (1 + Ucore N) ≤ Goldbach.Cert.Estar.fPsh (Real.log N) := by
    unfold Goldbach.Cert.Estar.fPsh
    refine log_le_half_add hN0 (by unfold iNs sqN; positivity) (by linarith) ?_
    have : √N * (Real.pi * lam / kapm + iNs) = √N * (Real.pi * lam / kapm) + √N * iNs := by ring
    rw [this]; linarith
  have hJ1 := A8_1_cL11 hQ1 hU.le
  have hJ2 : Jsh (Real.log (Qn N : ℝ) + aJ) (Real.log (1 + Ucore N)) ≤
      Jsh (Goldbach.Cert.Estar.fLk (Real.log N) + aJ) (Goldbach.Cert.Estar.fPsh (Real.log N)) :=
    Jsh_mono (by linarith) (by linarith) (Real.log_nonneg (by linarith)) hP
  -- `(ν + π/Q)^{1/2} ≤ √w / N^{1/4}`
  have hw : √(nu N + Real.pi / (Qn N : ℝ)) ≤ √w / Goldbach.Cert.Estar.xq N := by
    have hsN : 0 < sqN := by unfold sqN Nst; positivity
    have hsle : sqN ≤ √N := Real.sqrt_le_sqrt hN
    have hxq : Goldbach.Cert.Estar.xq N = √(√N) := rfl
    rw [hxq, ← Real.sqrt_div' w hs.le]
    refine Real.sqrt_le_sqrt ?_
    unfold w nu
    have hNs : √N * √N = N := Real.mul_self_sqrt hN0.le
    have h1 : 1 / (lam * N) ≤ 1 / (lam * sqN) / √N := by
      rw [div_div]
      apply one_div_le_one_div_of_le (mul_pos (mul_pos hl hsN) hs)
      calc lam * sqN * √N ≤ lam * √N * √N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsle hl.le) hs.le
        _ = lam * N := by rw [mul_assoc, hNs]
    have h2 : Real.pi / (Qn N : ℝ) ≤ Real.pi / kapm / √N := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hpi.le (by positivity) hQl.le
    rw [add_div]
    linarith
  have hJ0 : 0 ≤ Jcal (Qn N : ℝ) cL11 (Real.arctan (Ucore N)) := Jcal_nonneg cL11_nonneg _
  have hJterm : √(nu N + Real.pi / (Qn N : ℝ)) * Jcal (Qn N : ℝ) cL11 (Real.arctan (Ucore N)) ≤
      √w / Goldbach.Cert.Estar.xq N *
        Jsh (Goldbach.Cert.Estar.fLk (Real.log N) + aJ) (Goldbach.Cert.Estar.fPsh (Real.log N)) :=
    mul_le_mul hw (hJ1.trans hJ2) hJ0 (by unfold Goldbach.Cert.Estar.xq; positivity)
  -- `Θ⁺_Q ≤ Θ^♯`
  have hT : ThetaQ N ≤ Goldbach.Cert.Estar.fTh (Real.log N) := by
    have he := ell_pos hN
    have hc := cTheta_nonneg
    have h2 := log2_pos
    unfold ThetaQ Goldbach.Cert.Estar.fTh
    rw [← hell]
    have e2 : Real.log 2 = Sharp.log2 := rfl
    rw [e2]
    have h3 : Real.log (Qn N : ℝ) / Sharp.log2 * ell N ≤ Goldbach.Cert.Estar.fLk (Real.log N) / Sharp.log2 * ell N :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlL h2.le) he.le
    have h4 := mul_le_mul_of_nonneg_left hlL hc
    have e : Goldbach.Cert.Estar.fLk (Real.log N) / Sharp.log2 * ell N =
        Goldbach.Cert.Estar.fLk (Real.log N) * ell N / Sharp.log2 := by ring
    linarith
  unfold hQfun Goldbach.Cert.Estar.hQN
  rw [← hell]
  linarith

/-- **Lemma `lem:sharpmaj`**: `J_H⁺ ≤ J_H^♯(N)` (`JHN Ifin N`; `N ≥ N_*`). -/
theorem JHplus_le_JHN {N : ℝ} (hN : Nst ≤ N) : JHplus N ≤ Goldbach.Cert.Estar.JHN Goldbach.Cert.Estar.Ifin N := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hQ1 : (1 : ℝ) ≤ Qn N := by exact_mod_cast (by omega : 1 ≤ Qn N)
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN (q := Qn N) (by omega) le_rfl
  have hc := c8b_le_cert
  have hc1 := one_le_c8b
  have hh0 := hQfun_nonneg hN
  have hh := hQfun_le_hQN hN
  unfold JHplus Goldbach.Cert.Estar.JHN
  have hLN : 0 ≤ lam * N / 2 := by linarith
  have hcP : 0 ≤ Cert.c8bP 10000 := by linarith
  have hfl : 0 ≤ 1 + Goldbach.Cert.Estar.fLk (Real.log N) := by linarith
  have a1 : lam * N / 2 * c8b ≤ lam * N / 2 * Cert.c8bP 10000 := mul_le_mul_of_nonneg_left hc hLN
  have a2 : 1 + Real.log (Qn N : ℝ) ≤ 1 + Goldbach.Cert.Estar.fLk (Real.log N) := by linarith
  have a3 : hQfun N ^ 2 ≤ Goldbach.Cert.Estar.hQN Goldbach.Cert.Estar.Ifin N ^ 2 := pow_le_pow_left₀ hh0 hh 2
  have b2 : 0 ≤ 1 + Real.log (Qn N : ℝ) := by linarith
  calc lam * N / 2 * c8b * (1 + Real.log (Qn N : ℝ)) * hQfun N ^ 2
      ≤ lam * N / 2 * Cert.c8bP 10000 * (1 + Goldbach.Cert.Estar.fLk (Real.log N)) *
          Goldbach.Cert.Estar.hQN Goldbach.Cert.Estar.Ifin N ^ 2 :=
        mul_le_mul (mul_le_mul a1 a2 b2 (mul_nonneg hLN hcP)) a3 (sq_nonneg _)
          (mul_nonneg (mul_nonneg hLN hcP) hfl)
    _ = _ := by ring

/-- **Lemma `lem:sharpmaj`**: `J_Z⁺ ≤ J_Z^♯(N)` (`JZN Ifin N`; `N ≥ N_*`). -/
theorem JZplus_le_JZN {N : ℝ} (hN : Nst ≤ N) : JZplus N ≤ Goldbach.Cert.Estar.JZN Goldbach.Cert.Estar.Ifin N := by
  have hN0 := N_pos hN
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hQ1 : (1 : ℝ) ≤ Qn N := by exact_mod_cast (by omega : 1 ≤ Qn N)
  have hpi := Real.pi_pos
  have hkm := kapm_pos
  have hk := kap_pos
  have hl := lam_pos
  have he := Real.exp_pos 1
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hU := Ucore_pos hN
  obtain ⟨hUle, h1N⟩ := Ucore_le hN
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN (q := Qn N) (by omega) le_rfl
  have hQu := Q_le hN
  have hc := c8b_le_cert
  have hc1 := one_le_c8b
  have hn1 : 0 ≤ n1 := by unfold Cert.Sharp.n1; positivity
  -- `𝔩* ≤ 𝔩^♯`
  have hLs : Real.log ((Real.exp 1 + 1) * (Qn N : ℝ) + Ucore N) ≤ Goldbach.Cert.Estar.fLsh (Real.log N) := by
    unfold Goldbach.Cert.Estar.fLsh
    refine log_le_half_add hN0 (by positivity) (by positivity) ?_
    have h1 : (Real.exp 1 + 1) * (Qn N : ℝ) ≤ (Real.exp 1 + 1) * (kap * √N) :=
      mul_le_mul_of_nonneg_left hQu (by positivity)
    have : √N * ((Real.exp 1 + 1) * kap + Real.pi * lam / kapm) =
        (Real.exp 1 + 1) * (kap * √N) + √N * (Real.pi * lam / kapm) := by ring
    rw [this]; linarith
  have hlstar : lstar N ≤ Goldbach.Cert.Estar.lshN Goldbach.Cert.Estar.Ifin N := by
    unfold lstar Goldbach.Cert.Estar.lshN
    have e : n0v Goldbach.Cert.Estar.Ifin = max Cert.Box.n0D1 Cert.Box.n0Zeta := rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left hLs hn1
    linarith
  -- `arsinh U^c ≤ 𝒜^♯`
  have hA : Real.arsinh (Ucore N) ≤ Goldbach.Cert.Estar.fAsh (Real.log N) := by
    refine (arsinh_le_log hU.le).trans ?_
    unfold Goldbach.Cert.Estar.fAsh
    refine log_le_half_add hN0 (by unfold iNs sqN; positivity) (by linarith) ?_
    have : √N * (2 * Real.pi * lam / kapm + iNs) = 2 * (√N * (Real.pi * lam / kapm)) + √N * iNs := by ring
    rw [this]; linarith
  -- `K ≤ 𝔞^♯ + √π 𝔩^♯ (𝒜^♯)^{1/2}`
  have hK : KZ N ≤ Goldbach.Cert.Estar.ashN Goldbach.Cert.Estar.Ifin N +
      sqpi * Goldbach.Cert.Estar.lshN Goldbach.Cert.Estar.Ifin N * √(Goldbach.Cert.Estar.fAsh (Real.log N)) := by
    unfold KZ Goldbach.Cert.Estar.ashN
    have e1 : cA Goldbach.Cert.Estar.Ifin = cAf Cert.Box.n0D1 := rfl
    have e2 : n0v Goldbach.Cert.Estar.Ifin = max Cert.Box.n0D1 Cert.Box.n0Zeta := rfl
    have e3 : sqpi = √Real.pi := rfl
    rw [e1, e2, e3]
    have h1 := mul_le_mul_of_nonneg_left hlL cAf_nonneg
    have h2 : √Real.pi * lstar N * √(Real.arsinh (Ucore N)) ≤
        √Real.pi * Goldbach.Cert.Estar.lshN Goldbach.Cert.Estar.Ifin N * √(Goldbach.Cert.Estar.fAsh (Real.log N)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlstar (Real.sqrt_nonneg _)) (Real.sqrt_le_sqrt hA)
        (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ((lstar_nonneg hN).trans hlstar))
    linarith
  have hK0 := KZ_nonneg hN
  rw [JZplus_eq]
  unfold Goldbach.Cert.Estar.JZN
  have a1 : c8b ≤ Cert.c8bP 10000 := hc
  have a2 : 1 + Real.log (Qn N : ℝ) ≤ 1 + Goldbach.Cert.Estar.fLk (Real.log N) := by linarith
  have a3 := pow_le_pow_left₀ hK0 hK 2
  have b0 : 0 ≤ 2 * (lam * N) ^ 2 / Real.pi := by positivity
  have b1 : 0 ≤ 1 + Real.log (Qn N : ℝ) := by linarith
  calc 2 * (lam * N) ^ 2 / Real.pi * c8b * (1 + Real.log (Qn N : ℝ)) * KZ N ^ 2
      ≤ 2 * (lam * N) ^ 2 / Real.pi * Cert.c8bP 10000 * (1 + Goldbach.Cert.Estar.fLk (Real.log N)) *
          (Goldbach.Cert.Estar.ashN Goldbach.Cert.Estar.Ifin N +
            sqpi * Goldbach.Cert.Estar.lshN Goldbach.Cert.Estar.Ifin N *
              √(Goldbach.Cert.Estar.fAsh (Real.log N))) ^ 2 := by
        have hfl : 0 ≤ 1 + Goldbach.Cert.Estar.fLk (Real.log N) := by linarith
        have hcP : 0 ≤ Cert.c8bP 10000 := by linarith
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left a1 b0) a2 b1 (mul_nonneg b0 hcP)) a3 (sq_nonneg _)
          (mul_nonneg (mul_nonneg b0 hcP) hfl)
    _ = _ := by ring

/-- **Lemma `lem:sharpmaj`, third inequality** (`Jmaj`, statement of `VarAssembly.lean` unchanged):
`2√𝕁 ≤ 𝔧^♯(N) N^{5/4} L^{3/2}` for every `N ≥ N_*` (GRH, D1, D2). -/
theorem Jmaj_holds : Jmaj := by
  intro hGRH hD1 hD2 N hN
  have h := P4e3 hGRH hD1 hD2 hN
  have h1 := Real.sqrt_le_sqrt (JZplus_le_JZN hN)
  have h2 := Real.sqrt_le_sqrt (JHplus_le_JHN hN)
  have hN1 : 1 < N := lt_of_lt_of_le (by unfold Nst; norm_num) hN
  have hd := denN_pos hN1
  have he : Goldbach.Cert.Estar.jN Goldbach.Cert.Estar.Ifin N * Goldbach.Cert.Estar.denN N =
      2 * √(Goldbach.Cert.Estar.JZN Goldbach.Cert.Estar.Ifin N) +
        2 * √(Goldbach.Cert.Estar.JHN Goldbach.Cert.Estar.Ifin N) := by
    unfold Goldbach.Cert.Estar.jN
    field_simp
  rw [he]
  linarith

end

end Goldbach.Analytic.LowOrder
