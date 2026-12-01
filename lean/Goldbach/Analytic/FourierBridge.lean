/-
Faz 5 M5e. Bridges between the three forms of `e(x) = exp(2πix)` used in the project (critic 20261129-1530 K2), and
the analytic properties of `f`, `𝔐`, `E` needed for Lemma 4.1 (`lem:P1`) and §8.

**The forms of `e(·)`.** `eAdd x = exp(2πix)` (`Parseval.lean`, M1; real argument); `eM q b = exp(2πib/q)`
(`GaussSums.lean`, M5c); the factor `cexp (2πi n α)` inside `fGen` (`ThetaBound.lean`, M5c); Mathlib's
`fourier n : C(AddCircle 1, ℂ)`. Bridges: `cexp_eq_eAdd`, `cexp_nat_eq_eAdd`, `fGen_eq_tsum_eAdd`,
`fourier_coe_eq_eAdd`, `eM_eq_eAdd`; algebra `norm_eAdd`, `eAdd_add`.

**`f`, `𝔐`, `E`.** `continuous_fGen` (from `fGen_tendstoUniformly`, M5d: a uniform limit of continuous partial sums),
`norm_fGen_le` (`|f| ≤ ∑ Λ(n) rⁿ`), measurability, `norm_Efun_le` (`|E| ≤ ∑ Λ(n) rⁿ + λN`), interval integrability
of `E` and `|E|²`, `MemLp E 2` on `(0,1]`, and on `𝕋 = AddCircle 1`: `measurable_EonT`, `integrable_EonT`
(Haar probability measure). Nothing is redefined (`fGen`, `Farey.Mfun`, `Efun`, `EonT` are the M5c/M5d definitions).
Standing condition `λN > 0` (and `Q ≥ 2` where `|𝔐| ≤ λN` is used). No hypothesis (GRH, D1, D2, L11 not used).
-/
import Goldbach.Analytic.MajorArcs
import Goldbach.Analytic.Parseval
import Mathlib.Analysis.Fourier.AddCircle

open Complex MeasureTheory

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic
open scoped ArithmeticFunction.vonMangoldt

/-- `0 < 1` in `ℝ`, for the Haar measure and Fourier coefficients on `AddCircle 1`. -/
instance factZeroLtOneReal : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-! ## The forms of `e(x)` (critic 1530 K2) -/

/-- `cexp(2πit) = e(t)`. -/
theorem cexp_eq_eAdd (t : ℝ) : cexp (2 * Real.pi * I * (t : ℂ)) = eAdd t := rfl

/-- The factor of `fGen`: `cexp(2πi n α) = e(nα)`. -/
theorem cexp_nat_eq_eAdd (n : ℕ) (α : ℝ) : cexp (2 * Real.pi * I * (n : ℂ) * (α : ℂ)) = eAdd (n * α) := by
  unfold eAdd; congr 1; push_cast; ring

/-- **`fGen` ↔ `eAdd`**: `f(α) = ∑ Λ(n) e^{−nν} e(nα)`. -/
theorem fGen_eq_tsum_eAdd (N α : ℝ) :
    fGen N α = ∑' n : ℕ, ((Λ n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) * eAdd (n * α) := by
  unfold fGen
  refine tsum_congr fun n => ?_
  rw [cexp_nat_eq_eAdd]; push_cast; ring

/-- **Mathlib's `fourier` ↔ `eAdd`**: `fourier n (α mod 1) = e(nα)`. -/
theorem fourier_coe_eq_eAdd (n : ℤ) (α : ℝ) : fourier n (α : AddCircle (1 : ℝ)) = eAdd (n * α) := by
  rw [fourier_coe_apply]; unfold eAdd; congr 1; push_cast; ring

/-- **`eM` ↔ `eAdd`**: `eM q b = e(b/q)`. -/
theorem eM_eq_eAdd (q b : ℕ) : eM q b = eAdd ((b : ℝ) / q) := by
  unfold eM eAdd; congr 1; push_cast; ring

theorem norm_eAdd (t : ℝ) : ‖eAdd t‖ = 1 := by
  unfold eAdd
  rw [show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem eAdd_add (s t : ℝ) : eAdd s * eAdd t = eAdd (s + t) := by
  unfold eAdd; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem continuous_eAdd : Continuous eAdd := by unfold eAdd; fun_prop

/-! ## `f` -/

/-- **`f` is continuous** (`λN > 0`): uniform limit of the continuous partial sums (`fGen_tendstoUniformly`). -/
theorem continuous_fGen {N : ℝ} (hN : 0 < lam * N) : Continuous (fGen N) :=
  (fGen_tendstoUniformly hN).continuous (Filter.Eventually.of_forall (fun t : Finset ℕ =>
    continuous_finsetSum t fun n _ => by fun_prop)).frequently

theorem measurable_fGen {N : ℝ} (hN : 0 < lam * N) : Measurable (fGen N) := (continuous_fGen hN).measurable

/-- `|f(α)| ≤ ∑ Λ(n) rⁿ`. -/
theorem norm_fGen_le {N : ℝ} (hN : 0 < lam * N) (α : ℝ) :
    ‖fGen N α‖ ≤ ∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N)) := by
  have hs : Summable fun n : ℕ =>
      ‖(Λ n : ℂ) * (Real.exp (-((n : ℝ) * nu N)) : ℂ) * cexp (2 * Real.pi * I * (n : ℂ) * (α : ℂ))‖ :=
    (summable_fGen hN).congr fun n => (norm_fGen_term N α n).symm
  unfold fGen
  exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr fun n => norm_fGen_term N α n)

/-! ## `E` -/

theorem measurable_Efun {N : ℝ} (hN : 0 < lam * N) : Measurable (Efun N) :=
  (measurable_fGen hN).sub (Farey.measurable_Mfun N)

/-- `|E(α)| ≤ ∑ Λ(n) rⁿ + λN` (`Q ≥ 2`). -/
theorem norm_Efun_le {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) (α : ℝ) :
    ‖Efun N α‖ ≤ (∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N))) + lam * N := by
  unfold Efun
  exact (norm_sub_le _ _).trans (add_le_add (norm_fGen_le hN α) (Farey.norm_Mfun_le hN hQ α))

/-- A bounded measurable function is interval integrable on every interval. -/
theorem intervalIntegrable_of_bound {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : AEStronglyMeasurable g volume) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  ⟨Integrable.of_bound hg.restrict C (ae_of_all _ hC), Integrable.of_bound hg.restrict C (ae_of_all _ hC)⟩

theorem intervalIntegrable_Efun {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) (a b : ℝ) :
    IntervalIntegrable (Efun N) volume a b :=
  intervalIntegrable_of_bound (measurable_Efun hN).aestronglyMeasurable (norm_Efun_le hN hQ) a b

/-- `|E|²` is interval integrable. -/
theorem intervalIntegrable_normSq_Efun {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) (a b : ℝ) :
    IntervalIntegrable (fun α => ‖Efun N α‖ ^ 2) volume a b := by
  refine intervalIntegrable_of_bound ((measurable_Efun hN).norm.pow_const 2).aestronglyMeasurable
    (C := ((∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N))) + lam * N) ^ 2) (fun x => ?_) a b
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_Efun_le hN hQ x) 2

/-- `E ∈ L²((0,1])`. -/
theorem memLp_Efun {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    MemLp (Efun N) 2 (volume.restrict (Set.Ioc 0 1)) :=
  MemLp.of_bound (measurable_Efun hN).aestronglyMeasurable.restrict _ (ae_of_all _ (norm_Efun_le hN hQ))

/-! ## `E` on `𝕋 = AddCircle 1` -/

theorem EonT_eq_comp (N : ℝ) (z : AddCircle (1 : ℝ)) :
    EonT N z = Efun N (AddCircle.equivIoc (1 : ℝ) 0 z : ℝ) := by
  conv_lhs => rw [← AddCircle.coe_equivIoc (p := (1 : ℝ)) (a := 0) (y := z)]
  exact EonT_coe N _

theorem measurable_EonT {N : ℝ} (hN : 0 < lam * N) : Measurable (EonT N) := by
  have h : EonT N = fun z => Efun N ((AddCircle.measurableEquivIoc (1 : ℝ) 0 z : Set.Ioc (0 : ℝ) (0 + 1)) : ℝ) :=
    funext fun z => EonT_eq_comp N z
  rw [h]
  exact (measurable_Efun hN).comp (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable)

theorem integrable_EonT {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    Integrable (EonT N) AddCircle.haarAddCircle :=
  Integrable.of_bound (measurable_EonT hN).aestronglyMeasurable _
    (ae_of_all _ fun z => by rw [EonT_eq_comp]; exact norm_Efun_le hN hQ _)

end

end Goldbach.Analytic.LowOrder
