/-
Faz 5 M5e. Paper §4, Lemma 4.1 (`lem:P1`, "Generating function"), after its first sentence (M5d).

Fourier coefficients on `𝕋 = ℝ/ℤ` are Mathlib's `fourierCoeffOn (0 < 1)` of a function on `ℝ` (the coefficients of
the `1`-periodic function agreeing with it on `(0,1]`); `fourierCoeffOn_eq_integral_eAdd` writes them as the paper's
`ĝ(n) = ∫_0^1 g(α) e(−nα) dα`. On `AddCircle 1` itself Mathlib's `fourierCoeff` is used (`fourierCoeff_EonT`).

Results:
* `fourierCoeffOn_expSeries`: if `∑ |c_n| < ∞`, the function `∑_{n≥0} c_n e(nα)` has `n`-th coefficient `c_n`
  (`n ≥ 0`) and `0` (`n < 0`) — termwise integration (dominated convergence) and `∫_0^1 e(kα) dα = [k = 0]`
  (`integral_eAdd_int`, `Parseval.lean`).
* `fourierCoeffOn_fGen`: `f̂(n) = Λ(n) rⁿ 1_{n≥0}`; `parseval_fGen`: `∫_0^1 |f|² = ∑ Λ(n)² r^{2n}` (`A₁` of
  Lemma `lem:P4a`(1)); this is the infinite form of `integral_norm_sq_expSum` (`Parseval.lean`, unchanged).
* `fGen_sq_eq`: `f(α)² = ∑_n R(n) rⁿ e(nα)` with `R = Elementary.Rfun` (the paper's `R(n)`; Cauchy product of the
  absolutely convergent series, grouped along `n = m₁ + m₂`); `Rfun_eq_zero_of_le_three`: `R(n) = 0` for `n ≤ 3`;
  `fourierCoeffOn_fGen_sq`: `(f²)^(n) = R(n) rⁿ 1_{n≥1}`.
* `P1_parseval` (**Lemma 4.1**): for every `M` measurable and bounded on `(0,1]`, with `m(n) = (M²)^(n)`,
  `∑_{n∈ℤ} |R(n) rⁿ 1_{n≥1} − m(n)|² = ∫_0^1 |f² − M²|²` (`HasSum`; in particular the series converges);
  `P1_parseval_Mfun`: the same for `M = 𝔐 = Farey.Mfun` (`Q ≥ 2`).
* `fourierCoeff_EonT`, `parseval_EonT`: Mathlib's Parseval on `AddCircle 1` for `EonT`:
  `∑_n |Ê(n)|² = ∫_0^1 |E|²`.
Standing condition `λN > 0` (`rⁿ = e^{−nν}`, `ν = 1/(λN)`). No hypothesis (GRH, D1, D2, L11 not used).
-/
import Goldbach.Analytic.FourierBridge
import Goldbach.Elementary.PrimePowers

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic
open scoped ArithmeticFunction.vonMangoldt

/-! ## Fourier coefficients on `[0,1]` as `∫_0^1 g(α) e(−nα) dα` -/

/-- `fourierCoeffOn (0<1) g n = ∫_0^1 e(−nα) g(α) dα` (the paper's `ĝ(n)`). -/
theorem fourierCoeffOn_eq_integral_eAdd (g : ℝ → ℂ) (n : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) g n = ∫ α in (0 : ℝ)..1, eAdd (-(n : ℝ) * α) * g α := by
  rw [fourierCoeffOn_eq_integral]
  have h : ∀ x : ℝ, fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) = eAdd (-(n : ℝ) * x) := fun x => by
    rw [fourier_coe_apply]; unfold eAdd; congr 1; push_cast; ring
  simp_rw [h, smul_eq_mul]
  norm_num

lemma integral_eAdd_mul (m : ℤ) : ∫ α in (0 : ℝ)..1, eAdd ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  rw [← integral_eAdd_int m]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold eAdd; congr 1; push_cast; ring

/-- **Coefficients of an absolutely convergent exponential series.** -/
theorem fourierCoeffOn_expSeries {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) (k : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fun α : ℝ => ∑' n : ℕ, c n * eAdd (n * α)) k =
      if 0 ≤ k then c k.toNat else 0 := by
  rw [fourierCoeffOn_eq_integral_eAdd]
  have hpt : ∀ x : ℝ, eAdd (-(k : ℝ) * x) * ∑' n : ℕ, c n * eAdd (n * x) =
      ∑' n : ℕ, c n * eAdd ((((n : ℤ) - k : ℤ) : ℝ) * x) := by
    intro x
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [mul_left_comm, eAdd_add]; congr 2; push_cast; ring
  simp_rw [hpt]
  have hnorm : ∀ (n : ℕ) (x : ℝ), ‖c n * eAdd ((((n : ℤ) - k : ℤ) : ℝ) * x)‖ = ‖c n‖ := fun n x => by
    rw [norm_mul, norm_eAdd, mul_one]
  have hs := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := 1)
    (F := fun (n : ℕ) (x : ℝ) => c n * eAdd ((((n : ℤ) - k : ℤ) : ℝ) * x)) (fun n _ => ‖c n‖)
    (fun n => (continuous_const.mul (continuous_eAdd.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (fun n => ae_of_all _ fun x _ => (hnorm n x).le)
    (ae_of_all _ fun _ _ => hc) intervalIntegrable_const
    (ae_of_all _ fun x _ => (Summable.of_norm (hc.congr fun n => (hnorm n x).symm)).hasSum)
  rw [← hs.tsum_eq]
  simp_rw [intervalIntegral.integral_const_mul, integral_eAdd_mul]
  split_ifs with hk
  · rw [tsum_eq_single k.toNat]
    · rw [if_pos (by omega), mul_one]
    · intro n hn
      rw [if_neg (by omega), mul_zero]
  · refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [if_neg (by omega), mul_zero]

/-! ## `f` -/

/-- The coefficients `Λ(n) e^{−nν}` of `f`. -/
lemma summable_norm_coef_fGen {N : ℝ} (hN : 0 < lam * N) :
    Summable fun n : ℕ => ‖(((Λ n * Real.exp (-((n : ℝ) * nu N)) : ℝ)) : ℂ)‖ :=
  (summable_fGen hN).congr fun n => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.exp_pos _).le)]

/-- **`f̂(n) = Λ(n) rⁿ` for `n ≥ 0`, `0` for `n < 0`.** -/
theorem fourierCoeffOn_fGen {N : ℝ} (hN : 0 < lam * N) (k : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fGen N) k =
      if 0 ≤ k then ((Λ k.toNat * Real.exp (-((k.toNat : ℝ) * nu N)) : ℝ) : ℂ) else 0 := by
  have h : fGen N = fun α : ℝ => ∑' n : ℕ, ((Λ n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) * eAdd (n * α) :=
    funext fun α => fGen_eq_tsum_eAdd N α
  rw [h]
  exact fourierCoeffOn_expSeries (summable_norm_coef_fGen hN) k

/-- `f ∈ L²((0,1])`. -/
theorem memLp_fGen {N : ℝ} (hN : 0 < lam * N) : MemLp (fGen N) 2 (volume.restrict (Set.Ioc 0 1)) :=
  MemLp.of_bound (continuous_fGen hN).aestronglyMeasurable _ (ae_of_all _ (norm_fGen_le hN))

/-- A function on `ℤ` vanishing on the negative integers: `HasSum` over `ℤ` ⇔ over `ℕ`. -/
lemma hasSum_int_of_nonneg_support {F : Type*} [AddCommMonoid F] [TopologicalSpace F] {g : ℤ → F} {S : F}
    (hg : ∀ k : ℤ, k < 0 → g k = 0) (h : HasSum (fun n : ℕ => g n) S) : HasSum g S := by
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  refine (hinj.hasSum_iff (f := g) fun k hk => hg k ?_).1 h
  by_contra hk0
  exact hk ⟨k.toNat, by simp; omega⟩

lemma hasSum_nat_of_int {F : Type*} [AddCommMonoid F] [TopologicalSpace F] {g : ℤ → F} {S : F}
    (hg : ∀ k : ℤ, k < 0 → g k = 0) (h : HasSum g S) : HasSum (fun n : ℕ => g n) S := by
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  refine (hinj.hasSum_iff (f := g) fun k hk => hg k ?_).2 h
  by_contra hk0
  exact hk ⟨k.toNat, by simp; omega⟩

/-- **Parseval for `f`** (`A₁` of Lemma `lem:P4a`(1)): `∫_0^1 |f|² = ∑ Λ(n)² r^{2n}`. -/
theorem parseval_fGen {N : ℝ} (hN : 0 < lam * N) :
    HasSum (fun n : ℕ => Λ n ^ 2 * Real.exp (-(2 * (n : ℝ) * nu N))) (∫ α in (0 : ℝ)..1, ‖fGen N α‖ ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) (memLp_fGen hN)
  norm_num at h
  have h2 := hasSum_nat_of_int (fun k hk => by
    rw [fourierCoeffOn_fGen hN, if_neg (by omega), norm_zero]; norm_num) h
  refine h2.congr_fun fun n => ?_
  rw [fourierCoeffOn_fGen hN, if_pos (by omega), Complex.norm_real, Real.norm_eq_abs, sq_abs, Int.toNat_natCast,
    mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-! ## `f²` -/

/-- `R(n) = 0` for `n ≤ 3` (`Λ(0) = Λ(1) = 0`). -/
theorem Rfun_eq_zero_of_le_three {n : ℕ} (hn : n ≤ 3) : Elementary.Rfun n = 0 := by
  unfold Elementary.Rfun
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h01 : ∀ m : ℕ, m ≤ 1 → Λ m = 0 := fun m hm => by
    interval_cases m <;> simp
  by_cases h1 : p.1 ≤ 1
  · rw [h01 _ h1, zero_mul]
  · rw [h01 p.2 (by omega), mul_zero]

/-- The Cauchy-product coefficient equals `R(n) e^{−nν}`. -/
lemma antidiag_coef_eq (N : ℝ) (n : ℕ) :
    ∑ p ∈ antidiagonal n, (((Λ p.1 * Real.exp (-((p.1 : ℝ) * nu N)) : ℝ)) : ℂ) *
      (((Λ p.2 * Real.exp (-((p.2 : ℝ) * nu N)) : ℝ)) : ℂ) =
      ((Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) := by
  unfold Elementary.Rfun
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have e : Complex.exp (-((n : ℂ) * (nu N : ℂ))) =
      Complex.exp (-((p.1 : ℂ) * (nu N : ℂ))) * Complex.exp (-((p.2 : ℂ) * (nu N : ℂ))) := by
    rw [← Complex.exp_add, ← hp]; congr 1; push_cast; ring
  rw [e]; ring

/-- **`f(α)² = ∑_n R(n) rⁿ e(nα)`** (`λN > 0`). -/
theorem fGen_sq_eq {N : ℝ} (hN : 0 < lam * N) (α : ℝ) :
    fGen N α ^ 2 = ∑' n : ℕ, ((Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) * eAdd (n * α) := by
  set a : ℕ → ℂ := fun n => ((Λ n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) with ha
  set g : ℕ → ℂ := fun n => a n * eAdd (n * α) with hg
  have hgn : Summable fun n => ‖g n‖ :=
    (summable_norm_coef_fGen hN).congr fun n => by simp only [hg, ha, norm_mul, norm_eAdd, mul_one]
  rw [fGen_eq_tsum_eAdd, sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hgn hgn]
  refine tsum_congr fun n => ?_
  rw [← antidiag_coef_eq N n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  simp only [hg, ha]
  have e : eAdd (p.1 * α) * eAdd (p.2 * α) = eAdd (n * α) := by
    rw [eAdd_add, ← hp]; congr 1; push_cast; ring
  rw [← e]; ring

lemma summable_norm_coef_fGen_sq {N : ℝ} (hN : 0 < lam * N) :
    Summable fun n : ℕ => ‖((Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ)‖ := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm (summable_norm_coef_fGen hN)
    (summable_norm_coef_fGen hN)
  exact h.congr fun n => by rw [antidiag_coef_eq]

/-- **`(f²)^(n) = R(n) rⁿ 1_{n≥1}`** (Lemma 4.1). -/
theorem fourierCoeffOn_fGen_sq {N : ℝ} (hN : 0 < lam * N) (k : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fun α => fGen N α ^ 2) k =
      if 1 ≤ k then ((Elementary.Rfun k.toNat * Real.exp (-((k.toNat : ℝ) * nu N)) : ℝ) : ℂ) else 0 := by
  have h : (fun α => fGen N α ^ 2) =
      fun α : ℝ => ∑' n : ℕ, ((Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) * eAdd (n * α) :=
    funext fun α => fGen_sq_eq hN α
  rw [h, fourierCoeffOn_expSeries (summable_norm_coef_fGen_sq hN) k]
  by_cases h1 : 1 ≤ k
  · rw [if_pos (by omega), if_pos h1]
  · rw [if_neg h1]
    split_ifs with h0
    · rw [show k.toNat = 0 by omega, Rfun_eq_zero_of_le_three (by norm_num)]; simp
    · rfl

/-! ## Lemma 4.1 (Parseval for `f² − 𝔐²`) -/

/-- **Lemma 4.1 (`lem:P1`)**: for `M` measurable and bounded on `(0,1]`, `m(n) = (M²)^(n)`:
`∑_{n∈ℤ} |R(n) rⁿ 1_{n≥1} − m(n)|² = ∫_0^1 |f² − M²|²` (the series converges). -/
theorem P1_parseval {N : ℝ} (hN : 0 < lam * N) {M : ℝ → ℂ}
    (hM : AEStronglyMeasurable M (volume.restrict (Set.Ioc 0 1))) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖M x‖ ≤ C) :
    HasSum (fun n : ℤ =>
        ‖(if 1 ≤ n then ((Elementary.Rfun n.toNat * Real.exp (-((n.toNat : ℝ) * nu N)) : ℝ) : ℂ) else 0) -
          fourierCoeffOn (zero_lt_one' ℝ) (fun α => M α ^ 2) n‖ ^ 2)
      (∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - M α ^ 2‖ ^ 2) := by
  set B := ∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N)) with hB
  have hf2 : MemLp (fun α => fGen N α ^ 2) 2 (volume.restrict (Set.Ioc 0 1)) :=
    MemLp.of_bound ((continuous_fGen hN).pow 2).aestronglyMeasurable (B ^ 2) (ae_of_all _ fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_fGen_le hN x) 2)
  have hM2 : MemLp (fun α => M α ^ 2) 2 (volume.restrict (Set.Ioc 0 1)) :=
    MemLp.of_bound (hM.pow 2) (C ^ 2) (hC.mono fun x hx => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hg := hf2.sub hM2
  have h := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) hg
  norm_num at h
  refine h.congr_fun fun n => ?_
  congr 2
  rw [← fourierCoeffOn_fGen_sq hN n, fourierCoeffOn_eq_integral_eAdd, fourierCoeffOn_eq_integral_eAdd,
    fourierCoeffOn_eq_integral_eAdd, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Pi.sub_apply]; ring
  · have hi := (hf2.integrable one_le_two).bdd_mul (c := 1) (f := fun x : ℝ => eAdd (-(n : ℝ) * x))
      (continuous_eAdd.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_eAdd _).le)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi
  · have hi := (hM2.integrable one_le_two).bdd_mul (c := 1) (f := fun x : ℝ => eAdd (-(n : ℝ) * x))
      (continuous_eAdd.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x => (norm_eAdd _).le)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi

/-- **Lemma 4.1 for `𝔐 = Farey.Mfun`** (`λN > 0`, `Q ≥ 2`). -/
theorem P1_parseval_Mfun {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    HasSum (fun n : ℤ =>
        ‖(if 1 ≤ n then ((Elementary.Rfun n.toNat * Real.exp (-((n.toNat : ℝ) * nu N)) : ℝ) : ℂ) else 0) -
          fourierCoeffOn (zero_lt_one' ℝ) (fun α => Farey.Mfun N α ^ 2) n‖ ^ 2)
      (∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2) :=
  P1_parseval hN (Farey.measurable_Mfun N).aestronglyMeasurable (ae_of_all _ (Farey.norm_Mfun_le hN hQ))

/-! ## Parseval on `AddCircle 1` for `EonT` -/

/-- Mathlib's `fourierCoeff` of `EonT` on `AddCircle 1` is the coefficient of `E` on `(0,1]`. -/
theorem fourierCoeff_EonT (N : ℝ) (n : ℤ) :
    fourierCoeff (EonT N) n = fourierCoeffOn (zero_lt_one' ℝ) (Efun N) n := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, fourierCoeffOn_eq_integral_eAdd]
  norm_num
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [EonT_coe, ← Complex.exp_conj]
  unfold eAdd
  congr 2
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  push_cast; ring

/-- **Parseval on `𝕋 = AddCircle 1` for `E`**: `∑_n |Ê(n)|² = ∫_0^1 |E|²` (Mathlib `hasSum_sq_fourierCoeffOn`). -/
theorem parseval_EonT {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    HasSum (fun n : ℤ => ‖fourierCoeff (EonT N) n‖ ^ 2) (∫ α in (0 : ℝ)..1, ‖Efun N α‖ ^ 2) := by
  have h := hasSum_sq_fourierCoeffOn (zero_lt_one' ℝ) (memLp_Efun hN hQ)
  norm_num at h
  simp_rw [fourierCoeff_EonT]
  exact h

end

end Goldbach.Analytic.LowOrder
