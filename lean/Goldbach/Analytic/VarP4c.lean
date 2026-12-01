/-
Faz 5 M7a. Paper §8: Lemma `lem:P4a`(1), first formula, and Lemma `lem:P4c` ("Variance").

* `P4a1_algebra`: `I = A₁ − A₂ − 2Re𝒳` (`|f|² = |𝔐 + E|²`, `λN > 0`, `Q ≥ 2`).
* `Bterm_summable`: the series `B` converges (Lemma 4.1 and the convergence of `V(N)`).
* `P4c_first`: `√V(N) ≤ ‖f² − 𝔐²‖₂ + √B` (Minkowski in `ℓ²(n ≥ 1)` and Lemma 4.1, dropping the nonnegative terms
  with `n ≤ 0`), with `‖f² − 𝔐²‖₂ = (∫₀¹|f² − 𝔐²|²)^{1/2}`.
* `P4c_second`: if `|E(α)| ≤ S` for every `α`, then `‖f² − 𝔐²‖₂ ≤ S√I + 2√𝕁` (`f² − 𝔐² = E(E + 2𝔐)`, Minkowski in
  `L²(0,1)`, `‖E²‖₂² ≤ S² I`, `‖E𝔐‖₂² = 𝕁`).
* `P4c` (**Lemma `lem:P4c`**): `√V(N) ≤ ‖f² − 𝔐²‖₂ + √B ≤ S√I + 2√𝕁 + √B`; the paper's `sup_𝕋|E|` is any `S` with
  `|E| ≤ S` on `ℝ` (`S = 𝖲⁺(N)` by `supE_le_Splus`).
Minkowski: `Real.Lp_add_le_tsum_of_nonneg` (series) and `integral_mul_le_Lp_mul_Lq_of_nonneg` (Cauchy–Schwarz, integrals).
No hypothesis (GRH, D1, D2, L11 not used).
-/
import Goldbach.Analytic.VarBridges

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic
open scoped ArithmeticFunction.vonMangoldt

/-! ## Integrability -/

/-- The bound `C_E = Σ Λ(n) rⁿ + λN` of `|E|` is nonnegative. -/
lemma CE_nonneg {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    0 ≤ (∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N))) + lam * N :=
  (norm_nonneg _).trans (norm_Efun_le hN hQ 0)

lemma intervalIntegrable_normSq_Mfun {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    IntervalIntegrable (fun α => ‖Farey.Mfun N α‖ ^ 2) volume 0 1 :=
  intervalIntegrable_of_bound ((Farey.measurable_Mfun N).norm.pow_const 2).aestronglyMeasurable
    (C := (lam * N) ^ 2) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (Farey.norm_Mfun_le hN hQ x) 2) 0 1

lemma intervalIntegrable_E_conjM {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    IntervalIntegrable (fun α => Efun N α * (starRingEnd ℂ) (Farey.Mfun N α)) volume 0 1 :=
  intervalIntegrable_of_bound ((measurable_Efun hN).mul
      (Complex.continuous_conj.measurable.comp (Farey.measurable_Mfun N))).aestronglyMeasurable
    (C := ((∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N))) + lam * N) * (lam * N)) (fun x => by
      show ‖Efun N x * (starRingEnd ℂ) (Farey.Mfun N x)‖ ≤ _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_Efun_le hN hQ x) (Farey.norm_Mfun_le hN hQ x) (norm_nonneg _)
        (CE_nonneg hN hQ)) 0 1

lemma intervalIntegrable_re_E_conjM {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    IntervalIntegrable (fun α => 2 * (Efun N α * (starRingEnd ℂ) (Farey.Mfun N α)).re) volume 0 1 :=
  intervalIntegrable_of_bound (measurable_const.mul (Complex.measurable_re.comp ((measurable_Efun hN).mul
      (Complex.continuous_conj.measurable.comp (Farey.measurable_Mfun N))))).aestronglyMeasurable
    (C := 2 * (((∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N))) + lam * N) * (lam * N))) (fun x => by
      show ‖2 * (Efun N x * (starRingEnd ℂ) (Farey.Mfun N x)).re‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) zero_le_two
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (norm_Efun_le hN hQ x) (Farey.norm_Mfun_le hN hQ x) (norm_nonneg _)
        (CE_nonneg hN hQ)) 0 1

/-! ## Lemma `lem:P4a`(1): `I = A₁ − A₂ − 2Re𝒳` -/

/-- **Lemma `lem:P4a`(1), first formula**: `I = A₁ − A₂ − 2Re𝒳` (`λN > 0`, `Q ≥ 2`). -/
theorem P4a1_algebra {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    Ivar N = A1var N - A2var N - 2 * (Xvar N).re := by
  have hpt : ∀ α, ‖fGen N α‖ ^ 2 =
      ‖Efun N α‖ ^ 2 + ‖Farey.Mfun N α‖ ^ 2 + 2 * (Efun N α * (starRingEnd ℂ) (Farey.Mfun N α)).re := by
    intro α
    have h : fGen N α = Efun N α + Farey.Mfun N α := by unfold Efun; ring
    rw [h, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have hre : ∫ α in (0 : ℝ)..1, (Efun N α * (starRingEnd ℂ) (Farey.Mfun N α)).re = (Xvar N).re := by
    have := Complex.reCLM.intervalIntegral_comp_comm (intervalIntegrable_E_conjM hN hQ)
    simpa [Xvar] using this
  have hA1 : A1var N = Ivar N + A2var N + 2 * (Xvar N).re := by
    unfold A1var
    rw [intervalIntegral.integral_congr (fun α _ => hpt α), intervalIntegral.integral_add
      ((intervalIntegrable_normSq_Efun hN hQ 0 1).add (intervalIntegrable_normSq_Mfun hN hQ))
      (intervalIntegrable_re_E_conjM hN hQ), intervalIntegral.integral_add (intervalIntegrable_normSq_Efun hN hQ 0 1)
      (intervalIntegrable_normSq_Mfun hN hQ), intervalIntegral.integral_const_mul, hre]
    rfl
  linarith

/-! ## Convergence of `B` -/

lemma Bterm_nonneg (N : ℝ) (n : ℕ) : 0 ≤ Bterm N n := by
  unfold Bterm; split_ifs <;> positivity

/-- The `n`-th term of Lemma 4.1 at `n ≥ 1`. -/
lemma P1term_pos (N : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(if 1 ≤ (n : ℤ) then ((Elementary.Rfun (n : ℤ).toNat * Real.exp (-(((n : ℤ).toNat : ℝ) * nu N)) : ℝ) : ℂ)
        else 0) - fourierCoeffOn (zero_lt_one' ℝ) (fun α => Farey.Mfun N α ^ 2) (n : ℤ)‖ ^ 2 =
      ‖((Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) - mcoef N n‖ ^ 2 := by
  rw [if_pos (by exact_mod_cast hn), Int.toNat_natCast]
  rfl

/-- `|R rⁿ − n𝔖 rⁿ|² = Vterm` as a complex norm. -/
lemma Vterm_eq_normSq (N : ℝ) (n : ℕ) :
    Elementary.Vterm (667 / 1250) N n =
      ‖((Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) -
        ((n * Elementary.singSeries n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ)‖ ^ 2 := by
  rw [Vterm_eq_sq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The series `B` converges** (`λN > 0`, `N > 0`, `Q ≥ 2`). -/
theorem Bterm_summable {N : ℝ} (hN : 0 < lam * N) (hN0 : 0 < N) (hQ : 2 ≤ Qn N) : Summable (Bterm N) := by
  have hP1 := P1_parseval_Mfun hN hQ
  have hP1n := hP1.summable.comp_injective Nat.cast_injective
  have hV := (Elementary.Vterm_summable (lam := 667 / 1250) (by norm_num) hN0)
  refine Summable.of_nonneg_of_le (Bterm_nonneg N) (fun n => ?_) ((hP1n.mul_left 2).add (hV.mul_left 2))
  have hP0 : 0 ≤ ‖(if 1 ≤ (n : ℤ) then ((Elementary.Rfun (n : ℤ).toNat *
      Real.exp (-(((n : ℤ).toNat : ℝ) * nu N)) : ℝ) : ℂ) else 0) -
      fourierCoeffOn (zero_lt_one' ℝ) (fun α => Farey.Mfun N α ^ 2) (n : ℤ)‖ ^ 2 := by positivity
  have hV0 := Elementary.Vterm_nonneg (667 / 1250) N n
  unfold Bterm
  split_ifs with hn
  · simp only [Function.comp_apply]
    rw [P1term_pos N hn, Vterm_eq_normSq]
    set a := ((Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ)
    set c := ((n * Elementary.singSeries n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ)
    have he : mcoef N n - c = -(a - mcoef N n) + (a - c) := by ring
    rw [he]
    have h1 := norm_add_le (-(a - mcoef N n)) (a - c)
    rw [norm_neg] at h1
    have h2 : 0 ≤ ‖-(a - mcoef N n) + (a - c)‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖a - mcoef N n‖ - ‖a - c‖), norm_nonneg (a - mcoef N n), norm_nonneg (a - c)]
  · simp only [Function.comp_apply]
    linarith

/-! ## Minkowski -/

/-- Minkowski in `ℓ²` for nonnegative sequences, square-root form. -/
lemma sqrt_tsum_add_sq_le {u v : ℕ → ℝ} (hu0 : ∀ n, 0 ≤ u n) (hv0 : ∀ n, 0 ≤ v n)
    (hu : Summable fun n => u n ^ 2) (hv : Summable fun n => v n ^ 2) :
    (Summable fun n => (u n + v n) ^ 2) ∧
      √(∑' n, (u n + v n) ^ 2) ≤ √(∑' n, u n ^ 2) + √(∑' n, v n ^ 2) := by
  have hu' : Summable fun n => u n ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hu
  have hv' : Summable fun n => v n ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hv
  have h := Real.Lp_add_le_tsum_of_nonneg (p := 2) (by norm_num) hu0 hv0 hu' hv'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  exact h

/-- Minkowski in `L²(0,1)` for nonnegative bounded measurable functions, square-root form. -/
lemma sqrt_integral_add_sq_le {U W : ℝ → ℝ} (hU : Measurable U) (hW : Measurable W) (hU0 : ∀ x, 0 ≤ U x)
    (hW0 : ∀ x, 0 ≤ W x) {CU CW : ℝ} (hCU : ∀ x, U x ≤ CU) (hCW : ∀ x, W x ≤ CW) :
    √(∫ x in (0 : ℝ)..1, (U x + W x) ^ 2) ≤ √(∫ x in (0 : ℝ)..1, U x ^ 2) + √(∫ x in (0 : ℝ)..1, W x ^ 2) := by
  have hbU : ∀ x, ‖U x‖ ≤ CU := fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hU0 x)]; exact hCU x
  have hbW : ∀ x, ‖W x‖ ≤ CW := fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hW0 x)]; exact hCW x
  have hCU0 : 0 ≤ CU := (hU0 0).trans (hCU 0)
  have hCW0 : 0 ≤ CW := (hW0 0).trans (hCW 0)
  have iU2 : IntervalIntegrable (fun x => U x ^ 2) volume 0 1 :=
    intervalIntegrable_of_bound (hU.pow_const 2).aestronglyMeasurable (C := CU ^ 2) (fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbU x) 2) 0 1
  have iW2 : IntervalIntegrable (fun x => W x ^ 2) volume 0 1 :=
    intervalIntegrable_of_bound (hW.pow_const 2).aestronglyMeasurable (C := CW ^ 2) (fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbW x) 2) 0 1
  have iUW : IntervalIntegrable (fun x => 2 * (U x * W x)) volume 0 1 :=
    intervalIntegrable_of_bound (measurable_const.mul (hU.mul hW)).aestronglyMeasurable (C := 2 * (CU * CW))
      (fun x => by
        show ‖2 * (U x * W x)‖ ≤ 2 * (CU * CW)
        rw [norm_mul, norm_mul, Real.norm_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hbU x) (hbW x) (norm_nonneg _) hCU0) zero_le_two) 0 1
  have ha : 0 ≤ ∫ x in (0 : ℝ)..1, U x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  have hb : 0 ≤ ∫ x in (0 : ℝ)..1, W x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  -- Cauchy–Schwarz
  have hCS : ∫ x in (0 : ℝ)..1, U x * W x ≤
      √(∫ x in (0 : ℝ)..1, U x ^ 2) * √(∫ x in (0 : ℝ)..1, W x ^ 2) := by
    have hmU : MemLp U (ENNReal.ofReal 2) (volume.restrict (Set.Ioc 0 1)) :=
      MemLp.of_bound hU.aestronglyMeasurable CU (ae_of_all _ hbU)
    have hmW : MemLp W (ENNReal.ofReal 2) (volume.restrict (Set.Ioc 0 1)) :=
      MemLp.of_bound hW.aestronglyMeasurable CW (ae_of_all _ hbW)
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (ae_of_all _ hU0)
      (ae_of_all _ hW0) hmU hmW
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    exact h
  have hexp : ∫ x in (0 : ℝ)..1, (U x + W x) ^ 2 =
      (∫ x in (0 : ℝ)..1, U x ^ 2) + (∫ x in (0 : ℝ)..1, 2 * (U x * W x)) + ∫ x in (0 : ℝ)..1, W x ^ 2 := by
    rw [← intervalIntegral.integral_add iU2 iUW, ← intervalIntegral.integral_add (iU2.add iUW) iW2]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  have h2UW : ∫ x in (0 : ℝ)..1, 2 * (U x * W x) = 2 * ∫ x in (0 : ℝ)..1, U x * W x :=
    intervalIntegral.integral_const_mul (2 : ℝ) (fun x => U x * W x)
  have hle : ∫ x in (0 : ℝ)..1, (U x + W x) ^ 2 ≤
      (√(∫ x in (0 : ℝ)..1, U x ^ 2) + √(∫ x in (0 : ℝ)..1, W x ^ 2)) ^ 2 := by
    rw [hexp, h2UW]
    have h1 := Real.sq_sqrt ha
    have h2 := Real.sq_sqrt hb
    nlinarith
  calc √(∫ x in (0 : ℝ)..1, (U x + W x) ^ 2)
      ≤ √((√(∫ x in (0 : ℝ)..1, U x ^ 2) + √(∫ x in (0 : ℝ)..1, W x ^ 2)) ^ 2) := Real.sqrt_le_sqrt hle
    _ = √(∫ x in (0 : ℝ)..1, U x ^ 2) + √(∫ x in (0 : ℝ)..1, W x ^ 2) := Real.sqrt_sq (by positivity)

/-! ## Lemma `lem:P4c` -/

/-- **Lemma `lem:P4c`, first inequality**: `√V(N) ≤ ‖f² − 𝔐²‖₂ + √B` (`λ = 667/1250`, `λN > 0`, `N > 0`, `Q ≥ 2`). -/
theorem P4c_first {N : ℝ} (hN : 0 < lam * N) (hN0 : 0 < N) (hQ : 2 ≤ Qn N) :
    √(Elementary.V (667 / 1250) N) ≤
      √(∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2) + √(Bvar N) := by
  set rr : ℕ → ℂ := fun n => ((Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ)
  set cc : ℕ → ℂ := fun n => ((n * Elementary.singSeries n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ)
  set u : ℕ → ℝ := fun n => if 1 ≤ n then ‖rr n - mcoef N n‖ else 0
  set v : ℕ → ℝ := fun n => if 1 ≤ n then ‖mcoef N n - cc n‖ else 0
  have hu0 : ∀ n, 0 ≤ u n := fun n => by simp only [u]; split_ifs <;> positivity
  have hv0 : ∀ n, 0 ≤ v n := fun n => by simp only [v]; split_ifs <;> positivity
  have hP1 := P1_parseval_Mfun hN hQ
  -- `Σ u² ≤ ∫|f² − 𝔐²|²`
  have hu_le : ∀ n : ℕ, u n ^ 2 ≤ ‖(if 1 ≤ ((n : ℕ) : ℤ) then ((Elementary.Rfun ((n : ℕ) : ℤ).toNat *
      Real.exp (-((((n : ℕ) : ℤ).toNat : ℝ) * nu N)) : ℝ) : ℂ) else 0) -
      fourierCoeffOn (zero_lt_one' ℝ) (fun α => Farey.Mfun N α ^ 2) ((n : ℕ) : ℤ)‖ ^ 2 := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [u, if_pos hn]
      rw [P1term_pos N hn]
    · simp only [u, if_neg hn]
      rw [sq, zero_mul]; positivity
  have hu2 : Summable fun n => u n ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hu_le (hP1.summable.comp_injective Nat.cast_injective)
  have hu_sum : ∑' n, u n ^ 2 ≤ ∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2 :=
    hasSum_le_inj (fun n : ℕ => (n : ℤ)) Nat.cast_injective (fun _ _ => by positivity) hu_le hu2.hasSum hP1
  -- `Σ v² = B`
  have hv_eq : ∀ n, v n ^ 2 = Bterm N n := fun n => by
    by_cases hn : 1 ≤ n
    · simp only [v, Bterm, if_pos hn]; rfl
    · simp only [v, Bterm, if_neg hn]; ring
  have hv2 : Summable fun n => v n ^ 2 := by
    simp_rw [hv_eq]; exact Bterm_summable hN hN0 hQ
  have hv_sum : ∑' n, v n ^ 2 = Bvar N := by simp_rw [hv_eq]; rfl
  -- `Vterm ≤ (u + v)²`
  have hVle : ∀ n, Elementary.Vterm (667 / 1250) N n ≤ (u n + v n) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; rw [Elementary.Vterm_zero]; positivity
    · have hn' : 1 ≤ n := hn
      simp only [u, v, if_pos hn']
      rw [Vterm_eq_normSq]
      have he : rr n - cc n = (rr n - mcoef N n) + (mcoef N n - cc n) := by ring
      have h1 : ‖rr n - cc n‖ ≤ ‖rr n - mcoef N n‖ + ‖mcoef N n - cc n‖ := by
        rw [he]; exact norm_add_le _ _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨huv, hmk⟩ := sqrt_tsum_add_sq_le hu0 hv0 hu2 hv2
  have hVsum : Elementary.V (667 / 1250) N ≤ ∑' n, (u n + v n) ^ 2 :=
    (V_hasSum hN0).summable.tsum_le_tsum hVle huv
  calc √(Elementary.V (667 / 1250) N) ≤ √(∑' n, (u n + v n) ^ 2) := Real.sqrt_le_sqrt hVsum
    _ ≤ √(∑' n, u n ^ 2) + √(∑' n, v n ^ 2) := hmk
    _ ≤ √(∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2) + √(Bvar N) := by
        rw [hv_sum]; exact add_le_add (Real.sqrt_le_sqrt hu_sum) le_rfl

/-- **Lemma `lem:P4c`, second inequality**: if `|E(α)| ≤ S` for every `α`, `‖f² − 𝔐²‖₂ ≤ S√I + 2√𝕁`. -/
theorem P4c_second {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) {S : ℝ} (hS : ∀ α, ‖Efun N α‖ ≤ S) :
    √(∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2) ≤ S * √(Ivar N) + 2 * √(Jvar N) := by
  set CE := (∑' n : ℕ, Λ n * Real.exp (-((n : ℝ) * nu N))) + lam * N
  have hCE0 : 0 ≤ CE := CE_nonneg hN hQ
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  set U : ℝ → ℝ := fun α => ‖Efun N α‖ ^ 2
  set W : ℝ → ℝ := fun α => 2 * (‖Efun N α‖ * ‖Farey.Mfun N α‖)
  have hUm : Measurable U := (measurable_Efun hN).norm.pow_const 2
  have hWm : Measurable W := measurable_const.mul ((measurable_Efun hN).norm.mul (Farey.measurable_Mfun N).norm)
  have hU0 : ∀ x, 0 ≤ U x := fun x => by positivity
  have hW0 : ∀ x, 0 ≤ W x := fun x => by positivity
  have hCU : ∀ x, U x ≤ CE ^ 2 := fun x => pow_le_pow_left₀ (norm_nonneg _) (norm_Efun_le hN hQ x) 2
  have hCW : ∀ x, W x ≤ 2 * (CE * (lam * N)) := fun x =>
    mul_le_mul_of_nonneg_left (mul_le_mul (norm_Efun_le hN hQ x) (Farey.norm_Mfun_le hN hQ x) (norm_nonneg _)
      hCE0) zero_le_two
  have hmk := sqrt_integral_add_sq_le hUm hWm hU0 hW0 hCU hCW
  -- `|f² − 𝔐²| ≤ U + W`
  have hpt : ∀ α, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2 ≤ (U α + W α) ^ 2 := by
    intro α
    have h : fGen N α ^ 2 - Farey.Mfun N α ^ 2 = Efun N α ^ 2 + 2 * (Efun N α * Farey.Mfun N α) := by
      unfold Efun; ring
    have h1 : ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ≤ U α + W α := by
      rw [h]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      simp only [U, W, norm_pow, norm_mul, Complex.norm_ofNat]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have iF : IntervalIntegrable (fun α => ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2) volume 0 1 :=
    intervalIntegrable_of_bound ((((measurable_fGen hN).pow_const 2).sub
        ((Farey.measurable_Mfun N).pow_const 2)).norm.pow_const 2).aestronglyMeasurable
      (C := (CE ^ 2 + 2 * (CE * (lam * N))) ^ 2) (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact (hpt x).trans (pow_le_pow_left₀ (by linarith [hU0 x, hW0 x]) (add_le_add (hCU x) (hCW x)) 2)) 0 1
  have iUW : IntervalIntegrable (fun α => (U α + W α) ^ 2) volume 0 1 :=
    intervalIntegrable_of_bound ((hUm.add hWm).pow_const 2).aestronglyMeasurable
      (C := (CE ^ 2 + 2 * (CE * (lam * N))) ^ 2) (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (by linarith [hU0 x, hW0 x]) (add_le_add (hCU x) (hCW x)) 2) 0 1
  have hF : ∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2 ≤ ∫ α in (0 : ℝ)..1, (U α + W α) ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one iF iUW (fun x _ => hpt x)
  -- `∫ U² ≤ S² I`
  have iU2 : IntervalIntegrable (fun α => U α ^ 2) volume 0 1 :=
    intervalIntegrable_of_bound (hUm.pow_const 2).aestronglyMeasurable (C := (CE ^ 2) ^ 2) (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (hU0 x) (hCU x) 2) 0 1
  have hU2 : ∫ α in (0 : ℝ)..1, U α ^ 2 ≤ S ^ 2 * Ivar N := by
    unfold Ivar
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one iU2
      ((intervalIntegrable_normSq_Efun hN hQ 0 1).const_mul _) (fun x _ => ?_)
    simp only [U]
    have h1 : ‖Efun N x‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hS x) 2
    have h2 : 0 ≤ ‖Efun N x‖ ^ 2 := by positivity
    calc (‖Efun N x‖ ^ 2) ^ 2 = ‖Efun N x‖ ^ 2 * ‖Efun N x‖ ^ 2 := by ring
      _ ≤ S ^ 2 * ‖Efun N x‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h2
  -- `∫ W² = 4𝕁`
  have hW2 : ∫ α in (0 : ℝ)..1, W α ^ 2 = 4 * Jvar N := by
    unfold Jvar
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [W]; ring
  have hI0 : 0 ≤ Ivar N := intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  have hJ0 : 0 ≤ Jvar N := intervalIntegral.integral_nonneg zero_le_one (fun x _ => by positivity)
  have hs1 : √(∫ α in (0 : ℝ)..1, U α ^ 2) ≤ S * √(Ivar N) := by
    calc √(∫ α in (0 : ℝ)..1, U α ^ 2) ≤ √(S ^ 2 * Ivar N) := Real.sqrt_le_sqrt hU2
      _ = S * √(Ivar N) := by rw [Real.sqrt_mul (sq_nonneg S), Real.sqrt_sq hS0]
  have hs2 : √(∫ α in (0 : ℝ)..1, W α ^ 2) = 2 * √(Jvar N) := by
    rw [hW2, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc √(∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2)
      ≤ √(∫ α in (0 : ℝ)..1, (U α + W α) ^ 2) := Real.sqrt_le_sqrt hF
    _ ≤ √(∫ α in (0 : ℝ)..1, U α ^ 2) + √(∫ α in (0 : ℝ)..1, W α ^ 2) := hmk
    _ ≤ S * √(Ivar N) + 2 * √(Jvar N) := by rw [hs2]; exact add_le_add hs1 le_rfl

/-- **Lemma `lem:P4c`**: `√V(N) ≤ ‖f² − 𝔐²‖₂ + √B ≤ S√I + 2√𝕁 + √B` for every `S ≥ sup|E|`
(`λ = 667/1250`, `λN > 0`, `N > 0`, `Q ≥ 2`). -/
theorem P4c {N : ℝ} (hN : 0 < lam * N) (hN0 : 0 < N) (hQ : 2 ≤ Qn N) {S : ℝ} (hS : ∀ α, ‖Efun N α‖ ≤ S) :
    √(Elementary.V (667 / 1250) N) ≤
        √(∫ α in (0 : ℝ)..1, ‖fGen N α ^ 2 - Farey.Mfun N α ^ 2‖ ^ 2) + √(Bvar N) ∧
      √(Elementary.V (667 / 1250) N) ≤ S * √(Ivar N) + 2 * √(Jvar N) + √(Bvar N) := by
  have h1 := P4c_first hN hN0 hQ
  refine ⟨h1, h1.trans (add_le_add (P4c_second hN hQ hS) le_rfl)⟩

end

end Goldbach.Analytic.LowOrder
