import Mathlib
import Goldbach.Basic
import Goldbach.Cert.SharpDefs

/-!
# Prime-power contribution at exceptional `n` (Phase 5, step 3) — Lemma P6 of `lemmas_4b.md`

Paper source: `code/notes/lemmas_4b.md` (Revision 1), §0 and Lemma P6.

* §0: `R(n) = Σ_{m₁+m₂=n, m_i≥1} Λ(m₁)Λ(m₂)` (`Rfun`; Mathlib's `ArithmeticFunction.vonMangoldt`;
  the terms with `m₁ = 0` or `m₂ = 0` vanish because `Λ(0) = 0`, so the sum over the whole
  antidiagonal is the paper's sum).
* P6(a): for every integer `n ≥ 4` that is not a sum of two primes, `R(n) ≤ 2 log n (ψ(n) − θ(n))`.
* P6(b): `θ(y) ≤ y log 4` (`y ≥ 0`; Mathlib `Chebyshev.theta_le_log4_mul_x`, from
  `primorial_le_4_pow`), and for `x ≥ 1`: `ψ(x) − θ(x) ≤ log 4 · √x + 2x^{1/3} log x`.
* P6(c): hence `R(n) ≤ g(n) := 2 log 4 · √n log n + 4 n^{1/3} log² n` (`gP6`), and `g(x)/x` is
  decreasing on `[e³, ∞)`.

Link to step 2a: `Cert.Sharp.gP6` (`SharpDefs.lean`, the `g(N_*)` entering `η_*`) is `gP6 N_*`
(`sharp_gP6_eq`).
-/

namespace Goldbach.Elementary

open Finset Real Chebyshev
open ArithmeticFunction hiding log

/-- `R(n) = Σ_{m₁+m₂=n} Λ(m₁)Λ(m₂)` (lemmas_4b §0; the terms with a zero entry vanish since
`Λ(0) = 0`, so this is the paper's sum over `m₁, m₂ ≥ 1`). -/
noncomputable def Rfun (n : ℕ) : ℝ := ∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2

/-- `g(x) = 2 log 4 · √x · log x + 4 x^{1/3} log² x` (lemmas_4b P6(c)). -/
noncomputable def gP6 (x : ℝ) : ℝ :=
  2 * Real.log 4 * Real.sqrt x * Real.log x + 4 * x ^ ((1 : ℝ) / 3) * Real.log x ^ 2

theorem Rfun_nonneg (n : ℕ) : 0 ≤ Rfun n :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)

theorem vonMangoldt_le_self (m : ℕ) : Λ m ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg m))

/-- Crude size bound (for the convergence of `V(N)`): `R(n) ≤ (n+1) n²`. -/
theorem Rfun_le (n : ℕ) : Rfun n ≤ ((n : ℝ) + 1) * (n : ℝ) ^ 2 := by
  unfold Rfun
  calc ∑ x ∈ antidiagonal n, Λ x.1 * Λ x.2 ≤ ∑ _x ∈ antidiagonal n, (n : ℝ) * n := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have h1 : Λ x.1 ≤ n := (vonMangoldt_le_self _).trans (by exact_mod_cast (by omega : x.1 ≤ n))
        have h2 : Λ x.2 ≤ n := (vonMangoldt_le_self _).trans (by exact_mod_cast (by omega : x.2 ≤ n))
        exact mul_le_mul h1 h2 vonMangoldt_nonneg (Nat.cast_nonneg _)
    _ = ((n : ℝ) + 1) * (n : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; push_cast; ring

/-- `Λ` restricted to non-primes (the prime powers `p^k`, `k ≥ 2`). -/
noncomputable def LamNP (m : ℕ) : ℝ := if m.Prime then 0 else Λ m

theorem LamNP_nonneg (m : ℕ) : 0 ≤ LamNP m := by
  unfold LamNP; split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

/-- `ψ(n) − θ(n) = Σ_{m ≤ n} Λ(m) 1_{m not prime}`. -/
theorem psi_sub_theta_eq_sum (n : ℕ) : ψ n - θ n = ∑ m ∈ range (n + 1), LamNP m := by
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h0 : LamNP 0 = 0 := by simp [LamNP]
  rw [h0, zero_add]
  apply Finset.sum_congr
  · ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  · intro m _; unfold LamNP; split_ifs <;> simp_all

/-- **Lemma P6(a)** (lemmas_4b): for `n ≥ 4` not a sum of two primes,
`R(n) ≤ 2 log n (ψ(n) − θ(n))`. -/
theorem Rfun_le_psi_sub_theta {n : ℕ} (hn : 4 ≤ n) (hns : ¬ IsSumOfTwoPrimes n) :
    Rfun n ≤ 2 * Real.log n * (ψ n - θ n) := by
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hle : ∀ m ≤ n, Λ m ≤ Real.log n := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simpa using hlogn
    · exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hm))
  -- termwise: Λ(a)Λ(b) ≤ log n (Λ'(a) + Λ'(b))
  have hterm : ∀ x ∈ antidiagonal n,
      Λ x.1 * Λ x.2 ≤ Real.log n * LamNP x.1 + Real.log n * LamNP x.2 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have ha := hle x.1 (by omega)
    have hb := hle x.2 (by omega)
    by_cases h1 : x.1.Prime
    · by_cases h2 : x.2.Prime
      · exact absurd ⟨x.1, x.2, h1, h2, hx⟩ hns
      · have e2 : LamNP x.2 = Λ x.2 := by simp [LamNP, h2]
        rw [e2]
        have := LamNP_nonneg x.1
        nlinarith [vonMangoldt_nonneg (n := x.1), vonMangoldt_nonneg (n := x.2)]
    · have e1 : LamNP x.1 = Λ x.1 := by simp [LamNP, h1]
      rw [e1]
      have := LamNP_nonneg x.2
      nlinarith [vonMangoldt_nonneg (n := x.1), vonMangoldt_nonneg (n := x.2)]
  have hs1 : ∑ x ∈ antidiagonal n, LamNP x.1 = ∑ m ∈ range (n + 1), LamNP m := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hs2 : ∑ x ∈ antidiagonal n, LamNP x.2 = ∑ m ∈ range (n + 1), LamNP m := by
    rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rfl
  calc Rfun n ≤ ∑ x ∈ antidiagonal n, (Real.log n * LamNP x.1 + Real.log n * LamNP x.2) :=
        Finset.sum_le_sum hterm
    _ = Real.log n * ∑ x ∈ antidiagonal n, LamNP x.1 +
          Real.log n * ∑ x ∈ antidiagonal n, LamNP x.2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = 2 * Real.log n * (ψ n - θ n) := by
        rw [hs1, hs2, psi_sub_theta_eq_sum]; ring

/-- **Lemma P6(b)** (lemmas_4b), second part: for real `x ≥ 1`,
`ψ(x) − θ(x) ≤ log 4 · √x + 2 x^{1/3} log x`. -/
theorem psi_sub_theta_le_P6 {x : ℝ} (hx : 1 ≤ x) :
    ψ x - θ x ≤ Real.log 4 * Real.sqrt x + 2 * x ^ ((1 : ℝ) / 3) * Real.log x := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
  have hx13 : 0 ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by linarith) _
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases h2 : x < 2
  · rw [psi_eq_zero_of_lt_two h2, theta_eq_zero_of_lt_two h2, sub_zero]
    have := Real.sqrt_nonneg x
    positivity
  push Not at h2
  rw [psi_eq_theta_add_sum_theta h2, add_sub_cancel_left]
  set K := ⌊Real.log x / Real.log 2⌋₊
  -- split off k = 2
  have hsub : Icc 2 K ⊆ insert 2 (Icc 3 K) := by
    intro k hk; rw [Finset.mem_Icc] at hk
    rw [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnn : ∀ k, 0 ≤ θ (x ^ ((1 : ℝ) / (k : ℝ))) := fun _ => theta_nonneg _
  have step1 : ∑ k ∈ Icc 2 K, θ (x ^ ((1 : ℝ) / (k : ℝ))) ≤
      ∑ k ∈ insert 2 (Icc 3 K), θ (x ^ ((1 : ℝ) / (k : ℝ))) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnn k)
  rw [Finset.sum_insert (by simp)] at step1
  -- k = 2 term
  have hk2 : θ (x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ))) ≤ Real.log 4 * Real.sqrt x := by
    have : x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [this]; exact theta_le_log4_mul_x (Real.sqrt_nonneg x)
  -- k ≥ 3 terms
  have hk3 : ∀ k ∈ Icc 3 K, θ (x ^ ((1 : ℝ) / (k : ℝ))) ≤ Real.log 4 * x ^ ((1 : ℝ) / 3) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hle : x ^ ((1 : ℝ) / (k : ℝ)) ≤ x ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le hx (one_div_le_one_div_of_le (by norm_num) hk3')
    exact (theta_mono hle).trans (theta_le_log4_mul_x hx13)
  have hsum3 : ∑ k ∈ Icc 3 K, θ (x ^ ((1 : ℝ) / (k : ℝ))) ≤
      ((K - 2 : ℕ) : ℝ) * (Real.log 4 * x ^ ((1 : ℝ) / 3)) := by
    calc _ ≤ ∑ _k ∈ Icc 3 K, Real.log 4 * x ^ ((1 : ℝ) / 3) := Finset.sum_le_sum hk3
      _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 2
  have hK : ((K - 2 : ℕ) : ℝ) ≤ Real.log x / Real.log 2 := by
    have h1 : ((K - 2 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 2
    exact h1.trans (Nat.floor_le (div_nonneg hlog (Real.log_nonneg (by norm_num))))
  have hl42 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hfin : ((K - 2 : ℕ) : ℝ) * (Real.log 4 * x ^ ((1 : ℝ) / 3)) ≤ 2 * x ^ ((1 : ℝ) / 3) * Real.log x := by
    calc ((K - 2 : ℕ) : ℝ) * (Real.log 4 * x ^ ((1 : ℝ) / 3))
        ≤ Real.log x / Real.log 2 * (Real.log 4 * x ^ ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * x ^ ((1 : ℝ) / 3) * Real.log x := by rw [hl42]; field_simp
  linarith

/-- **Lemma P6(c)** (lemmas_4b): for every integer `n ≥ 4` that is not a sum of two primes,
`R(n) ≤ g(n) = 2 log 4 · √n log n + 4 n^{1/3} log² n`. -/
theorem Rfun_le_gP6 {n : ℕ} (hn : 4 ≤ n) (hns : ¬ IsSumOfTwoPrimes n) : Rfun n ≤ gP6 n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg h1
  have hb := psi_sub_theta_le_P6 h1
  calc Rfun n ≤ 2 * Real.log n * (ψ n - θ n) := Rfun_le_psi_sub_theta hn hns
    _ ≤ 2 * Real.log n * (Real.log 4 * Real.sqrt n + 2 * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = gP6 n := by unfold gP6; ring

/-- `g(x)/x = 2 log 4 · (log x/√x) + 4 (log x / x^{1/3})²` for `x > 0`. -/
theorem gP6_div_eq {x : ℝ} (hx : 0 < x) :
    gP6 x / x = 2 * Real.log 4 * (Real.log x / Real.sqrt x) +
      4 * (Real.log x / x ^ ((1 : ℝ) / 3)) ^ 2 := by
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  have hc : (x ^ ((1 : ℝ) / 3)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have hsp : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hcp : 0 < x ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hx _
  have e1 : Real.sqrt x * Real.log x / x = Real.log x / Real.sqrt x := by
    rw [div_eq_div_iff hx.ne' hsp.ne']
    rw [show Real.sqrt x * Real.log x * Real.sqrt x = Real.log x * (Real.sqrt x * Real.sqrt x) by ring,
      hs]
  have e2 : x ^ ((1 : ℝ) / 3) * Real.log x ^ 2 / x = (Real.log x / x ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [div_pow, div_eq_div_iff hx.ne' (by positivity)]
    rw [show x ^ ((1 : ℝ) / 3) * Real.log x ^ 2 * (x ^ ((1 : ℝ) / 3)) ^ 2 =
      Real.log x ^ 2 * (x ^ ((1 : ℝ) / 3)) ^ 3 by ring, hc]
  have : gP6 x / x = 2 * Real.log 4 * (Real.sqrt x * Real.log x / x) +
      4 * (x ^ ((1 : ℝ) / 3) * Real.log x ^ 2 / x) := by
    unfold gP6; ring
  rw [this, e1, e2]

/-- **Lemma P6(c)**, monotonicity: `x ↦ g(x)/x` is decreasing on `[e³, ∞)`. -/
theorem gP6_div_antitoneOn : AntitoneOn (fun x => gP6 x / x) (Set.Ici (Real.exp 3)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 3) hx
  have hy0 : 0 < y := lt_of_lt_of_le hx0 hxy
  simp only
  rw [gP6_div_eq hx0, gP6_div_eq hy0]
  have e23 : Real.exp 2 ≤ Real.exp 3 := Real.exp_le_exp.2 (by norm_num)
  have h1 : Real.log y / Real.sqrt y ≤ Real.log x / Real.sqrt x :=
    Real.log_div_sqrt_antitoneOn (Set.mem_Ici.2 (e23.trans hx)) (Set.mem_Ici.2 (e23.trans hy)) hxy
  have e3 : Real.exp ((1 : ℝ) / 3)⁻¹ = Real.exp 3 := by norm_num
  have h2 : Real.log y / y ^ ((1 : ℝ) / 3) ≤ Real.log x / x ^ ((1 : ℝ) / 3) :=
    Real.log_div_self_rpow_antitoneOn (by norm_num : (0 : ℝ) < 1 / 3)
      (Set.mem_Ici.2 (by rw [e3]; exact hx)) (Set.mem_Ici.2 (by rw [e3]; exact hy)) hxy
  have hy1 : 1 ≤ y := le_trans (by linarith [Real.add_one_le_exp (3 : ℝ)]) hy
  have h2' : 0 ≤ Real.log y / y ^ ((1 : ℝ) / 3) :=
    div_nonneg (Real.log_nonneg hy1) (Real.rpow_nonneg hy0.le _)
  have h2sq := pow_le_pow_left₀ h2' h2 2
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith

/-- For `x ≥ N ≥ e³`: `g(x) ≤ (g(N)/N) · x`. -/
theorem gP6_le_of_ge {N x : ℝ} (hN : Real.exp 3 ≤ N) (hx : N ≤ x) :
    gP6 x ≤ gP6 N / N * x := by
  have hx0 : 0 < x := lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos 3) hN) hx
  have := gP6_div_antitoneOn (Set.mem_Ici.2 hN) (Set.mem_Ici.2 (hN.trans hx)) hx
  simp only at this
  rwa [div_le_iff₀ hx0] at this

/-- The `g(N_*)` of `SharpDefs.lean` (entering `η_*`) is `gP6 N_*`. -/
theorem sharp_gP6_eq : Cert.Sharp.gP6 = gP6 Cert.Sharp.Nst := by
  unfold Cert.Sharp.gP6 gP6 Cert.Sharp.sqN Cert.Sharp.L
  ring

end Goldbach.Elementary
