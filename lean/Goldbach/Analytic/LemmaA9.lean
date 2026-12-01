/-
Faz 5 M5b. Paper §7, Lemma 7.5 (`lem:A9`): for every integer `q ≥ 1`,
`ω(q) ≤ log q / log 2` and `q/φ(q) ≤ 1 + ω(q)`.

`ω = ArithmeticFunction.cardDistinctFactors` (Mathlib), `φ = Nat.totient`.

Proof as in the paper: `2^{ω(q)} ≤ ∏_{p ∣ q} p ≤ q`; and `q/φ(q) = ∏_{p ∣ q} p/(p−1)` (Euler product,
`Nat.totient_mul_prod_primeFactors`), and if `p₁ < … < p_k` are the prime factors then `p_i ≥ i + 1`, so the product is
at most `∏_{i ≤ k} (i+1)/i = k + 1`. In Lean the last step is `prod_div_pred_le_card_succ`, proved by induction on
the largest element (`Finset.induction_on_max`) for every finite set of naturals `≥ 2` (primality is not needed).
-/
import Mathlib

open Finset

namespace Goldbach.Analytic

open ArithmeticFunction
open scoped ArithmeticFunction.omega

/-- `ω(q)` is the number of distinct prime factors: `ω q = q.primeFactors.card`. -/
theorem cardDistinctFactors_eq_card_primeFactors (q : ℕ) : ω q = q.primeFactors.card := by
  rw [cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

/-- For a finite set `S` of naturals `≥ 2`: `∏_{p ∈ S} p/(p−1) ≤ |S| + 1`. -/
theorem prod_div_pred_le_card_succ (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (S.card : ℝ) + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have ha2 : 2 ≤ a := hS a (mem_insert_self a S)
    have ih' := ih (fun p hp => hS p (mem_insert_of_mem hp))
    -- `|S| ≤ a − 2`: `S ⊆ [2, a)`
    have hsub : S ⊆ Finset.Ico 2 a := fun p hp => by
      rw [Finset.mem_Ico]; exact ⟨hS p (mem_insert_of_mem hp), hlt p hp⟩
    have hcard : S.card + 2 ≤ a := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this; omega
    have hcardR : (S.card : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hcard
    rw [prod_insert haS, card_insert_of_notMem haS]
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ a := by exact_mod_cast ha2
      linarith
    have hP0 : 0 ≤ ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
      apply prod_nonneg; intro p hp
      have : (2 : ℝ) ≤ p := by exact_mod_cast hS p (mem_insert_of_mem hp)
      apply div_nonneg <;> linarith
    have hfac : 0 ≤ (a : ℝ) / ((a : ℝ) - 1) := div_nonneg (by linarith) ha1.le
    calc (a : ℝ) / ((a : ℝ) - 1) * ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ (a : ℝ) / ((a : ℝ) - 1) * ((S.card : ℝ) + 1) := mul_le_mul_of_nonneg_left ih' hfac
      _ ≤ ((S.card + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        rw [div_mul_eq_mul_div, div_le_iff₀ ha1]
        nlinarith

/-- **Lemma 7.5 (A9), first part.** For every integer `q ≥ 1`: `ω(q) ≤ log q / log 2`. -/
theorem omega_le_log_div_log_two {q : ℕ} (hq : 1 ≤ q) :
    (ω q : ℝ) ≤ Real.log q / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2, cardDistinctFactors_eq_card_primeFactors]
  -- `2^{ω(q)} ≤ ∏_{p ∣ q} p ≤ q`
  have h1 : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have h3 : ((2 : ℕ) : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast h1.trans h2
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow] at h4
  push_cast at h4
  linarith

/-- `q/φ(q) = ∏_{p ∣ q} p/(p−1)` (Euler product, over `ℝ`). -/
theorem div_totient_eq_prod {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hE := Nat.totient_mul_prod_primeFactors q
  have hp1 : ∀ p ∈ q.primeFactors, (((p - 1 : ℕ) : ℝ)) = (p : ℝ) - 1 := fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).one_le
    push_cast [this]; ring
  have hE' : (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) =
      (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hE
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]; congr 1; exact prod_congr rfl hp1
  have ht : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hpos : ∀ p ∈ q.primeFactors, (0 : ℝ) < (p : ℝ) - 1 := fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hD : (0 : ℝ) < ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := prod_pos hpos
  rw [prod_div_distrib, div_eq_div_iff ht.ne' hD.ne']
  linarith [hE', mul_comm (Nat.totient q : ℝ) (∏ p ∈ q.primeFactors, (p : ℝ))]

/-- **Lemma 7.5 (A9), second part.** For every integer `q ≥ 1`: `q/φ(q) ≤ 1 + ω(q)`. -/
theorem div_totient_le_one_add_omega {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) ≤ 1 + (ω q : ℝ) := by
  rw [div_totient_eq_prod hq, cardDistinctFactors_eq_card_primeFactors, add_comm]
  exact prod_div_pred_le_card_succ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le

/-- **Lemma 7.5 (A9)** (both parts). -/
theorem lemmaA9 {q : ℕ} (hq : 1 ≤ q) :
    (ω q : ℝ) ≤ Real.log q / Real.log 2 ∧ (q : ℝ) / (Nat.totient q : ℝ) ≤ 1 + (ω q : ℝ) :=
  ⟨omega_le_log_div_log_two hq, div_totient_le_one_add_omega hq⟩

end Goldbach.Analytic
