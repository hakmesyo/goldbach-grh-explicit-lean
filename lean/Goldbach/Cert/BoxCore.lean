import Mathlib

/-!
# Verified rational bounds for `exp`, `log`, `π`, `e` (Phase 5, step 2b)

Core toolkit of the box/interval certificates of step 2b (`code/lean/FAZ5_PLAN.md` §1,
items N07, N08, N10, N22, N23, N26). Mathlib has no interval-arithmetic tactic at the pinned
commit; this file supplies the few verified primitives that the certificates need:

* lower bounds of `exp x` (`x ≥ 0`) by Taylor partial sums of `exp (x/n)` raised to the `n`-th
  power (`Real.sum_le_exp_of_nonneg`, `Real.exp_nat_mul`); hence **upper** bounds of `log a`;
* upper bounds of `exp x` (`0 ≤ x/n ≤ 1`) by the Taylor majorant `Real.exp_bound'`; hence
  **lower** bounds of `log a`;
* rational enclosures of `π` and `e` from Mathlib (`Real.pi_gt_d20`, `Real.pi_lt_d20`,
  `Real.exp_one_near_20`);
* the tangent-line bound `log u ≤ u / k + log k - 1` (concavity of `log`).

Every numerical side condition is a rational inequality closed by `norm_num`
(no `native_decide`, no `sorry`).
-/

namespace Goldbach.Cert.Box

open Real Finset

/-- Taylor lower sum of `exp (x/n)`, raised to the power `n`. -/
noncomputable def expLo (x : ℝ) (n m : ℕ) : ℝ :=
  (∑ i ∈ range m, (x / n) ^ i / (i.factorial : ℝ)) ^ n

/-- Taylor majorant of `exp (x/n)` (`Real.exp_bound'`), raised to the power `n`. -/
noncomputable def expHi (x : ℝ) (n m : ℕ) : ℝ :=
  ((∑ i ∈ range m, (x / n) ^ i / (i.factorial : ℝ)) +
    (x / n) ^ m * (m + 1) / ((m.factorial : ℝ) * m)) ^ n

theorem expLo_le_exp {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) (hn : 0 < n) : expLo x n m ≤ exp x := by
  unfold expLo
  have hxn : 0 ≤ x / n := div_nonneg hx (Nat.cast_nonneg n)
  have hs := Real.sum_le_exp_of_nonneg hxn m
  have hs0 : 0 ≤ ∑ i ∈ range m, (x / n) ^ i / (i.factorial : ℝ) :=
    sum_nonneg fun i _ => div_nonneg (pow_nonneg hxn i) (Nat.cast_nonneg _)
  calc (∑ i ∈ range m, (x / n) ^ i / (i.factorial : ℝ)) ^ n ≤ exp (x / n) ^ n :=
        pow_le_pow_left₀ hs0 hs n
    _ = exp x := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem exp_le_expHi {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (h1 : x / n ≤ 1) : exp x ≤ expHi x n m := by
  unfold expHi
  have hxn : 0 ≤ x / n := div_nonneg hx (Nat.cast_nonneg n)
  have hb := Real.exp_bound' hxn h1 hm
  calc exp x = exp (x / n) ^ n := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hb n

/-- Upper bound of `log a`: if `a ≤ expLo L n m` then `log a ≤ L`. -/
theorem log_le_of_le_expLo {a L : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (n m : ℕ) (hn : 0 < n)
    (h : a ≤ expLo L n m) : log a ≤ L := by
  have := h.trans (expLo_le_exp hL n m hn)
  calc log a ≤ log (exp L) := log_le_log ha this
    _ = L := log_exp L

/-- Lower bound of `log a`: if `expHi L n m ≤ a` then `L ≤ log a`. -/
theorem le_log_of_expHi_le {a L : ℝ} (hL : 0 ≤ L) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (h1 : L / n ≤ 1) (h : expHi L n m ≤ a) : L ≤ log a := by
  have he := (exp_le_expHi hL n m hn hm h1).trans h
  calc L = log (exp L) := (log_exp L).symm
    _ ≤ log a := log_le_log (exp_pos L) he

/-- Upper bound of `log a` for `0 < a ≤ 1`, from a lower bound of `log (1/a)`. -/
theorem log_le_neg_of_le_log_inv {a L : ℝ} (ha : 0 < a) (h : L ≤ log (1 / a)) :
    log a ≤ -L := by
  rw [one_div, Real.log_inv] at h
  linarith

/-- Lower bound of `log a` for `0 < a`, from an upper bound of `log (1/a)`. -/
theorem neg_le_log_of_log_inv_le {a L : ℝ} (ha : 0 < a) (h : log (1 / a) ≤ L) :
    -L ≤ log a := by
  rw [one_div, Real.log_inv] at h
  linarith

/-- Tangent-line bound (concavity of `log`): `log u ≤ u / k + log k - 1` for `u, k > 0`. -/
theorem log_le_tangent {u k : ℝ} (hu : 0 < u) (hk : 0 < k) : log u ≤ u / k + log k - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hk)
  rw [Real.log_div hu.ne' hk.ne'] at h
  linarith

/-! ## Enclosures of `π` and `e` -/

theorem pi_lo : (314159265358979323846 / 100000000000000000000 : ℝ) < π := by
  have := Real.pi_gt_d20; norm_num at this ⊢; linarith

theorem pi_hi : π < (314159265358979323847 / 100000000000000000000 : ℝ) := by
  have := Real.pi_lt_d20; norm_num at this ⊢; linarith

theorem e_lo : (363916618873 / 133877442384 - 1 / 10 ^ 20 : ℝ) ≤ exp 1 := by
  have := Real.exp_one_near_20
  rw [abs_le] at this
  linarith [this.1]

theorem e_hi : exp 1 ≤ (363916618873 / 133877442384 + 1 / 10 ^ 20 : ℝ) := by
  have := Real.exp_one_near_20
  rw [abs_le] at this
  linarith [this.2]

/-! ## Smoke test: `log 6 ≥ 179/100` and `log 7 ≤ 1946/1000` -/

example : (179 / 100 : ℝ) ≤ log 6 := by
  apply le_log_of_expHi_le (by norm_num) 2 10 (by norm_num) (by norm_num) (by norm_num)
  simp only [expHi, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

example : log 7 ≤ (1946 / 1000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 12 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

end Goldbach.Cert.Box
