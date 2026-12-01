import Mathlib
import Goldbach.Elementary.EulerMajorants

/-!
# Arithmetic sums of `μ²/φ` type (Phase 5, Lean M6a, Z2): Lemma A4(b), (c), (d) (and L8(b), L8(d))

Paper: Lemma `lem:A4` (b)–(d) (`paper/sections/s8_variance.tex`), notes `lemmas_4c_part2.md` §1.4 and `lemmas_4b.md`
L8(b). `μ²(q)` is written `((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2` and `φ(q)` is `(Nat.totient q : ℝ)`, as in
`Analytic/CoreIntegrals.lean`; sums over `q ≤ x` run over `Finset.Icc 1 ⌊x⌋₊`.

Method (the paper's): `q/φ(q) = ∏_{p∣q}(1 + 1/(p−1)) = Σ_{S ⊆ {p ∣ q}} ∏_{p∈S} 1/(p−1)` (Mathlib
`Finset.prod_one_add`); exchange the sums over `q` and over sets `S` of primes (`expand_sum_le`); `S ⊆ {p ∣ q}` implies
`d_S = ∏_{p∈S} p ∣ q`; the sum over multiples of `d_S` is bounded by `K/d_S`; finally
`Σ_S ∏_{p∈S} h(p)/p = ∏_p (1 + h(p)/p)` is a finite Euler product, bounded by the infinite one (`partial_le_c8b`, ...).
The `_cert` forms replace `c_{8b}, c_{1/2}, c_T` by `Cert.c8bP 10000`, `Cert.chalfP 10000`, `Cert.cTP 10000` (the
constants that enter `Cert/EstarDefs.lean`), via Lemma A4(e) (`EulerMajorants.lean`).
-/

namespace Goldbach.Elementary

open Finset Real

/-! ## Elementary sums over `k` -/

/-- `Σ_{1≤k≤X} 1/k ≤ 1 + log X`. -/
theorem sum_inv_le_one_add_log (X : ℕ) : ∑ k ∈ Icc 1 X, (1 : ℝ) / k ≤ 1 + Real.log X := by
  have h := harmonic_le_one_add_log X
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- `Σ_{k>z} 1/k² ≤ 2/z` (finite form; `z > 0`). -/
theorem sum_inv_sq_tail_le {z : ℝ} (hz : 0 < z) (X : ℕ) :
    ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => z < (k : ℝ)), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 / z := by
  set a := ⌊z⌋₊
  set K := max a X
  have hsub : (Icc 1 X).filter (fun k : ℕ => z < (k : ℝ)) ⊆ Ioc a K := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Ioc]
    exact ⟨(Nat.floor_lt hz.le).2 hk.2, le_trans hk.1.2 (le_max_right _ _)⟩
  set u : ℕ → ℝ := fun m => 2 / ((m : ℝ) + 1)
  have hterm : ∀ k ∈ Ioc a K, (1 : ℝ) / (k : ℝ) ^ 2 ≤ u (k - 1) - u k := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk1 : 1 ≤ k := by omega
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    simp only [u]
    rw [cast_pred_real hk1, sub_add_cancel]
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => z < (k : ℝ)), (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ Ioc a K, (1 : ℝ) / (k : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ k ∈ Ioc a K, (u (k - 1) - u k) := Finset.sum_le_sum hterm
    _ = u a - u K := sum_Ioc_telescope u K (le_max_left _ _)
    _ ≤ u a := by
        have : 0 ≤ u K := by simp only [u]; positivity
        linarith
    _ ≤ 2 / z := by
        simp only [u]
        exact div_le_div_of_nonneg_left (by norm_num) hz (Nat.lt_floor_add_one z).le

/-- `Σ_{a<k≤b} 1/k ≤ 1 + log(b/a)` (finite form; `0 < a < b`). -/
theorem sum_inv_Ioc_le {a b : ℝ} (ha : 0 < a) (hab : a < b) (X : ℕ) :
    ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => a < (k : ℝ) ∧ (k : ℝ) ≤ b), (1 : ℝ) / k ≤
      1 + Real.log (b / a) := by
  set A := ⌊a⌋₊
  set Bn := ⌊b⌋₊
  have hb : 0 < b := lt_trans ha hab
  have hsub : (Icc 1 X).filter (fun k : ℕ => a < (k : ℝ) ∧ (k : ℝ) ≤ b) ⊆ Ioc A Bn := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_Ioc]
    exact ⟨(Nat.floor_lt ha.le).2 hk.2.1, Nat.le_floor hk.2.2⟩
  have hnn : ∀ k ∈ Ioc A Bn, (0 : ℝ) ≤ 1 / k := fun _ _ => by positivity
  have h1 : ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => a < (k : ℝ) ∧ (k : ℝ) ≤ b), (1 : ℝ) / k ≤
      ∑ k ∈ Ioc A Bn, (1 : ℝ) / k := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => hnn k hk)
  rw [← Finset.sum_filter_add_sum_filter_not (Ioc A Bn) (fun k => k = A + 1)] at h1
  -- the term k = A + 1
  have hfirst : ∑ k ∈ (Ioc A Bn).filter (fun k : ℕ => k = A + 1), (1 : ℝ) / k ≤ 1 := by
    have hs : (Ioc A Bn).filter (fun k : ℕ => k = A + 1) ⊆ {A + 1} := by
      intro k hk; rw [Finset.mem_filter] at hk; rw [Finset.mem_singleton]; exact hk.2
    calc ∑ k ∈ (Ioc A Bn).filter (fun k : ℕ => k = A + 1), (1 : ℝ) / k ≤ ∑ k ∈ ({A + 1} : Finset ℕ), (1 : ℝ) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ = 1 / ((A : ℝ) + 1) := by simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (0 : ℝ) ≤ A := Nat.cast_nonneg _
          linarith
  -- the other terms: telescoping with `log`
  set K' := max (A + 1) Bn
  have hsub2 : (Ioc A Bn).filter (fun k : ℕ => ¬ k = A + 1) ⊆ Ioc (A + 1) K' := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Ioc] at hk
    rw [Finset.mem_Ioc]
    exact ⟨by omega, le_trans hk.1.2 (le_max_right _ _)⟩
  set u : ℕ → ℝ := fun m => -Real.log m
  have hterm : ∀ k ∈ Ioc (A + 1) K', (1 : ℝ) / k ≤ u (k - 1) - u k := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    simp only [u]
    rw [cast_pred_real (by omega : 1 ≤ k)]
    have hl := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) - 1) / k by
      apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith)] at hl
    have : ((k : ℝ) - 1) / k - 1 = -(1 / k) := by field_simp; ring
    linarith
  have hnn2 : ∀ k ∈ Ioc (A + 1) K', (0 : ℝ) ≤ u (k - 1) - u k := by
    intro k hk
    have := hterm k hk
    have : (0 : ℝ) ≤ 1 / k := by positivity
    linarith
  have hsecond : ∑ k ∈ (Ioc A Bn).filter (fun k : ℕ => ¬ k = A + 1), (1 : ℝ) / k ≤ Real.log (b / a) := by
    calc ∑ k ∈ (Ioc A Bn).filter (fun k : ℕ => ¬ k = A + 1), (1 : ℝ) / k
        ≤ ∑ k ∈ Ioc (A + 1) K', (1 : ℝ) / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
      _ ≤ ∑ k ∈ Ioc (A + 1) K', (u (k - 1) - u k) := Finset.sum_le_sum hterm
      _ = u (A + 1) - u K' := sum_Ioc_telescope u K' (le_max_left _ _)
      _ ≤ Real.log (b / a) := by
          simp only [u]
          have hA1 : a < (A : ℝ) + 1 := Nat.lt_floor_add_one a
          have hlogA : Real.log a ≤ Real.log ((A : ℝ) + 1) := Real.log_le_log ha hA1.le
          rw [Real.log_div hb.ne' ha.ne']
          have hlogab : Real.log a ≤ Real.log b := Real.log_le_log ha hab.le
          rcases le_total Bn (A + 1) with hle | hle
          · have : K' = A + 1 := max_eq_left hle
            rw [this]; push_cast; linarith
          · have : K' = Bn := max_eq_right hle
            rw [this]
            have hBn1 : 1 ≤ Bn := le_trans (by omega) hle
            have hBnpos : (0 : ℝ) < Bn := by exact_mod_cast hBn1
            have hlogB : Real.log Bn ≤ Real.log b := Real.log_le_log hBnpos (Nat.floor_le hb.le)
            push_cast
            linarith
  linarith

/-- A range sum of a nonnegative `f` with `f 0 = 0` is at most the sum over `1 ≤ k ≤ n`. -/
theorem sum_range_le_Icc (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) (h0 : f 0 = 0) (n : ℕ) :
    ∑ k ∈ range n, f k ≤ ∑ k ∈ Icc 1 n, f k := by
  calc ∑ k ∈ range n, f k ≤ ∑ k ∈ insert 0 (Icc 1 n), f k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_insert, Finset.mem_Icc]
          omega
        · intro k _ _; exact hf k
    _ = f 0 + ∑ k ∈ Icc 1 n, f k := Finset.sum_insert (by simp)
    _ = ∑ k ∈ Icc 1 n, f k := by rw [h0, zero_add]

/-! ## Multiples -/

/-- The sum over the multiples `q = d k ≤ X` of `d`. -/
theorem sum_filter_dvd_eq (X : ℕ) {d : ℕ} (hd : 1 ≤ d) (w : ℕ → ℝ) :
    ∑ q ∈ (Icc 1 X).filter (fun q => d ∣ q), w q =
      ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => d * k ≤ X), w (d * k) := by
  have himg : (Icc 1 X).filter (fun q => d ∣ q) = ((Icc 1 X).filter (fun k : ℕ => d * k ≤ X)).image (fun k => d * k) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hq1, hqX⟩, k, rfl⟩
      refine ⟨k, ⟨⟨?_, ?_⟩, hqX⟩, rfl⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hq1
        · exact h
      · calc k ≤ d * k := Nat.le_mul_of_pos_left k hd
          _ ≤ X := hqX
    · rintro ⟨k, ⟨⟨hk1, _⟩, hkX⟩, rfl⟩
      exact ⟨⟨Nat.mul_pos hd hk1, hkX⟩, dvd_mul_right d k⟩
  rw [himg, Finset.sum_image]
  intro k₁ _ k₂ _ h
  exact Nat.eq_of_mul_eq_mul_left hd h

theorem card_filter_dvd_le (X : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ q ∈ (Icc 1 X).filter (fun q => d ∣ q), (1 : ℝ) ≤ (X : ℝ) / d := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hIcc : Icc 1 X = Ioc 0 X := by ext q; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hIcc, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le

theorem sum_filter_dvd_inv_le (X : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∑ q ∈ (Icc 1 X).filter (fun q => d ∣ q), (1 : ℝ) / q ≤ (1 + Real.log X) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_filter_dvd_eq X hd]
  calc ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => d * k ≤ X), (1 : ℝ) / ((d * k : ℕ) : ℝ)
      ≤ ∑ k ∈ Icc 1 X, (1 : ℝ) / ((d * k : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = (1 / (d : ℝ)) * ∑ k ∈ Icc 1 X, (1 : ℝ) / k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        push_cast
        rw [one_div_mul_one_div]
    _ ≤ (1 / (d : ℝ)) * (1 + Real.log X) :=
        mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log X) (by positivity)
    _ = (1 + Real.log X) / d := by ring

theorem sum_filter_dvd_tail_le (X : ℕ) {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 0 < y) :
    ∑ q ∈ (Icc 1 X).filter (fun q => d ∣ q), (if y < (q : ℝ) then (1 : ℝ) / (q : ℝ) ^ 2 else 0) ≤
      (2 / y) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_filter_dvd_eq X hd]
  calc ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => d * k ≤ X),
        (if y < ((d * k : ℕ) : ℝ) then (1 : ℝ) / ((d * k : ℕ) : ℝ) ^ 2 else 0)
      ≤ ∑ k ∈ Icc 1 X, (if y < ((d * k : ℕ) : ℝ) then (1 : ℝ) / ((d * k : ℕ) : ℝ) ^ 2 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by split_ifs <;> positivity)
    _ = (1 / (d : ℝ) ^ 2) * ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => y / d < (k : ℝ)), (1 : ℝ) / (k : ℝ) ^ 2 := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have hiff : y < ((d * k : ℕ) : ℝ) ↔ y / d < (k : ℝ) := by
          push_cast; rw [div_lt_iff₀ hd', mul_comm]
        by_cases h : y / d < (k : ℝ)
        · rw [if_pos (hiff.2 h), if_pos h]; push_cast; field_simp
        · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h, mul_zero]
    _ ≤ (1 / (d : ℝ) ^ 2) * (2 / (y / d)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le (div_pos hy hd') X) (by positivity)
    _ = (2 / y) / d := by field_simp

theorem sum_filter_dvd_Ioc_le (X : ℕ) {d : ℕ} (hd : 1 ≤ d) {y z : ℝ} (hy : 0 < y) (hyz : y < z)
    (hXz : (X : ℝ) ≤ z) :
    ∑ q ∈ (Icc 1 X).filter (fun q => d ∣ q), (if y < (q : ℝ) then (1 : ℝ) / q else 0) ≤
      (1 + Real.log (z / y)) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [sum_filter_dvd_eq X hd]
  calc ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => d * k ≤ X), (if y < ((d * k : ℕ) : ℝ) then (1 : ℝ) / ((d * k : ℕ) : ℝ) else 0)
      ≤ ∑ k ∈ Icc 1 X, (if y / d < (k : ℝ) ∧ (k : ℝ) ≤ z / d then (1 / (d : ℝ)) * (1 / (k : ℝ)) else 0) := by
        calc _ ≤ ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => d * k ≤ X),
                (if y / d < (k : ℝ) ∧ (k : ℝ) ≤ z / d then (1 / (d : ℝ)) * (1 / (k : ℝ)) else 0) := by
              apply Finset.sum_le_sum
              intro k hk
              rw [Finset.mem_filter] at hk
              have hdk : ((d * k : ℕ) : ℝ) ≤ X := by exact_mod_cast hk.2
              by_cases h : y < ((d * k : ℕ) : ℝ)
              · have h1 : y / d < (k : ℝ) := by
                  rw [div_lt_iff₀ hd']; push_cast at h; linarith
                have h2 : (k : ℝ) ≤ z / d := by
                  rw [le_div_iff₀ hd']; push_cast at hdk; linarith
                rw [if_pos h, if_pos ⟨h1, h2⟩]
                push_cast; rw [one_div_mul_one_div]
              · rw [if_neg h]; split_ifs <;> positivity
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by split_ifs <;> positivity)
    _ = (1 / (d : ℝ)) * ∑ k ∈ (Icc 1 X).filter (fun k : ℕ => y / d < (k : ℝ) ∧ (k : ℝ) ≤ z / d), (1 : ℝ) / k := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs <;> simp
    _ ≤ (1 / (d : ℝ)) * (1 + Real.log ((z / d) / (y / d))) :=
        mul_le_mul_of_nonneg_left
          (sum_inv_Ioc_le (div_pos hy hd') (div_lt_div_of_pos_right hyz hd') X) (by positivity)
    _ = (1 + Real.log (z / y)) / d := by
        rw [div_div_div_cancel_right₀ hd'.ne']
        ring

/-! ## Expansion over sets of primes -/

/-- **Exchange identity**: `Σ_{q≤X} w(q) ∏_{p∣q}(1 + h(p)) = Σ_{S ⊆ {p ≤ X}} (∏_{p∈S} h(p)) Σ_{q≤X, S ⊆ {p∣q}} w(q)`. -/
theorem expand_sum_eq (X : ℕ) (w : ℕ → ℝ) (h : ℕ → ℝ) :
    ∑ q ∈ Icc 1 X, w q * ∏ p ∈ q.primeFactors, (1 + h p) =
      ∑ S ∈ (Nat.primesBelow (X + 1)).powerset,
        (∏ p ∈ S, h p) * ∑ q ∈ (Icc 1 X).filter (fun q => S ⊆ q.primeFactors), w q := by
  set T := (Nat.primesBelow (X + 1)).powerset
  simp_rw [Finset.prod_one_add, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := T) (s' := fun S => (Icc 1 X).filter (fun q => S ⊆ q.primeFactors))]
  · refine Finset.sum_congr rfl (fun S _ => ?_)
    exact Finset.sum_congr rfl (fun q _ => mul_comm _ _)
  · intro q S
    simp only [Finset.mem_filter, Finset.mem_powerset, T, Finset.mem_Icc]
    constructor
    · rintro ⟨hq, hS⟩
      refine ⟨⟨hq, hS⟩, fun p hp => ?_⟩
      have hpq := hS hp
      rw [Nat.mem_primeFactors] at hpq
      exact Nat.mem_primesBelow.2 ⟨by have := Nat.le_of_dvd (by omega) hpq.2.1; omega, hpq.1⟩
    · rintro ⟨⟨hq, hS⟩, _⟩
      exact ⟨hq, hS⟩

/-- **Expansion lemma** (A4(b),(d) proof): with `w ≥ 0` and `h ≥ 0` on primes, if the sum of `w` over the multiples
of every `d ≥ 1` is at most `K/d`, then `Σ_{q≤X} w(q) ∏_{p∣q}(1 + h(p)) ≤ K ∏_{p≤X}(1 + h(p)/p)`. -/
theorem expand_sum_le (X : ℕ) (w : ℕ → ℝ) (hw : ∀ q, 0 ≤ w q) {h : ℕ → ℝ} (hh : ∀ p, p.Prime → 0 ≤ h p)
    {K : ℝ} (hB : ∀ d, 1 ≤ d → ∑ q ∈ (Icc 1 X).filter (fun q => d ∣ q), w q ≤ K / d) :
    ∑ q ∈ Icc 1 X, w q * ∏ p ∈ q.primeFactors, (1 + h p) ≤
      K * ∏ p ∈ Nat.primesBelow (X + 1), (1 + h p / p) := by
  set T := (Nat.primesBelow (X + 1)).powerset
  rw [expand_sum_eq]
  have hTprime : ∀ S ∈ T, ∀ p ∈ S, p.Prime := by
    intro S hS p hp
    rw [Finset.mem_powerset] at hS
    exact (Nat.mem_primesBelow.1 (hS hp)).2
  have hstep : ∀ S ∈ T, (∏ p ∈ S, h p) * ∑ q ∈ (Icc 1 X).filter (fun q => S ⊆ q.primeFactors), w q ≤
      K * ∏ p ∈ S, (h p / p) := by
    intro S hS
    have hpr := hTprime S hS
    set d := ∏ p ∈ S, p with hd
    have hd1 : 1 ≤ d := Finset.prod_pos (fun p hp => (hpr p hp).pos)
    have hsub : (Icc 1 X).filter (fun q => S ⊆ q.primeFactors) ⊆ (Icc 1 X).filter (fun q => d ∣ q) := by
      intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨hq.1, ?_⟩
      exact Finset.prod_primes_dvd q (fun p hp => (hpr p hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hq.2 hp))
    have hsum : ∑ q ∈ (Icc 1 X).filter (fun q => S ⊆ q.primeFactors), w q ≤ K / d :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hw q)).trans (hB d hd1)
    have hh0 : 0 ≤ ∏ p ∈ S, h p := Finset.prod_nonneg (fun p hp => hh p (hpr p hp))
    calc (∏ p ∈ S, h p) * ∑ q ∈ (Icc 1 X).filter (fun q => S ⊆ q.primeFactors), w q
        ≤ (∏ p ∈ S, h p) * (K / d) := mul_le_mul_of_nonneg_left hsum hh0
      _ = K * ∏ p ∈ S, (h p / p) := by
        rw [Finset.prod_div_distrib, hd, Nat.cast_prod]
        ring
  calc ∑ S ∈ T, (∏ p ∈ S, h p) * ∑ q ∈ (Icc 1 X).filter (fun q => S ⊆ q.primeFactors), w q
      ≤ ∑ S ∈ T, K * ∏ p ∈ S, (h p / p) := Finset.sum_le_sum hstep
    _ = K * ∏ p ∈ Nat.primesBelow (X + 1), (1 + h p / p) := by
        rw [← Finset.mul_sum, Finset.prod_one_add]

/-- **Squarefree sums** (A4(c) proof): `Σ_{q≤X} μ²(q) ∏_{p∣q} h(p) ≤ ∏_{p≤X}(1 + h(p))` for `h ≥ 0` on primes. -/
theorem sqf_sum_le (X : ℕ) {h : ℕ → ℝ} (hh : ∀ p, p.Prime → 0 ≤ h p) :
    ∑ q ∈ Icc 1 X, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, h p ≤
      ∏ p ∈ Nat.primesBelow (X + 1), (1 + h p) := by
  have hmu : ∀ q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = if Squarefree q then 1 else 0 := by
    intro q
    split_ifs with hq
    · exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]; simp
  simp_rw [hmu, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have hinj : Set.InjOn Nat.primeFactors ((Icc 1 X).filter Squarefree : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    rw [← Nat.prod_primeFactors_of_squarefree ha.2, ← Nat.prod_primeFactors_of_squarefree hb.2, hab]
  rw [← Finset.sum_image (f := fun S => ∏ p ∈ S, h p) hinj, Finset.prod_one_add]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨q, hq, rfl⟩ := hS
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    rw [Finset.mem_powerset]
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    exact Nat.mem_primesBelow.2 ⟨by have := Nat.le_of_dvd (by omega) hp.2.1; omega, hp.1⟩
  · intro S hS _
    rw [Finset.mem_powerset] at hS
    exact Finset.prod_nonneg (fun p hp => hh p (Nat.mem_primesBelow.1 (hS hp)).2)

/-! ## Arithmetic identities for `φ` -/

lemma one_le_of_mem_primeFactors {q p : ℕ} (hp : p ∈ q.primeFactors) : 1 ≤ p :=
  (Nat.prime_of_mem_primeFactors hp).one_lt.le

/-- `φ(q) ∏_{p∣q} p = q ∏_{p∣q} (p−1)` in `ℝ`. -/
theorem totient_mul_prod_real (q : ℕ) :
    (Nat.totient q : ℝ) * ∏ p ∈ q.primeFactors, (p : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors q)
  simp only [Nat.cast_mul, Nat.cast_prod] at h
  rw [h]
  congr 1
  exact Finset.prod_congr rfl (fun p hp => cast_pred_real (one_le_of_mem_primeFactors hp))

/-- `q/φ(q) = ∏_{p∣q} (1 + 1/(p−1))` for `q ≥ 1`. -/
theorem q_div_totient_eq {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
  have hφ : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (by omega)).ne'
  have hp1 : ∀ p ∈ q.primeFactors, (p : ℝ) - 1 ≠ 0 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith
  have hP1 : ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) ≠ 0 := Finset.prod_ne_zero_iff.2 hp1
  have hfac : ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) =
      (∏ p ∈ q.primeFactors, (p : ℝ)) / ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := hp1 p hp
    field_simp
    ring
  rw [hfac, div_eq_div_iff hφ hP1]
  have := totient_mul_prod_real q
  linarith

/-- For squarefree `q`, `φ(q) = ∏_{p∣q} (p−1)`. -/
theorem totient_eq_prod_of_squarefree {q : ℕ} (hq : Squarefree q) :
    (Nat.totient q : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
  have h := totient_mul_prod_real q
  have hq0 : q ≠ 0 := hq.ne_zero
  have hprod : ∏ p ∈ q.primeFactors, (p : ℝ) = q := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
  rw [hprod] at h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
  have := mul_right_cancel₀ hq' (h.trans (mul_comm _ _))
  exact this

/-! ## Lemma A4(b) and L8(b) -/

/-- **Lemma A4(b)**, first inequality: `Σ_{q≤x} μ²(q)/φ(q) ≤ Σ_{q≤x} 1/φ(q)`. -/
theorem A4b_mu_le_inv (x : ℝ) :
    ∑ q ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ≤
      ∑ q ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (Nat.totient q : ℝ) := by
  apply Finset.sum_le_sum
  intro q _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h1 : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ), sq_abs ((ArithmeticFunction.moebius q : ℤ) : ℝ)]

theorem x8b_eq_div (p : ℕ) (hp : p.Prime) : 1 / ((p : ℝ) - 1) / p = x8b p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold x8b
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  field_simp

theorem prod_primesBelow_8b (X : ℕ) :
    ∏ p ∈ Nat.primesBelow (X + 1), (1 + 1 / ((p : ℝ) - 1) / p) =
      ∏ p ∈ Nat.primesBelow (X + 1), (1 + x8b p) :=
  Finset.prod_congr rfl (fun p hp => by rw [x8b_eq_div p (Nat.mem_primesBelow.1 hp).2])

theorem inv_pred_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ 1 / ((p : ℝ) - 1) := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply div_nonneg zero_le_one; linarith

/-- **Lemma A4(b)**, second inequality (= L8(d)): `Σ_{q≤x} 1/φ(q) ≤ c_{8b}(1 + log x)` for `x ≥ 1`. -/
theorem A4b_inv_totient {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (Nat.totient q : ℝ) ≤ c8b * (1 + Real.log x) := by
  set X := ⌊x⌋₊
  have hX1 : 1 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlog : Real.log X ≤ Real.log x := Real.log_le_log (by exact_mod_cast hX1) hXx
  have hrw : ∑ q ∈ Icc 1 X, (1 : ℝ) / (Nat.totient q : ℝ) =
      ∑ q ∈ Icc 1 X, (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    rw [← q_div_totient_eq hq1]
    have : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    field_simp
  rw [hrw]
  have h := expand_sum_le X (fun q => 1 / (q : ℝ)) (fun q => by positivity) inv_pred_nonneg
    (K := 1 + Real.log X) (fun d hd => sum_filter_dvd_inv_le X hd)
  rw [prod_primesBelow_8b] at h
  have hK : 0 ≤ 1 + Real.log X := by
    have : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hX1)
    linarith
  calc _ ≤ (1 + Real.log X) * ∏ p ∈ Nat.primesBelow (X + 1), (1 + x8b p) := h
    _ ≤ (1 + Real.log X) * c8b := mul_le_mul_of_nonneg_left (partial_le_c8b _) hK
    _ ≤ (1 + Real.log x) * c8b := mul_le_mul_of_nonneg_right (by linarith) (by linarith [one_le_c8b])
    _ = c8b * (1 + Real.log x) := mul_comm _ _

/-- **Lemma A4(b)**, third inequality (= L8(b)): `Σ_{q≤x} μ²(q) q/φ(q) ≤ c_{8b} x` for `x ≥ 0`. -/
theorem A4b_q_div_totient {x : ℝ} (hx : 0 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((q : ℝ) / (Nat.totient q : ℝ)) ≤
      c8b * x := by
  set X := ⌊x⌋₊
  have hXx : (X : ℝ) ≤ x := Nat.floor_le hx
  have hle : ∑ q ∈ Icc 1 X, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((q : ℝ) / (Nat.totient q : ℝ)) ≤
      ∑ q ∈ Icc 1 X, (1 : ℝ) * ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    rw [one_mul, ← q_div_totient_eq hq1]
    have h1 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
      have : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ),
        sq_abs ((ArithmeticFunction.moebius q : ℤ) : ℝ)]
    have h0 : 0 ≤ (q : ℝ) / (Nat.totient q : ℝ) := by positivity
    nlinarith
  have h := expand_sum_le X (fun _ => (1 : ℝ)) (fun _ => zero_le_one) inv_pred_nonneg
    (K := (X : ℝ)) (fun d hd => card_filter_dvd_le X hd)
  rw [prod_primesBelow_8b] at h
  calc _ ≤ _ := hle
    _ ≤ (X : ℝ) * ∏ p ∈ Nat.primesBelow (X + 1), (1 + x8b p) := h
    _ ≤ (X : ℝ) * c8b := mul_le_mul_of_nonneg_left (partial_le_c8b _) (Nat.cast_nonneg _)
    _ ≤ x * c8b := mul_le_mul_of_nonneg_right hXx (by linarith [one_le_c8b])
    _ = c8b * x := mul_comm _ _

/-! ## Lemma A4(c) -/

/-- For every `q`, `μ²(q)/(φ(q)√q) = μ²(q) ∏_{p∣q} 1/((p−1)√p)`. -/
theorem mu_sq_div_totient_sqrt (q : ℕ) :
    ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((Nat.totient q : ℝ) * Real.sqrt q) =
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, xhalf p := by
  by_cases hq : Squarefree q
  · have hm : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
    rw [hm, one_mul, totient_eq_prod_of_squarefree hq]
    have hsq : Real.sqrt q = ∏ p ∈ q.primeFactors, Real.sqrt p := by
      rw [← Real.sqrt_prod _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hq]
    rw [hsq, ← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
    unfold xhalf
    simp only [one_div]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]; simp

/-- **Lemma A4(c)**, partial sums: `Σ_{q≤X} μ²(q)/(φ(q)√q) ≤ c_{1/2}`. -/
theorem A4c_partial (X : ℕ) :
    ∑ q ∈ Icc 1 X, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((Nat.totient q : ℝ) * Real.sqrt q) ≤
      chalf := by
  simp_rw [mu_sq_div_totient_sqrt]
  exact (sqf_sum_le X xhalf_nonneg).trans (partial_le_chalf _)

theorem A4c_term_nonneg (q : ℕ) :
    0 ≤ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((Nat.totient q : ℝ) * Real.sqrt q) := by positivity

theorem A4c_range (n : ℕ) :
    ∑ q ∈ range n, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((Nat.totient q : ℝ) * Real.sqrt q) ≤
      chalf := by
  exact le_trans (sum_range_le_Icc _ A4c_term_nonneg (by simp) n) (A4c_partial n)

/-- **Lemma A4(c)**: the series `Σ_{q≥1} μ²(q)/(φ(q)√q)` converges. -/
theorem A4c_summable :
    Summable (fun q : ℕ => ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((Nat.totient q : ℝ) * Real.sqrt q)) :=
  summable_of_sum_range_le A4c_term_nonneg A4c_range

/-- **Lemma A4(c)**: `Σ_{q≥1} μ²(q)/(φ(q)√q) ≤ c_{1/2}`. -/
theorem A4c_tsum :
    ∑' q : ℕ, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((Nat.totient q : ℝ) * Real.sqrt q) ≤ chalf :=
  Real.tsum_le_of_sum_range_le A4c_term_nonneg A4c_range

/-! ## Lemma A4(d) -/

/-- `h(p) = (1 + 1/(p−1))² − 1 = (2p−1)/(p−1)²`. -/
noncomputable def hT (p : ℕ) : ℝ := (1 + 1 / ((p : ℝ) - 1)) ^ 2 - 1

theorem hT_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ hT p := by
  unfold hT
  have := inv_pred_nonneg p hp
  nlinarith

theorem hT_div (p : ℕ) (hp : p.Prime) : hT p / p = xT p := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold hT xT
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem prod_primesBelow_T (X : ℕ) :
    ∏ p ∈ Nat.primesBelow (X + 1), (1 + hT p / p) = ∏ p ∈ Nat.primesBelow (X + 1), (1 + xT p) :=
  Finset.prod_congr rfl (fun p hp => by rw [hT_div p (Nat.mem_primesBelow.1 hp).2])

/-- `(q/φ(q))² = ∏_{p∣q}(1 + h(p))` for `q ≥ 1`. -/
theorem q_div_totient_sq {q : ℕ} (hq : 1 ≤ q) :
    ((q : ℝ) / (Nat.totient q : ℝ)) ^ 2 = ∏ p ∈ q.primeFactors, (1 + hT p) := by
  rw [q_div_totient_eq hq, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  unfold hT; ring

theorem mu_sq_le_one (q : ℕ) : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 ≤ 1 := by
  have : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  nlinarith [abs_nonneg ((ArithmeticFunction.moebius q : ℤ) : ℝ), sq_abs ((ArithmeticFunction.moebius q : ℤ) : ℝ)]

/-- **Lemma A4(d)**, tail: for `y > 0`, `Σ_{y<m≤K} μ²(m)/φ(m)² ≤ 2c_T/y` (every `K`). -/
theorem A4d_tail {y : ℝ} (hy : 0 < y) (K : ℕ) :
    ∑ m ∈ (Icc 1 K).filter (fun m : ℕ => y < (m : ℝ)),
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 ≤ 2 * cT / y := by
  have hle : ∑ m ∈ (Icc 1 K).filter (fun m : ℕ => y < (m : ℝ)),
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 ≤
      ∑ m ∈ Icc 1 K, (if y < (m : ℝ) then (1 : ℝ) / (m : ℝ) ^ 2 else 0) * ∏ p ∈ m.primeFactors, (1 + hT p) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    split_ifs with h
    · rw [← q_div_totient_sq hm1, div_pow]
      have e : (1 : ℝ) / (m : ℝ) ^ 2 * ((m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) =
          1 / (Nat.totient m : ℝ) ^ 2 := by field_simp
      rw [e, div_eq_mul_one_div (((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2)]
      have := mu_sq_le_one m
      have h0 : 0 ≤ 1 / (Nat.totient m : ℝ) ^ 2 := by positivity
      nlinarith
    · simp
  have h := expand_sum_le K (fun m => if y < (m : ℝ) then (1 : ℝ) / (m : ℝ) ^ 2 else 0)
    (fun m => by split_ifs <;> positivity) hT_nonneg (K := 2 / y) (fun d hd => sum_filter_dvd_tail_le K hd hy)
  rw [prod_primesBelow_T] at h
  calc _ ≤ _ := hle
    _ ≤ (2 / y) * ∏ p ∈ Nat.primesBelow (K + 1), (1 + xT p) := h
    _ ≤ (2 / y) * cT := mul_le_mul_of_nonneg_left (partial_le_cT _) (by positivity)
    _ = 2 * cT / y := by ring

/-- **Lemma A4(d)**, tail, series form: `Σ_{m>y} μ²(m)/φ(m)² ≤ 2c_T/y` (`y > 0`; the series converges). -/
theorem A4d_tail_tsum {y : ℝ} (hy : 0 < y) :
    Summable (fun m : ℕ => if y < (m : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 else 0) ∧
    ∑' m : ℕ, (if y < (m : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 else 0) ≤ 2 * cT / y := by
  have hnn : ∀ m : ℕ, 0 ≤ (if y < (m : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 else 0) :=
    fun m => by split_ifs <;> positivity
  have hr : ∀ n, ∑ m ∈ range n, (if y < (m : ℝ) then
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 else 0) ≤ 2 * cT / y := by
    intro n
    refine le_trans (sum_range_le_Icc _ hnn (by simp) n) ?_
    rw [← Finset.sum_filter]
    exact A4d_tail hy n
  exact ⟨summable_of_sum_range_le hnn hr, Real.tsum_le_of_sum_range_le hnn hr⟩

/-- **Lemma A4(d)**, second bound: `Σ_{m≤M} μ²(m) m²/φ(m)² ≤ c_T M` for `M ≥ 0`. -/
theorem A4d_sq {M : ℝ} (hM : 0 ≤ M) :
    ∑ m ∈ Icc 1 ⌊M⌋₊, ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) ≤
      cT * M := by
  set X := ⌊M⌋₊
  have hXM : (X : ℝ) ≤ M := Nat.floor_le hM
  have hle : ∑ m ∈ Icc 1 X, ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) ≤
      ∑ m ∈ Icc 1 X, (1 : ℝ) * ∏ p ∈ m.primeFactors, (1 + hT p) := by
    apply Finset.sum_le_sum
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    rw [one_mul, ← q_div_totient_sq hm1, div_pow]
    have := mu_sq_le_one m
    have h0 : 0 ≤ (m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 := by positivity
    nlinarith
  have h := expand_sum_le X (fun _ => (1 : ℝ)) (fun _ => zero_le_one) hT_nonneg
    (K := (X : ℝ)) (fun d hd => card_filter_dvd_le X hd)
  rw [prod_primesBelow_T] at h
  calc _ ≤ _ := hle
    _ ≤ (X : ℝ) * ∏ p ∈ Nat.primesBelow (X + 1), (1 + xT p) := h
    _ ≤ (X : ℝ) * cT := mul_le_mul_of_nonneg_left (partial_le_cT _) (Nat.cast_nonneg _)
    _ ≤ M * cT := mul_le_mul_of_nonneg_right hXM (by linarith [one_le_cT])
    _ = cT * M := mul_comm _ _

/-- **Lemma A4(d)**, third bound: for `0 < y < z`, `Σ_{y<m≤z} μ²(m) m/φ(m)² ≤ c_T(log(z/y) + 1)`. -/
theorem A4d_log {y z : ℝ} (hy : 0 < y) (hyz : y < z) :
    ∑ m ∈ (Icc 1 ⌊z⌋₊).filter (fun m : ℕ => y < (m : ℝ)),
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ) ^ 2) ≤
      cT * (Real.log (z / y) + 1) := by
  set X := ⌊z⌋₊
  have hz : 0 < z := lt_trans hy hyz
  have hXz : (X : ℝ) ≤ z := Nat.floor_le hz.le
  have hle : ∑ m ∈ (Icc 1 X).filter (fun m : ℕ => y < (m : ℝ)),
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ) ^ 2) ≤
      ∑ m ∈ Icc 1 X, (if y < (m : ℝ) then (1 : ℝ) / m else 0) * ∏ p ∈ m.primeFactors, (1 + hT p) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.1 hm).1
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    split_ifs with h
    · rw [← q_div_totient_sq hm1, div_pow]
      have e : (1 : ℝ) / m * ((m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) = (m : ℝ) / (Nat.totient m : ℝ) ^ 2 := by
        field_simp
      rw [e]
      have := mu_sq_le_one m
      have h0 : 0 ≤ (m : ℝ) / (Nat.totient m : ℝ) ^ 2 := by positivity
      nlinarith
    · simp
  have h := expand_sum_le X (fun m => if y < (m : ℝ) then (1 : ℝ) / m else 0)
    (fun m => by split_ifs <;> positivity) hT_nonneg (K := 1 + Real.log (z / y))
    (fun d hd => sum_filter_dvd_Ioc_le X hd hy hyz hXz)
  rw [prod_primesBelow_T] at h
  have hK : 0 ≤ 1 + Real.log (z / y) := by
    have : 0 ≤ Real.log (z / y) := Real.log_nonneg (by rw [le_div_iff₀ hy]; linarith)
    linarith
  calc _ ≤ _ := hle
    _ ≤ (1 + Real.log (z / y)) * ∏ p ∈ Nat.primesBelow (X + 1), (1 + xT p) := h
    _ ≤ (1 + Real.log (z / y)) * cT := mul_le_mul_of_nonneg_left (partial_le_cT _) hK
    _ = cT * (Real.log (z / y) + 1) := by ring

/-! ## Certificate forms (constants of `Cert/EstarDefs.lean`) -/

theorem A4b_inv_totient_cert {x : ℝ} (hx : 1 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x⌋₊, (1 : ℝ) / (Nat.totient q : ℝ) ≤ Cert.c8bP 10000 * (1 + Real.log x) := by
  have h0 : 0 ≤ 1 + Real.log x := by have := Real.log_nonneg hx; linarith
  exact (A4b_inv_totient hx).trans (mul_le_mul_of_nonneg_right c8b_le_cert h0)

theorem A4b_q_div_totient_cert {x : ℝ} (hx : 0 ≤ x) :
    ∑ q ∈ Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((q : ℝ) / (Nat.totient q : ℝ)) ≤
      Cert.c8bP 10000 * x :=
  (A4b_q_div_totient hx).trans (mul_le_mul_of_nonneg_right c8b_le_cert hx)

theorem A4c_tsum_cert :
    ∑' q : ℕ, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / ((Nat.totient q : ℝ) * Real.sqrt q) ≤
      Cert.chalfP 10000 :=
  A4c_tsum.trans chalf_le_cert

theorem A4d_tail_cert {y : ℝ} (hy : 0 < y) :
    ∑' m : ℕ, (if y < (m : ℝ) then
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 else 0) ≤
      2 * Cert.cTP 10000 / y := by
  refine (A4d_tail_tsum hy).2.trans ?_
  apply div_le_div_of_nonneg_right _ hy.le
  linarith [cT_le_cert]

theorem A4d_sq_cert {M : ℝ} (hM : 0 ≤ M) :
    ∑ m ∈ Icc 1 ⌊M⌋₊, ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) ≤
      Cert.cTP 10000 * M :=
  (A4d_sq hM).trans (mul_le_mul_of_nonneg_right cT_le_cert hM)

theorem A4d_log_cert {y z : ℝ} (hy : 0 < y) (hyz : y < z) :
    ∑ m ∈ (Icc 1 ⌊z⌋₊).filter (fun m : ℕ => y < (m : ℝ)),
        ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ) ^ 2) ≤
      Cert.cTP 10000 * (Real.log (z / y) + 1) := by
  have h0 : 0 ≤ Real.log (z / y) + 1 := by
    have : 0 ≤ Real.log (z / y) := Real.log_nonneg (by rw [le_div_iff₀ hy]; linarith)
    linarith
  exact (A4d_log hy hyz).trans (mul_le_mul_of_nonneg_right cT_le_cert h0)

end Goldbach.Elementary
