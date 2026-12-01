import Mathlib
import Goldbach.Elementary.ArithSums

/-!
# Second moment of `ϱ` (Phase 5, Lean M6a, Z3): Lemma A5(1)

Paper: Lemma `lem:A5`(1) (`paper/sections/s8_variance.tex`; notes `lemmas_4c_part2.md` §1.5, "L12′"):
for `x ≥ 1`, `G(x) = Σ_{n≤x} ϱ(n)² ≤ c_g x (1 + log x)³`, where `ϱ(n) = ∏_{p∣n} (2p−1)/(p−1)`.

Proof as in the paper, written with sets of primes instead of divisors: `ϱ(n)² = ∏_{p∣n}(1 + k(p))`,
`k(p) = p(3p−2)/(p−1)² = p(κ_p/p + 3/p)` with `κ_p/p = (4p−3)/(p(p−1)²) = xg p`; the sum over `n ≤ x` of
`∏_{p∈S} k(p)` counts the multiples of `d_S ≤ x`; the split `S = A ⊔ V` (`k = κ + 3`, i.e. `k(d) = Σ_{e∣d} κ(e) τ₃(d/e)`)
gives `x · Σ_A κ(A)/d_A · Σ_{V, d_V ≤ x} 3^{|V|}/d_V`; the first factor is `≤ c_g`, the second is
`Σ_{f≤x squarefree} τ₃(f)/f ≤ (1 + log x)³` (`Sj_le`, by induction on the exponent, `(j+1)^{|V|} = Σ_{A⊆V} j^{|V∖A|}`).
-/

namespace Goldbach.Elementary

open Finset Real

/-- `ϱ(n) = ∏_{p∣n} (2p−1)/(p−1)` (paper, §8). -/
noncomputable def rho (n : ℕ) : ℝ := ∏ p ∈ n.primeFactors, (2 * (p : ℝ) - 1) / ((p : ℝ) - 1)

/-- `k(p) = ϱ(p)² − 1`. -/
noncomputable def kRho (p : ℕ) : ℝ := ((2 * (p : ℝ) - 1) / ((p : ℝ) - 1)) ^ 2 - 1

theorem rho_sq (n : ℕ) : rho n ^ 2 = ∏ p ∈ n.primeFactors, (1 + kRho p) := by
  unfold rho kRho
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun p _ => by ring)

theorem kRho_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ kRho p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold kRho
  have h1 : (1 : ℝ) ≤ (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith

/-- `k(p)/p = (4p−3)/(p(p−1)²) + 3/p`. -/
theorem kRho_eq (p : ℕ) (hp : p.Prime) : kRho p = (p : ℝ) * (xg p + 3 / p) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold kRho xg
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-! ## Two combinatorial lemmas on sets of primes -/

/-- Splitting `U = A ⊔ (U ∖ A)`: `Σ_{U⊆P} Σ_{A⊆U} F(A, U∖A) ≤ Σ_{A⊆P} Σ_{V⊆P} F(A, V)` for `F ≥ 0`. -/
theorem split_sum_le (P : Finset ℕ) (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ A V, 0 ≤ F A V) :
    ∑ U ∈ P.powerset, ∑ A ∈ U.powerset, F A (U \ A) ≤ ∑ A ∈ P.powerset, ∑ V ∈ P.powerset, F A V := by
  rw [Finset.sum_comm' (t' := P.powerset) (s' := fun A => P.powerset.filter (fun U => A ⊆ U))]
  · apply Finset.sum_le_sum
    intro A _
    have hinj : Set.InjOn (fun U => U \ A) ↑(P.powerset.filter (fun U => A ⊆ U)) := by
      intro U hU U' hU' h
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hU hU'
      simp only at h
      rw [← Finset.sdiff_union_of_subset hU.2, ← Finset.sdiff_union_of_subset hU'.2, h]
    calc ∑ U ∈ P.powerset.filter (fun U => A ⊆ U), F A (U \ A)
        = ∑ V ∈ (P.powerset.filter (fun U => A ⊆ U)).image (fun U => U \ A), F A V :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ V ∈ P.powerset, F A V := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro V hV
            rw [Finset.mem_image] at hV
            obtain ⟨U, hU, rfl⟩ := hV
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset.trans hU.1
          · intro V _ _; exact hF A V
  · intro U A
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · rintro ⟨hU, hA⟩; exact ⟨⟨hU, hA⟩, hA.trans hU⟩
    · rintro ⟨⟨hU, hA⟩, _⟩; exact ⟨hU, hA⟩

theorem one_le_prod_primes {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) : (1 : ℝ) ≤ ∏ p ∈ A, (p : ℝ) :=
  Finset.one_le_prod₀ (fun p hp => by exact_mod_cast (hA p hp).one_lt.le)

/-- `Σ_{A ⊆ P, d_A ≤ Y} 1/d_A ≤ 1 + log Y` for a set `P` of primes and `Y ≥ 1` (`A ↦ d_A` is injective). -/
theorem sum_inv_prod_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {Y : ℝ} (hY : 1 ≤ Y) :
    ∑ A ∈ P.powerset, (if ∏ p ∈ A, (p : ℝ) ≤ Y then ∏ p ∈ A, (1 : ℝ) / p else 0) ≤ 1 + Real.log Y := by
  rw [← Finset.sum_filter]
  set F := P.powerset.filter (fun A : Finset ℕ => ∏ p ∈ A, (p : ℝ) ≤ Y)
  have hpr : ∀ A ∈ F, ∀ p ∈ A, p.Prime := fun A hA p hp =>
    hP p ((Finset.mem_powerset.1 (Finset.mem_filter.1 hA).1) hp)
  have hinj : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) ↑F := by
    intro A hA B hB h
    simp only at h
    rw [← Nat.primeFactors_prod (hpr A hA), ← Nat.primeFactors_prod (hpr B hB), h]
  have heq : ∑ A ∈ F, ∏ p ∈ A, (1 : ℝ) / p = ∑ k ∈ F.image (fun A => ∏ p ∈ A, p), (1 : ℝ) / k := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  rw [heq]
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  calc ∑ k ∈ F.image (fun A => ∏ p ∈ A, p), (1 : ℝ) / k ≤ ∑ k ∈ Icc 1 ⌊Y⌋₊, (1 : ℝ) / k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Finset.mem_image] at hk
          obtain ⟨A, hA, rfl⟩ := hk
          have hle := (Finset.mem_filter.1 hA).2
          rw [Finset.mem_Icc]
          constructor
          · exact Finset.prod_pos (fun p hp => (hpr A hA p hp).pos)
          · apply Nat.le_floor; push_cast; exact hle
        · intro _ _ _; positivity
    _ ≤ 1 + Real.log ⌊Y⌋₊ := sum_inv_le_one_add_log _
    _ ≤ 1 + Real.log Y := by
        have h1 : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hY)
        linarith [Real.log_le_log (by linarith) (Nat.floor_le hY0)]

/-- `Σ_{V ⊆ P, d_V ≤ Y} j^{|V|}/d_V ≤ (1 + log Y)^j` (`Y ≥ 1`); for `j = 3` this is
`Σ_{f ≤ Y squarefree} τ₃(f)/f ≤ (1 + log Y)³`. -/
theorem Sj_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (j : ℕ) : ∀ Y : ℝ, 1 ≤ Y →
    ∑ V ∈ P.powerset, (if ∏ p ∈ V, (p : ℝ) ≤ Y then ∏ p ∈ V, ((j : ℝ) / p) else 0) ≤
      (1 + Real.log Y) ^ j := by
  induction j with
  | zero =>
    intro Y hY
    rw [Finset.sum_eq_single ∅]
    · simp [hY]
    · intro V _ hV
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 hV
      split_ifs
      · exact Finset.prod_eq_zero hp (by simp)
      · rfl
    · intro h; exact absurd (Finset.empty_mem_powerset P) h
  | succ j ih =>
    intro Y hY
    have hprV : ∀ V ∈ P.powerset, ∀ p ∈ V, p.Prime := fun V hV p hp =>
      hP p ((Finset.mem_powerset.1 hV) hp)
    set F : Finset ℕ → Finset ℕ → ℝ := fun A W =>
      if (∏ p ∈ A, (p : ℝ)) * ∏ p ∈ W, (p : ℝ) ≤ Y then (∏ p ∈ A, (1 : ℝ) / p) * ∏ p ∈ W, ((j : ℝ) / p) else 0
      with hFdef
    have hF0 : ∀ A W, 0 ≤ F A W := fun A W => by
      simp only [hFdef]; split_ifs <;> positivity
    have hexp : ∀ V ∈ P.powerset, (if ∏ p ∈ V, (p : ℝ) ≤ Y then ∏ p ∈ V, (((j + 1 : ℕ) : ℝ) / p) else 0) =
        ∑ A ∈ V.powerset, F A (V \ A) := by
      intro V _
      have hsplit : ∀ A ∈ V.powerset, (∏ p ∈ A, (p : ℝ)) * ∏ p ∈ V \ A, (p : ℝ) = ∏ p ∈ V, (p : ℝ) := by
        intro A hA; rw [mul_comm]; exact Finset.prod_sdiff (Finset.mem_powerset.1 hA)
      by_cases h : ∏ p ∈ V, (p : ℝ) ≤ Y
      · rw [if_pos h]
        have hsum : ∑ A ∈ V.powerset, F A (V \ A) =
            ∑ A ∈ V.powerset, (∏ p ∈ A, (1 : ℝ) / p) * ∏ p ∈ V \ A, ((j : ℝ) / p) := by
          refine Finset.sum_congr rfl (fun A hA => ?_)
          simp only [hFdef]
          rw [if_pos (by rw [hsplit A hA]; exact h)]
        rw [hsum, ← Finset.prod_add]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        push_cast; ring
      · rw [if_neg h]
        symm
        apply Finset.sum_eq_zero
        intro A hA
        simp only [hFdef]
        rw [if_neg (by rw [hsplit A hA]; exact h)]
    have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
    have hstepA : ∀ A ∈ P.powerset, ∑ W ∈ P.powerset, F A W ≤
        (if ∏ p ∈ A, (p : ℝ) ≤ Y then ∏ p ∈ A, (1 : ℝ) / p else 0) * (1 + Real.log Y) ^ j := by
      intro A hA
      have hdA := one_le_prod_primes (hprV A hA)
      by_cases h : ∏ p ∈ A, (p : ℝ) ≤ Y
      · rw [if_pos h]
        have hY' : 1 ≤ Y / ∏ p ∈ A, (p : ℝ) := by rw [le_div_iff₀ (by linarith)]; linarith
        have hcongr : ∑ W ∈ P.powerset, F A W = (∏ p ∈ A, (1 : ℝ) / p) *
            ∑ W ∈ P.powerset, (if ∏ p ∈ W, (p : ℝ) ≤ Y / ∏ p ∈ A, (p : ℝ) then ∏ p ∈ W, ((j : ℝ) / p) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun W _ => ?_)
          simp only [hFdef]
          have hiff : (∏ p ∈ A, (p : ℝ)) * ∏ p ∈ W, (p : ℝ) ≤ Y ↔ ∏ p ∈ W, (p : ℝ) ≤ Y / ∏ p ∈ A, (p : ℝ) := by
            rw [le_div_iff₀ (by linarith), mul_comm]
          by_cases hW : ∏ p ∈ W, (p : ℝ) ≤ Y / ∏ p ∈ A, (p : ℝ)
          · rw [if_pos (hiff.2 hW), if_pos hW]
          · rw [if_neg (fun h' => hW (hiff.1 h')), if_neg hW, mul_zero]
        rw [hcongr]
        have hA0 : 0 ≤ ∏ p ∈ A, (1 : ℝ) / p := Finset.prod_nonneg (fun p _ => by positivity)
        apply mul_le_mul_of_nonneg_left _ hA0
        refine (ih _ hY').trans ?_
        apply pow_le_pow_left₀
        · have := Real.log_nonneg hY'; linarith
        · have : Real.log (Y / ∏ p ∈ A, (p : ℝ)) ≤ Real.log Y := by
            apply Real.log_le_log (by linarith)
            exact div_le_self (by linarith) hdA
          linarith
      · rw [if_neg h, zero_mul]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro W hW
        simp only [hFdef]
        rw [if_neg]
        intro h'
        apply h
        have hdW := one_le_prod_primes (hprV W hW)
        nlinarith
    calc ∑ V ∈ P.powerset, (if ∏ p ∈ V, (p : ℝ) ≤ Y then ∏ p ∈ V, (((j + 1 : ℕ) : ℝ) / p) else 0)
        = ∑ V ∈ P.powerset, ∑ A ∈ V.powerset, F A (V \ A) := Finset.sum_congr rfl hexp
      _ ≤ ∑ A ∈ P.powerset, ∑ W ∈ P.powerset, F A W := split_sum_le P F hF0
      _ ≤ ∑ A ∈ P.powerset, (if ∏ p ∈ A, (p : ℝ) ≤ Y then ∏ p ∈ A, (1 : ℝ) / p else 0) * (1 + Real.log Y) ^ j :=
          Finset.sum_le_sum hstepA
      _ = (∑ A ∈ P.powerset, (if ∏ p ∈ A, (p : ℝ) ≤ Y then ∏ p ∈ A, (1 : ℝ) / p else 0)) * (1 + Real.log Y) ^ j :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + Real.log Y) * (1 + Real.log Y) ^ j :=
          mul_le_mul_of_nonneg_right (sum_inv_prod_le P hP hY) (by positivity)
      _ = (1 + Real.log Y) ^ (j + 1) := by ring

/-! ## Lemma A5(1) -/

/-- **Lemma A5(1)**: for `x ≥ 1`, `G(x) = Σ_{n≤x} ϱ(n)² ≤ c_g x (1 + log x)³`. -/
theorem A5_1 {x : ℝ} (hx : 1 ≤ x) : ∑ n ∈ Icc 1 ⌊x⌋₊, rho n ^ 2 ≤ cg * x * (1 + Real.log x) ^ 3 := by
  set X := ⌊x⌋₊
  set P := Nat.primesBelow (X + 1)
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
  have hX1 : 1 ≤ X := Nat.le_floor (by exact_mod_cast hx)
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hprS : ∀ S ∈ P.powerset, ∀ p ∈ S, p.Prime := fun S hS p hp => hP p ((Finset.mem_powerset.1 hS) hp)
  -- step 1: exchange and count multiples of `d_S`
  have h1 : ∑ n ∈ Icc 1 X, rho n ^ 2 ≤
      (X : ℝ) * ∑ S ∈ P.powerset, (if ∏ p ∈ S, (p : ℝ) ≤ X then ∏ p ∈ S, (xg p + 3 / p) else 0) := by
    calc ∑ n ∈ Icc 1 X, rho n ^ 2 = ∑ n ∈ Icc 1 X, (1 : ℝ) * ∏ p ∈ n.primeFactors, (1 + kRho p) := by
          simp_rw [rho_sq, one_mul]
      _ = ∑ S ∈ P.powerset, (∏ p ∈ S, kRho p) *
            ∑ n ∈ (Icc 1 X).filter (fun n => S ⊆ n.primeFactors), (1 : ℝ) := expand_sum_eq X _ _
      _ ≤ ∑ S ∈ P.powerset, (X : ℝ) * (if ∏ p ∈ S, (p : ℝ) ≤ X then ∏ p ∈ S, (xg p + 3 / p) else 0) := by
          apply Finset.sum_le_sum
          intro S hS
          have hpr := hprS S hS
          set d := ∏ p ∈ S, p with hd
          have hd1 : 1 ≤ d := Finset.prod_pos (fun p hp => (hpr p hp).pos)
          have hdR : (d : ℝ) = ∏ p ∈ S, (p : ℝ) := by rw [hd, Nat.cast_prod]
          have hdvd : ∀ n, S ⊆ n.primeFactors → d ∣ n := fun n hn =>
            Finset.prod_primes_dvd n (fun p hp => (hpr p hp).prime)
              (fun p hp => Nat.dvd_of_mem_primeFactors (hn hp))
          have hk : ∏ p ∈ S, kRho p = (∏ p ∈ S, (p : ℝ)) * ∏ p ∈ S, (xg p + 3 / p) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl (fun p hp => kRho_eq p (hpr p hp))
          have hk0 : 0 ≤ ∏ p ∈ S, kRho p := Finset.prod_nonneg (fun p hp => kRho_nonneg p (hpr p hp))
          by_cases hdX : ∏ p ∈ S, (p : ℝ) ≤ X
          · rw [if_pos hdX]
            have hc : ∑ n ∈ (Icc 1 X).filter (fun n => S ⊆ n.primeFactors), (1 : ℝ) ≤ (X : ℝ) / d := by
              refine le_trans ?_ (card_filter_dvd_le X hd1)
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro n hn
                rw [Finset.mem_filter] at hn ⊢
                exact ⟨hn.1, hdvd n hn.2⟩
              · intro _ _ _; exact zero_le_one
            have hdpos : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) := by linarith [one_le_prod_primes hpr]
            calc (∏ p ∈ S, kRho p) * ∑ n ∈ (Icc 1 X).filter (fun n => S ⊆ n.primeFactors), (1 : ℝ)
                ≤ (∏ p ∈ S, kRho p) * ((X : ℝ) / d) := mul_le_mul_of_nonneg_left hc hk0
              _ = (X : ℝ) * ∏ p ∈ S, (xg p + 3 / p) := by
                  rw [hk, hdR]; field_simp
          · rw [if_neg hdX, mul_zero]
            have hempty : (Icc 1 X).filter (fun n => S ⊆ n.primeFactors) = ∅ := by
              apply Finset.filter_eq_empty_iff.2
              intro n hn hS'
              apply hdX
              rw [Finset.mem_Icc] at hn
              rw [← hdR]
              exact_mod_cast le_trans (Nat.le_of_dvd (by omega) (hdvd n hS')) hn.2
            rw [hempty, Finset.sum_empty, mul_zero]
      _ = (X : ℝ) * ∑ S ∈ P.powerset, (if ∏ p ∈ S, (p : ℝ) ≤ X then ∏ p ∈ S, (xg p + 3 / p) else 0) :=
          (Finset.mul_sum _ _ _).symm
  -- step 2: split `S = A ⊔ V` (k = κ + 3)
  set F : Finset ℕ → Finset ℕ → ℝ := fun A W =>
    if (∏ p ∈ A, (p : ℝ)) * ∏ p ∈ W, (p : ℝ) ≤ X then (∏ p ∈ A, xg p) * ∏ p ∈ W, ((3 : ℝ) / p) else 0
    with hFdef
  have hF0 : ∀ A W, 0 ≤ F A W := by
    intro A W
    simp only [hFdef]
    split_ifs
    · apply mul_nonneg
      · apply Finset.prod_nonneg; intro p _
        unfold xg
        by_cases hp : (1 : ℝ) ≤ p
        · have : 0 ≤ 4 * (p : ℝ) - 3 := by linarith
          positivity
        · have hp0 : (p : ℝ) = 0 := by
            have : (p : ℝ) < 1 := lt_of_not_ge hp
            have : p < 1 := by exact_mod_cast this
            have : p = 0 := by omega
            simp [this]
          rw [hp0]; simp
      · apply Finset.prod_nonneg; intro p _; positivity
    · exact le_rfl
  have h2 : ∑ S ∈ P.powerset, (if ∏ p ∈ S, (p : ℝ) ≤ X then ∏ p ∈ S, (xg p + 3 / p) else 0) =
      ∑ S ∈ P.powerset, ∑ A ∈ S.powerset, F A (S \ A) := by
    refine Finset.sum_congr rfl (fun S _ => ?_)
    have hsplit : ∀ A ∈ S.powerset, (∏ p ∈ A, (p : ℝ)) * ∏ p ∈ S \ A, (p : ℝ) = ∏ p ∈ S, (p : ℝ) := by
      intro A hA; rw [mul_comm]; exact Finset.prod_sdiff (Finset.mem_powerset.1 hA)
    by_cases h : ∏ p ∈ S, (p : ℝ) ≤ X
    · rw [if_pos h, Finset.prod_add]
      refine Finset.sum_congr rfl (fun A hA => ?_)
      simp only [hFdef]
      rw [if_pos (by rw [hsplit A hA]; exact h)]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro A hA
      simp only [hFdef]
      rw [if_neg (by rw [hsplit A hA]; exact h)]
  have h3 : ∑ A ∈ P.powerset, ∑ W ∈ P.powerset, F A W ≤
      (∑ A ∈ P.powerset, ∏ p ∈ A, xg p) *
        ∑ W ∈ P.powerset, (if ∏ p ∈ W, (p : ℝ) ≤ X then ∏ p ∈ W, ((3 : ℕ) : ℝ) / p else 0) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro A hA
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro W hW
    have hdA := one_le_prod_primes (hprS A hA)
    have hdW := one_le_prod_primes (hprS W hW)
    have hxg0 : 0 ≤ ∏ p ∈ A, xg p := Finset.prod_nonneg (fun p hp => xg_nonneg p (hprS A hA p hp))
    simp only [hFdef]
    push_cast
    split_ifs with h h'
    · exact le_rfl
    · exfalso; apply h'; nlinarith
    · exact mul_nonneg hxg0 (Finset.prod_nonneg (fun p _ => by positivity))
    · simp
  have hS3 := Sj_le P hP 3 X hXr
  have hprod : ∑ A ∈ P.powerset, ∏ p ∈ A, xg p ≤ cg := by
    rw [← Finset.prod_one_add]; exact partial_le_cg _
  have hS30 : 0 ≤ ∑ W ∈ P.powerset, (if ∏ p ∈ W, (p : ℝ) ≤ X then ∏ p ∈ W, ((3 : ℕ) : ℝ) / p else 0) :=
    Finset.sum_nonneg (fun W _ => by split_ifs <;> positivity)
  have hlogX : Real.log X ≤ Real.log x := Real.log_le_log (by linarith) hXx
  have hlog0 : 0 ≤ Real.log X := Real.log_nonneg hXr
  have hcg := one_le_cg
  calc ∑ n ∈ Icc 1 X, rho n ^ 2
      ≤ (X : ℝ) * ∑ S ∈ P.powerset, (if ∏ p ∈ S, (p : ℝ) ≤ X then ∏ p ∈ S, (xg p + 3 / p) else 0) := h1
    _ = (X : ℝ) * ∑ S ∈ P.powerset, ∑ A ∈ S.powerset, F A (S \ A) := by rw [h2]
    _ ≤ (X : ℝ) * ∑ A ∈ P.powerset, ∑ W ∈ P.powerset, F A W :=
        mul_le_mul_of_nonneg_left (split_sum_le P F hF0) (by linarith)
    _ ≤ (X : ℝ) * (cg * (1 + Real.log X) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        refine h3.trans ?_
        calc (∑ A ∈ P.powerset, ∏ p ∈ A, xg p) *
              ∑ W ∈ P.powerset, (if ∏ p ∈ W, (p : ℝ) ≤ X then ∏ p ∈ W, ((3 : ℕ) : ℝ) / p else 0)
            ≤ cg * ∑ W ∈ P.powerset, (if ∏ p ∈ W, (p : ℝ) ≤ X then ∏ p ∈ W, ((3 : ℕ) : ℝ) / p else 0) :=
              mul_le_mul_of_nonneg_right hprod hS30
          _ ≤ cg * (1 + Real.log X) ^ 3 := mul_le_mul_of_nonneg_left hS3 (by linarith)
    _ ≤ x * (cg * (1 + Real.log x) ^ 3) := by
        apply mul_le_mul hXx _ (by positivity) (by linarith)
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 3
    _ = cg * x * (1 + Real.log x) ^ 3 := by ring

/-- **Lemma A5(1)**, certificate form (`c_g ≤ Cert.cgP 10000`, the constant of `Cert/SharpDefs.lean`). -/
theorem A5_1_cert {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, rho n ^ 2 ≤ Cert.cgP 10000 * x * (1 + Real.log x) ^ 3 := by
  refine (A5_1 hx).trans ?_
  have h0 : 0 ≤ x * (1 + Real.log x) ^ 3 := by
    have := Real.log_nonneg hx
    positivity
  have := cg_le_cert
  nlinarith

end Goldbach.Elementary
