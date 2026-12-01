import Mathlib

/-!
# Products over explicit prime lists (Phase 5, step 2a)

Generic lemmas for the Euler-product certificates of `Goldbach/Cert/EulerProducts.lean`:

* `gapsOK`: a structurally recursive Boolean check that every integer of a range that is **not**
  in a given sorted list has a divisor `d ∈ [2, 100]`, `d < n`; `gapsOK_spec` turns a `true`
  value into "every prime of the range is in the list". Only the inclusion
  `{primes ≤ P} ⊆ list` is needed: superset products bound the prime products from the correct
  side (factors `≥ 1` for upper bounds, factors in `[0, 1]` for lower bounds).
* chunked list products with rational bounds (`prod_flatten_le`, `le_prod_flatten`),
  each chunk bound checked by `norm_num`.

The `gapsOK` instance is evaluated with `decide +kernel` (kernel reduction only; no
`native_decide`, no extra axiom).
-/

namespace Goldbach.Cert

open Finset

/-- `n` has a divisor `d` with `2 ≤ d ≤ 100` and `d < n`. -/
def hasDiv (n : ℕ) : Bool := (List.range' 2 99).any (fun d => decide (d < n) && n % d == 0)

theorem not_prime_of_hasDiv {n : ℕ} (h : hasDiv n = true) : ¬ n.Prime := by
  unfold hasDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨d, hd, hd'⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd'
  rw [List.mem_range'] at hd
  obtain ⟨i, hi, rfl⟩ := hd
  intro hp
  have hdvd : (2 + 1 * i) ∣ n := Nat.dvd_of_mod_eq_zero hd'.2
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1 <;> omega

/-- Walk through `n, n+1, …, n+fuel-1` alongside the sorted list `ps`: list members are
skipped, every other integer must satisfy `hasDiv`. -/
def gapsOK : ℕ → List ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, [], n => hasDiv n && gapsOK fuel [] (n + 1)
  | fuel + 1, p :: ps, n =>
      if n == p then gapsOK fuel ps (n + 1) else (hasDiv n && gapsOK fuel (p :: ps) (n + 1))

theorem gapsOK_spec : ∀ (fuel : ℕ) (ps : List ℕ) (n : ℕ), gapsOK fuel ps n = true →
    ∀ m, n ≤ m → m < n + fuel → m.Prime → m ∈ ps
  | 0, _, _, _, m, h1, h2, _ => by omega
  | fuel + 1, [], n, h, m, h1, h2, hp => by
      simp only [gapsOK, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
      · exact absurd hp (not_prime_of_hasDiv h.1)
      · exact gapsOK_spec fuel [] (n + 1) h.2 m (by omega) (by omega) hp
  | fuel + 1, p :: ps, n, h, m, h1, h2, hp => by
      simp only [gapsOK] at h
      by_cases hnp : n = p
      · subst hnp
        simp only [beq_self_eq_true, ite_true] at h
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (gapsOK_spec fuel ps (n + 1) h m (by omega) (by omega) hp)
      · have hb : (n == p) = false := by simpa using hnp
        simp only [hb, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h
        rcases Nat.eq_or_lt_of_le h1 with rfl | h1'
        · exact absurd hp (not_prime_of_hasDiv h.1)
        · exact gapsOK_spec fuel (p :: ps) (n + 1) h.2 m (by omega) (by omega) hp

/-- Every prime `< P + 1` lies in `ps`, from a `gapsOK` certificate starting at `2`. -/
theorem primesBelow_subset_of_gapsOK {ps : List ℕ} {P : ℕ} (h : gapsOK (P - 1) ps 2 = true)
    (hP : 1 ≤ P) : Nat.primesBelow (P + 1) ⊆ ps.toFinset := by
  intro m hm
  rw [Nat.mem_primesBelow] at hm
  rw [List.mem_toFinset]
  exact gapsOK_spec (P - 1) ps 2 h m hm.2.two_le (by omega) hm.2

/-- Strictly increasing (Boolean, structural; cheap to evaluate in the kernel). -/
def incr : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && incr (b :: t)

theorem incr_tail {a : ℕ} {l : List ℕ} (h : incr (a :: l) = true) : incr l = true := by
  cases l with
  | nil => rfl
  | cons b t => simp only [incr, Bool.and_eq_true] at h; exact h.2

theorem incr_head : ∀ (a : ℕ) (l : List ℕ), incr (a :: l) = true → ∀ x ∈ l, a < x
  | _, [], _, x, hx => by simp at hx
  | a, b :: t, h, x, hx => by
      simp only [incr, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact h.1
      · exact lt_trans h.1 (incr_head b t h.2 x hx')

theorem incr_nodup : ∀ (l : List ℕ), incr l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => List.nodup_cons.2
      ⟨fun ha => lt_irrefl a (incr_head a l h a ha), incr_nodup l (incr_tail h)⟩

/-! ## Finset products over a superset -/

/-- Upper bound: extra factors are `≥ 1`. -/
theorem prod_le_prod_superset {s t : Finset ℕ} (f : ℕ → ℝ) (hst : s ⊆ t)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have hA : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg h0
  have hB : 1 ≤ ∏ i ∈ t \ s, f i :=
    Finset.one_le_prod₀ (fun i hi => h1 i (Finset.mem_sdiff.1 hi).1)
  nlinarith

/-- Lower bound: extra factors lie in `[0, 1]`. -/
theorem prod_superset_le_prod {s t : Finset ℕ} (f : ℕ → ℝ) (hst : s ⊆ t)
    (h0 : ∀ i ∈ t, 0 ≤ f i) (h1 : ∀ i ∈ t, f i ≤ 1) : ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  rw [← Finset.prod_sdiff hst]
  have hA : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg (fun i hi => h0 i (hst hi))
  have hB : ∏ i ∈ t \ s, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_sdiff.1 hi).1)
      (fun i hi => h1 i (Finset.mem_sdiff.1 hi).1)
  nlinarith

/-! ## List products -/

theorem list_prod_nonneg {α : Type*} (L : List α) (f : α → ℝ) (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_nonneg (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem list_prod_le_prod {α : Type*} (L : List α) (f g : α → ℝ) (h0 : ∀ x ∈ L, 0 ≤ f x)
    (h : ∀ x ∈ L, f x ≤ g x) : (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    have hL0 : ∀ x ∈ L, 0 ≤ f x := fun x hx => h0 x (List.mem_cons_of_mem _ hx)
    have hL : ∀ x ∈ L, f x ≤ g x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact mul_le_mul (h a List.mem_cons_self) (ih hL0 hL) (list_prod_nonneg L f hL0)
      ((h0 a List.mem_cons_self).trans (h a List.mem_cons_self))

/-- Chunked upper bound: if the product over each chunk is `≤ u`, the product over the
concatenation is `≤` the product of the `u`'s. -/
theorem prod_flatten_le {α : Type*} (F : α → ℝ) :
    ∀ (cs : List (List α)) (us : List ℝ), (∀ x ∈ cs.flatten, 0 ≤ F x) →
      List.Forall₂ (fun c u => (c.map F).prod ≤ u) cs us → (cs.flatten.map F).prod ≤ us.prod
  | [], [], _, _ => by simp
  | c :: cs, u :: us, h0, List.Forall₂.cons hcu hrest => by
      simp only [List.flatten_cons, List.map_append, List.prod_append, List.prod_cons]
      have h0c : ∀ x ∈ c, 0 ≤ F x := fun x hx => h0 x (by simp [hx])
      have h0r : ∀ x ∈ cs.flatten, 0 ≤ F x := fun x hx => h0 x (by
        simp only [List.flatten_cons, List.mem_append]; exact Or.inr hx)
      exact mul_le_mul hcu (prod_flatten_le F cs us h0r hrest) (list_prod_nonneg _ F h0r)
        ((list_prod_nonneg c F h0c).trans hcu)

/-- Chunked lower bound (all chunk bounds `≥ 0`). -/
theorem le_prod_flatten {α : Type*} (F : α → ℝ) :
    ∀ (cs : List (List α)) (us : List ℝ), (∀ u ∈ us, 0 ≤ u) →
      List.Forall₂ (fun c u => u ≤ (c.map F).prod) cs us → us.prod ≤ (cs.flatten.map F).prod
  | [], [], _, _ => by simp
  | c :: cs, u :: us, h0, List.Forall₂.cons hcu hrest => by
      simp only [List.flatten_cons, List.map_append, List.prod_append, List.prod_cons]
      have hu0 : 0 ≤ u := h0 u List.mem_cons_self
      have hr0 : ∀ v ∈ us, 0 ≤ v := fun v hv => h0 v (List.mem_cons_of_mem _ hv)
      have hrest' := le_prod_flatten F cs us hr0 hrest
      have hus : 0 ≤ us.prod := by
        clear hrest hrest' hcu h0
        induction us with
        | nil => simp
        | cons v vs ih =>
          simp only [List.prod_cons]
          exact mul_nonneg (hr0 v List.mem_cons_self)
            (ih fun w hw => hr0 w (List.mem_cons_of_mem _ hw))
      exact mul_le_mul hcu hrest' hus (hu0.trans hcu)

end Goldbach.Cert
