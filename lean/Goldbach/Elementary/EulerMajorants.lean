import Mathlib
import Goldbach.Cert.EulerProducts

/-!
# Euler products `c_{8b}, c_{1/2}, c_T, c_g` and their cut-`P` majorants (Phase 5, Lean M6a, Z1)

Paper: Lemma `lem:A4`(e) (`paper/sections/s8_variance.tex`), notes `lemmas_4c_part2.md` §1.4 (e) and
`lemmas_4b.md` L8(b) step 4.

* `c8b = ∏_p (1 + 1/(p(p−1)))`, `chalf = ∏_p (1 + 1/((p−1)√p))`, `cT = ∏_p (1 + (2p−1)/(p(p−1)²))`,
  `cg = ∏_p (1 + (4p−3)/(p(p−1)²))` are defined as unconditional infinite products (`tprod`) over `ℕ` with factor
  `1` at non-primes (the same convention as `C2` in `SingularSeries.lean`). Each converges to the supremum of its
  finite partial products (`hasProd_c8b`, ...).
* Lemma A4(e): for every integer `P ≥ 2`, `c8b ≤ c8bP P`, `chalf ≤ chalfP P`, `cT ≤ cTP P`, `cg ≤ cgP P`, where
  `c8bP` etc. are the finite expressions of `Cert/EulerProducts.lean` (not redefined here). The tail `p > P` is bounded
  analytically: `∏_{p>P}(1+x_p) ≤ exp Σ_{p>P} x_p`, and `Σ_{p>P} x_p ≤ u(P)` by a telescoping majorant
  `x_p ≤ u(p−1) − u(p)` (`prod_primesBelow_le`).
* Bridges to the certificates at `P = 10^4` (`c8b_le_cert`, ...): the numerical value is only in
  `Cert/EulerProducts.lean` (`c8b_le` etc.); no new numerical constant is introduced.
-/

namespace Goldbach.Elementary

open Finset Real Filter Topology

/-! ## Generic Euler factors -/

/-- Euler factor: `1 + x p` at primes `p`, `1` elsewhere. -/
noncomputable def eFac (x : ℕ → ℝ) (n : ℕ) : ℝ := if n.Prime then 1 + x n else 1

theorem eFac_ge_one {x : ℕ → ℝ} (hx : ∀ p, p.Prime → 0 ≤ x p) (n : ℕ) : 1 ≤ eFac x n := by
  unfold eFac
  split_ifs with h
  · linarith [hx n h]
  · exact le_rfl

theorem prod_eFac_range (x : ℕ → ℝ) (M : ℕ) :
    ∏ n ∈ range M, eFac x n = ∏ p ∈ Nat.primesBelow M, (1 + x p) := by
  unfold eFac
  rw [← Finset.prod_filter, Nat.primesBelow]

theorem eFac_partial_mono {x : ℕ → ℝ} (hx : ∀ p, p.Prime → 0 ≤ x p) :
    Monotone (fun s : Finset ℕ => ∏ n ∈ s, eFac x n) := by
  intro s t hst
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hst
    (fun i _ => le_trans zero_le_one (eFac_ge_one hx i)) (fun i _ _ => eFac_ge_one hx i)

theorem eFac_partial_le_range {x : ℕ → ℝ} (hx : ∀ p, p.Prime → 0 ≤ x p) (s : Finset ℕ) :
    ∏ n ∈ s, eFac x n ≤ ∏ p ∈ Nat.primesBelow (s.sup id + 1), (1 + x p) := by
  rw [← prod_eFac_range]
  apply eFac_partial_mono hx
  intro n hn
  rw [Finset.mem_range]
  have := Finset.le_sup (f := id) hn
  simp only [id] at this
  omega

/-- **Euler product, existence**: if all partial products `∏_{p<M}(1 + x p)` are `≤ B`, the infinite product
of `eFac x` converges (unconditionally) to the supremum of its finite partial products. -/
theorem hasProd_eFac {x : ℕ → ℝ} (hx : ∀ p, p.Prime → 0 ≤ x p) {B : ℝ}
    (hB : ∀ M, ∏ p ∈ Nat.primesBelow M, (1 + x p) ≤ B) :
    HasProd (eFac x) (⨆ s : Finset ℕ, ∏ n ∈ s, eFac x n) := by
  have hbdd : BddAbove (Set.range (fun s : Finset ℕ => ∏ n ∈ s, eFac x n)) :=
    ⟨B, by rintro _ ⟨s, rfl⟩; exact (eFac_partial_le_range hx s).trans (hB _)⟩
  exact tendsto_atTop_ciSup (eFac_partial_mono hx) hbdd

theorem tprod_eFac_le {x : ℕ → ℝ} (hx : ∀ p, p.Prime → 0 ≤ x p) {B : ℝ}
    (hB : ∀ M, ∏ p ∈ Nat.primesBelow M, (1 + x p) ≤ B) : ∏' n, eFac x n ≤ B := by
  rw [(hasProd_eFac hx hB).tprod_eq]
  apply ciSup_le
  intro s
  exact (eFac_partial_le_range hx s).trans (hB _)

theorem le_tprod_eFac {x : ℕ → ℝ} (hx : ∀ p, p.Prime → 0 ≤ x p) {B : ℝ}
    (hB : ∀ M, ∏ p ∈ Nat.primesBelow M, (1 + x p) ≤ B) (s : Finset ℕ) :
    ∏ n ∈ s, eFac x n ≤ ∏' n, eFac x n := by
  rw [(hasProd_eFac hx hB).tprod_eq]
  exact le_ciSup ⟨B, by rintro _ ⟨t, rfl⟩; exact (eFac_partial_le_range hx t).trans (hB _)⟩ s

theorem primesBelow_prod_le_tprod {x : ℕ → ℝ} (hx : ∀ p, p.Prime → 0 ≤ x p) {B : ℝ}
    (hB : ∀ M, ∏ p ∈ Nat.primesBelow M, (1 + x p) ≤ B) (M : ℕ) :
    ∏ p ∈ Nat.primesBelow M, (1 + x p) ≤ ∏' n, eFac x n := by
  rw [← prod_eFac_range]; exact le_tprod_eFac hx hB _

/-- Telescoping over `Ioc P K`. -/
theorem sum_Ioc_telescope (u : ℕ → ℝ) {P : ℕ} :
    ∀ K, P ≤ K → ∑ m ∈ Ioc P K, (u (m - 1) - u m) = u P - u K := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hPK ih =>
    rw [Finset.sum_Ioc_succ_top hPK, ih]
    simp

/-- **Tail bound** (A4(e) proof): if `x_p ≤ u(p−1) − u(p)` for primes `p > P`, with `u` antitone and nonnegative on
`[P, ∞)`, then every partial product is at most `exp(u P) · ∏_{p ≤ P}(1 + x_p)`. -/
theorem prod_primesBelow_le {x : ℕ → ℝ} (hx : ∀ p, p.Prime → 0 ≤ x p) {P : ℕ} (u : ℕ → ℝ)
    (hxu : ∀ p, p.Prime → P < p → x p ≤ u (p - 1) - u p)
    (hanti : ∀ m, P ≤ m → u (m + 1) ≤ u m) (hu0 : ∀ m, P ≤ m → 0 ≤ u m) (M : ℕ) :
    ∏ p ∈ Nat.primesBelow M, (1 + x p) ≤
      Real.exp (u P) * ∏ p ∈ Nat.primesBelow (P + 1), (1 + x p) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow M) (fun p => p ≤ P)]
  have hprime : ∀ p ∈ Nat.primesBelow M, p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
  -- head
  have hA : ∏ p ∈ (Nat.primesBelow M).filter (fun p => p ≤ P), (1 + x p) ≤
      ∏ p ∈ Nat.primesBelow (P + 1), (1 + x p) := by
    apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_primesBelow.2 ⟨by omega, hprime p hp.1⟩
    · intro p hp; linarith [hx p (hprime p (Finset.mem_filter.1 hp).1)]
    · intro p hp _; linarith [hx p (Nat.mem_primesBelow.1 hp).2]
  -- tail
  set B := (Nat.primesBelow M).filter (fun p => ¬ p ≤ P) with hBdef
  have hBmem : ∀ p ∈ B, p.Prime ∧ P < p ∧ p < M := by
    intro p hp
    rw [hBdef, Finset.mem_filter] at hp
    exact ⟨hprime p hp.1, by omega, (Nat.mem_primesBelow.1 hp.1).1⟩
  have hexp : ∏ p ∈ B, (1 + x p) ≤ Real.exp (∑ p ∈ B, x p) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro p hp; linarith [hx p (hBmem p hp).1]
    · intro p _; linarith [Real.add_one_le_exp (x p)]
  set K := max P M
  have hsub : B ⊆ Ioc P K := by
    intro p hp
    obtain ⟨_, h1, h2⟩ := hBmem p hp
    rw [Finset.mem_Ioc]; exact ⟨h1, le_trans h2.le (le_max_right _ _)⟩
  have hsum : ∑ p ∈ B, x p ≤ u P := by
    calc ∑ p ∈ B, x p ≤ ∑ p ∈ B, (u (p - 1) - u p) :=
          Finset.sum_le_sum (fun p hp => hxu p (hBmem p hp).1 (hBmem p hp).2.1)
      _ ≤ ∑ m ∈ Ioc P K, (u (m - 1) - u m) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro m hm _
          rw [Finset.mem_Ioc] at hm
          have h1 := hanti (m - 1) (by omega)
          rw [show m - 1 + 1 = m by omega] at h1
          linarith
      _ = u P - u K := sum_Ioc_telescope u K (le_max_left _ _)
      _ ≤ u P := by linarith [hu0 K (le_max_left _ _)]
  have hB : ∏ p ∈ B, (1 + x p) ≤ Real.exp (u P) :=
    hexp.trans (Real.exp_le_exp.2 hsum)
  have hA0 : 0 ≤ ∏ p ∈ (Nat.primesBelow M).filter (fun p => p ≤ P), (1 + x p) :=
    Finset.prod_nonneg (fun p hp => by
      have := hx p (hprime p (Finset.mem_filter.1 hp).1); linarith)
  have hB0 : 0 ≤ ∏ p ∈ B, (1 + x p) :=
    Finset.prod_nonneg (fun p hp => by have := hx p (hBmem p hp).1; linarith)
  calc (∏ p ∈ (Nat.primesBelow M).filter (fun p => p ≤ P), (1 + x p)) * ∏ p ∈ B, (1 + x p)
      ≤ (∏ p ∈ Nat.primesBelow (P + 1), (1 + x p)) * Real.exp (u P) :=
        mul_le_mul hA hB hB0 (le_trans hA0 hA)
    _ = Real.exp (u P) * ∏ p ∈ Nat.primesBelow (P + 1), (1 + x p) := mul_comm _ _

/-! ## The four factors -/

/-- `x_p = 1/(p(p−1))` (factor of `c_{8b}`). -/
noncomputable def x8b (n : ℕ) : ℝ := 1 / ((n : ℝ) * ((n : ℝ) - 1))
/-- `x_p = 1/((p−1)√p)` (factor of `c_{1/2}`). -/
noncomputable def xhalf (n : ℕ) : ℝ := 1 / (((n : ℝ) - 1) * Real.sqrt n)
/-- `x_p = (2p−1)/(p(p−1)²)` (factor of `c_T`). -/
noncomputable def xT (n : ℕ) : ℝ := (2 * (n : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)
/-- `x_p = (4p−3)/(p(p−1)²)` (factor of `c_g`). -/
noncomputable def xg (n : ℕ) : ℝ := (4 * (n : ℝ) - 3) / ((n : ℝ) * ((n : ℝ) - 1) ^ 2)

/-- `c_{8b} = ∏_p (1 + 1/(p(p−1)))` (paper, §8). -/
noncomputable def c8b : ℝ := ∏' n : ℕ, eFac x8b n
/-- `c_{1/2} = ∏_p (1 + 1/((p−1)√p))` (paper, §8). -/
noncomputable def chalf : ℝ := ∏' n : ℕ, eFac xhalf n
/-- `c_T = ∏_p (1 + (2p−1)/(p(p−1)²))` (paper, §8). -/
noncomputable def cT : ℝ := ∏' n : ℕ, eFac xT n
/-- `c_g = ∏_p (1 + (4p−3)/(p(p−1)²))` (paper, §8). -/
noncomputable def cg : ℝ := ∏' n : ℕ, eFac xg n

lemma cast_pred_real {p : ℕ} (hp : 1 ≤ p) : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
  rw [Nat.cast_sub hp, Nat.cast_one]

theorem x8b_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ x8b p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold x8b
  have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
  positivity

theorem xhalf_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ xhalf p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold xhalf
  have : 0 < (p : ℝ) - 1 := by linarith
  positivity

theorem xT_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ xT p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold xT
  have : 0 < (p : ℝ) - 1 := by linarith
  have : 0 ≤ 2 * (p : ℝ) - 1 := by linarith
  positivity

theorem xg_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ xg p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold xg
  have : 0 < (p : ℝ) - 1 := by linarith
  have : 0 ≤ 4 * (p : ℝ) - 3 := by linarith
  positivity

/-! ### `c_{8b}`: `u(m) = 1/m`, `x_p = u(p−1) − u(p)`; `exp(1/P) ≤ P/(P−1)` -/

theorem x8b_tele {P : ℕ} (p : ℕ) (hp : p.Prime) (_hPp : P < p) :
    x8b p ≤ (fun m : ℕ => 1 / (m : ℝ)) (p - 1) - (fun m : ℕ => 1 / (m : ℝ)) p := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  simp only [cast_pred_real hp.one_lt.le]
  unfold x8b
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (p : ℝ) ≠ 0 := by linarith
  rw [div_sub_div _ _ h1 h0]
  apply le_of_eq
  congr 1
  · ring
  · ring

theorem c8b_partial_le {P : ℕ} (hP : 2 ≤ P) (M : ℕ) :
    ∏ p ∈ Nat.primesBelow M, (1 + x8b p) ≤ Cert.c8bP P := by
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h := prod_primesBelow_le (x := x8b) x8b_nonneg (P := P) (fun m : ℕ => 1 / (m : ℝ))
    (fun p hp hPp => x8b_tele p hp hPp)
    (fun m hm => by
      have : (2 : ℝ) ≤ m := le_trans hP' (by exact_mod_cast hm)
      push_cast
      exact one_div_le_one_div_of_le (by linarith) (by linarith))
    (fun m _ => by positivity) M
  refine h.trans ?_
  unfold Cert.c8bP
  have hprod : 0 ≤ ∏ p ∈ Nat.primesBelow (P + 1), (1 + x8b p) :=
    Finset.prod_nonneg (fun p hp => by linarith [x8b_nonneg p (Nat.mem_primesBelow.1 hp).2])
  have hexp : Real.exp (1 / (P : ℝ)) ≤ (P : ℝ) / ((P : ℝ) - 1) := by
    have h1 := Real.add_one_le_exp (-(1 / (P : ℝ)))
    have hpos : 0 < -(1 / (P : ℝ)) + 1 := by
      have : 1 / (P : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hP'
      linarith
    have he : Real.exp (1 / (P : ℝ)) = 1 / Real.exp (-(1 / (P : ℝ))) := by
      rw [Real.exp_neg, one_div (Real.exp _)⁻¹, inv_inv]
    rw [he]
    calc 1 / Real.exp (-(1 / (P : ℝ))) ≤ 1 / (-(1 / (P : ℝ)) + 1) :=
          one_div_le_one_div_of_le hpos h1
      _ = (P : ℝ) / ((P : ℝ) - 1) := by
          have hP0 : (P : ℝ) ≠ 0 := by linarith
          rw [show -(1 / (P : ℝ)) + 1 = ((P : ℝ) - 1) / P by field_simp; ring, one_div_div]
  have heq : (∏ p ∈ Nat.primesBelow (P + 1), (1 + x8b p)) =
      ∏ p ∈ Nat.primesBelow (P + 1), (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := rfl
  rw [← heq]
  exact mul_le_mul_of_nonneg_right hexp hprod

/-! ### `c_T`, `c_g`: `u(m) = c/(m−1)` -/

theorem xT_tele {P : ℕ} (hP : 2 ≤ P) (p : ℕ) (hp : p.Prime) (hPp : P < p) :
    xT p ≤ (fun m : ℕ => 2 / ((m : ℝ) - 1)) (p - 1) - (fun m : ℕ => 2 / ((m : ℝ) - 1)) p := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  simp only [cast_pred_real hp.one_lt.le]
  unfold xT
  have h1 : (p : ℝ) - 1 - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [div_sub_div _ _ h1 h2, div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [sq_nonneg ((p : ℝ) - 1)]

theorem xg_tele {P : ℕ} (hP : 2 ≤ P) (p : ℕ) (hp : p.Prime) (hPp : P < p) :
    xg p ≤ (fun m : ℕ => 4 / ((m : ℝ) - 1)) (p - 1) - (fun m : ℕ => 4 / ((m : ℝ) - 1)) p := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  simp only [cast_pred_real hp.one_lt.le]
  unfold xg
  have h1 : (p : ℝ) - 1 - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [div_sub_div _ _ h1 h2, div_le_div_iff₀ (by positivity) (by nlinarith)]
  nlinarith [sq_nonneg ((p : ℝ) - 1)]

theorem anti_c_div {c : ℝ} (hc : 0 ≤ c) {P : ℕ} (hP : 2 ≤ P) (m : ℕ) (hm : P ≤ m) :
    (fun m : ℕ => c / ((m : ℝ) - 1)) (m + 1) ≤ (fun m : ℕ => c / ((m : ℝ) - 1)) m := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast (le_trans hP hm)
  simp only
  push_cast
  apply div_le_div_of_nonneg_left hc (by linarith) (by linarith)

theorem nonneg_c_div {c : ℝ} (hc : 0 ≤ c) {P : ℕ} (hP : 2 ≤ P) (m : ℕ) (hm : P ≤ m) :
    0 ≤ (fun m : ℕ => c / ((m : ℝ) - 1)) m := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast (le_trans hP hm)
  simp only
  exact div_nonneg hc (by linarith)

theorem cT_partial_le {P : ℕ} (hP : 2 ≤ P) (M : ℕ) :
    ∏ p ∈ Nat.primesBelow M, (1 + xT p) ≤ Cert.cTP P := by
  have h := prod_primesBelow_le (x := xT) xT_nonneg (P := P) (fun m : ℕ => 2 / ((m : ℝ) - 1))
    (fun p hp hPp => xT_tele hP p hp hPp) (anti_c_div (by norm_num) hP) (nonneg_c_div (by norm_num) hP) M
  exact h

theorem cg_partial_le {P : ℕ} (hP : 2 ≤ P) (M : ℕ) :
    ∏ p ∈ Nat.primesBelow M, (1 + xg p) ≤ Cert.cgP P := by
  have h := prod_primesBelow_le (x := xg) xg_nonneg (P := P) (fun m : ℕ => 4 / ((m : ℝ) - 1))
    (fun p hp hPp => xg_tele hP p hp hPp) (anti_c_div (by norm_num) hP) (nonneg_c_div (by norm_num) hP) M
  exact h

/-! ### `c_{1/2}`: `u(m) = 2/√(m−1)` -/

theorem xhalf_tele {P : ℕ} (hP : 2 ≤ P) (p : ℕ) (hp : p.Prime) (hPp : P < p) :
    xhalf p ≤ (fun m : ℕ => 2 / Real.sqrt ((m : ℝ) - 1)) (p - 1) -
      (fun m : ℕ => 2 / Real.sqrt ((m : ℝ) - 1)) p := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  simp only [cast_pred_real hp.one_lt.le]
  unfold xhalf
  set a := Real.sqrt ((p : ℝ) - 1 - 1) with ha
  set b := Real.sqrt ((p : ℝ) - 1) with hb
  set c := Real.sqrt (p : ℝ) with hc
  have ha1 : 1 ≤ a := by rw [ha, Real.one_le_sqrt]; linarith
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hbc : b ≤ c := Real.sqrt_le_sqrt (by linarith)
  have ha2 : a ^ 2 = (p : ℝ) - 1 - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (p : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hpb : (p : ℝ) - 1 = b ^ 2 := hb2.symm
  rw [hpb]
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  -- 2/a - 2/b = 2/(a b (a + b)) since b² − a² = 1
  have hkey : 2 / a - 2 / b = 2 / (a * b * (a + b)) := by
    have hd : (b - a) * (a + b) = 1 := by nlinarith
    field_simp
    nlinarith
  rw [hkey, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hab ha0.le, mul_le_mul_of_nonneg_left hbc hb0.le,
    mul_pos ha0 hb0, mul_pos hb0 hc0]

theorem chalf_partial_le {P : ℕ} (hP : 2 ≤ P) (M : ℕ) :
    ∏ p ∈ Nat.primesBelow M, (1 + xhalf p) ≤ Cert.chalfP P := by
  have hP' : (2 : ℝ) ≤ P := by exact_mod_cast hP
  have h := prod_primesBelow_le (x := xhalf) xhalf_nonneg (P := P)
    (fun m : ℕ => 2 / Real.sqrt ((m : ℝ) - 1))
    (fun p hp hPp => xhalf_tele hP p hp hPp)
    (fun m hm => by
      have : (2 : ℝ) ≤ m := le_trans hP' (by exact_mod_cast hm)
      show 2 / Real.sqrt (((m + 1 : ℕ) : ℝ) - 1) ≤ 2 / Real.sqrt ((m : ℝ) - 1)
      push_cast
      apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by linarith))
      exact Real.sqrt_le_sqrt (by linarith))
    (fun m _ => div_nonneg (by norm_num) (Real.sqrt_nonneg _)) M
  exact h

/-! ## Lemma A4(e) and the certificate bridges -/

theorem hasProd_c8b : HasProd (eFac x8b) (⨆ s : Finset ℕ, ∏ n ∈ s, eFac x8b n) :=
  hasProd_eFac x8b_nonneg (c8b_partial_le (P := 2) le_rfl)
theorem hasProd_chalf : HasProd (eFac xhalf) (⨆ s : Finset ℕ, ∏ n ∈ s, eFac xhalf n) :=
  hasProd_eFac xhalf_nonneg (chalf_partial_le (P := 2) le_rfl)
theorem hasProd_cT : HasProd (eFac xT) (⨆ s : Finset ℕ, ∏ n ∈ s, eFac xT n) :=
  hasProd_eFac xT_nonneg (cT_partial_le (P := 2) le_rfl)
theorem hasProd_cg : HasProd (eFac xg) (⨆ s : Finset ℕ, ∏ n ∈ s, eFac xg n) :=
  hasProd_eFac xg_nonneg (cg_partial_le (P := 2) le_rfl)

/-- **Lemma A4(e)**, `c_{8b}` (= L8(b) step 4): for every integer `P ≥ 2`,
`c_{8b} ≤ P/(P−1) ∏_{p≤P} (1 + 1/(p(p−1)))`. -/
theorem c8b_le_c8bP {P : ℕ} (hP : 2 ≤ P) : c8b ≤ Cert.c8bP P :=
  tprod_eFac_le x8b_nonneg (c8b_partial_le hP)
/-- **Lemma A4(e)**, `c_{1/2}`: `c_{1/2} ≤ e^{2/√(P−1)} ∏_{p≤P} (1 + 1/((p−1)√p))` for `P ≥ 2`. -/
theorem chalf_le_chalfP {P : ℕ} (hP : 2 ≤ P) : chalf ≤ Cert.chalfP P :=
  tprod_eFac_le xhalf_nonneg (chalf_partial_le hP)
/-- **Lemma A4(e)**, `c_T`: `c_T ≤ e^{2/(P−1)} ∏_{p≤P} (1 + (2p−1)/(p(p−1)²))` for `P ≥ 2`. -/
theorem cT_le_cTP {P : ℕ} (hP : 2 ≤ P) : cT ≤ Cert.cTP P :=
  tprod_eFac_le xT_nonneg (cT_partial_le hP)
/-- **Lemma A4(e)**, `c_g`: `c_g ≤ e^{4/(P−1)} ∏_{p≤P} (1 + (4p−3)/(p(p−1)²))` for `P ≥ 2`. -/
theorem cg_le_cgP {P : ℕ} (hP : 2 ≤ P) : cg ≤ Cert.cgP P :=
  tprod_eFac_le xg_nonneg (cg_partial_le hP)

/-- Bridge to the certificate cut `P = 10^4` (the value is `Cert.c8b_le`). -/
theorem c8b_le_cert : c8b ≤ Cert.c8bP 10000 := c8b_le_c8bP (by norm_num)
theorem chalf_le_cert : chalf ≤ Cert.chalfP 10000 := chalf_le_chalfP (by norm_num)
theorem cT_le_cert : cT ≤ Cert.cTP 10000 := cT_le_cTP (by norm_num)
theorem cg_le_cert : cg ≤ Cert.cgP 10000 := cg_le_cgP (by norm_num)

/-- Every partial Euler product `∏_{p<M}` is at most the infinite product. -/
theorem partial_le_c8b (M : ℕ) : ∏ p ∈ Nat.primesBelow M, (1 + x8b p) ≤ c8b :=
  primesBelow_prod_le_tprod x8b_nonneg (c8b_partial_le (P := 2) le_rfl) M
theorem partial_le_chalf (M : ℕ) : ∏ p ∈ Nat.primesBelow M, (1 + xhalf p) ≤ chalf :=
  primesBelow_prod_le_tprod xhalf_nonneg (chalf_partial_le (P := 2) le_rfl) M
theorem partial_le_cT (M : ℕ) : ∏ p ∈ Nat.primesBelow M, (1 + xT p) ≤ cT :=
  primesBelow_prod_le_tprod xT_nonneg (cT_partial_le (P := 2) le_rfl) M
theorem partial_le_cg (M : ℕ) : ∏ p ∈ Nat.primesBelow M, (1 + xg p) ≤ cg :=
  primesBelow_prod_le_tprod xg_nonneg (cg_partial_le (P := 2) le_rfl) M

theorem one_le_c8b : 1 ≤ c8b := by simpa using partial_le_c8b 0
theorem one_le_chalf : 1 ≤ chalf := by simpa using partial_le_chalf 0
theorem one_le_cT : 1 ≤ cT := by simpa using partial_le_cT 0
theorem one_le_cg : 1 ≤ cg := by simpa using partial_le_cg 0

end Goldbach.Elementary
