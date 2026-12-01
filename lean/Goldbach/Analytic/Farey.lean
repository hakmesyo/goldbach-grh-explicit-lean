/-
Faz 5 M5d (plan.md "M5p"). Paper §4, Lemma 4.3 (`lem:P2`, "Farey dissection"), parts (1)–(3) and the gap statement
of (4). The function `𝔐` and the rest of (4) are in `MajorArcs.lean`.

**Representation of `𝕋 = ℝ/ℤ`.** A subset of `𝕋` is represented by its preimage in `ℝ` (a `ℤ`-translation invariant
set): the arc `𝔐(q,a)` is `arc Q x = {α : ∃ k ∈ ℤ, lo ≤ α − x − k < hi}`. "The arcs partition `𝕋`" is `arc_exists`
(every `α ∈ ℝ` lies in some arc) and `arc_unique` (in only one; with `arc_unique_k` the representation
`α = x + β + k` is unique). The fundamental domain is `[−1/(Q+1), 1 − 1/(Q+1))` as in the paper's proof of (2).

**Farey points.** `F̄_Q` (`Fset Q`) is the finite set of rationals `x` with `0 ≤ x ≤ 1` and `den x ≤ Q`; a rational is
stored in lowest terms, so `x = a/q` with `a = x.num`, `q = x.den`, `(a,q) = 1`. The distinct points of `𝕋` are the
`x ∈ F̄_Q` with `x < 1` (`Fpt Q`; `1 ≤ q ≤ Q`, `a ∈ 𝒜_q`). Neighbours are taken in the increasingly ordered `F̄_Q`
(`succ`, `pred`: least element `> x`, largest element `< x`). On `𝕋` the left neighbour of `0` is `pred 1 = (Q−1)/Q`
(the arcs of `0/1` and `1/1` join), so `q₋(0) = den(pred 1)` (`= Q`, `den_pred_one`).

Results (paper numbering):
* (1) `consecutive_det`: `a′q − aq′ = 1`; `consecutive_den_add`: `q + q′ ≥ Q + 1` (consecutive `a/q < a′/q′`).
* (2) `arc_exists`, `arc_unique`, `arc_unique_k` (partition); `arc_beta_le`: `|β| ≤ 1/(q(Q+1))` on the arc.
* (3) `core_lt_arc` (`Q ≥ 2`: `δ_q < 1/(q(q+q_±))`, so the closed core lies in the interior of the arc),
  `core_subset_arc`, `core_disjoint`.
* (4), gap statement: `gap_beta`: on `𝔐(q,a) ∖ 𝔐₀(q,a)`, `δ_q < |β| ≤ 1/(q(Q+1))`.
Proofs as in the paper. No hypothesis.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic

namespace Goldbach.Analytic.Farey

open Finset

noncomputable section

/-! ## The Farey sequence `F̄_Q` -/

/-- `F̄_Q = {a/q ∈ [0,1] : 1 ≤ q ≤ Q, (a,q) = 1}` (paper §4), as rationals in lowest terms. -/
def Fset (Q : ℕ) : Finset ℚ :=
  ((range (Q + 1) ×ˢ range (Q + 1)).image fun p : ℕ × ℕ => (p.1 : ℚ) / p.2).filter
    fun x => 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ Q

theorem mem_Fset {Q : ℕ} {x : ℚ} : x ∈ Fset Q ↔ 0 ≤ x ∧ x ≤ 1 ∧ x.den ≤ Q := by
  unfold Fset
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hnum : 0 ≤ x.num := Rat.num_nonneg.2 h.1
  have hle : x.num ≤ x.den := by
    have h1 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    have h2 : (x.num : ℚ) ≤ x.den := by
      rw [h1]
      have : (0 : ℚ) ≤ x.den := by positivity
      nlinarith [h.2.1]
    exact_mod_cast h2
  rw [mem_image]
  refine ⟨(x.num.toNat, x.den), ?_, ?_⟩
  · simp only [mem_product, mem_range]
    have := h.2.2
    constructor <;> omega
  · have e : ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) := by
      have : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hnum
      exact_mod_cast this
    simp only
    rw [e]
    exact Rat.num_div_den x

theorem zero_mem {Q : ℕ} (hQ : 1 ≤ Q) : (0 : ℚ) ∈ Fset Q := mem_Fset.2 ⟨le_rfl, zero_le_one, by simpa using hQ⟩

theorem one_mem {Q : ℕ} (hQ : 1 ≤ Q) : (1 : ℚ) ∈ Fset Q := mem_Fset.2 ⟨zero_le_one, le_rfl, by simpa using hQ⟩

/-! ## Neighbours in the increasingly ordered `F̄_Q` -/

/-- The successor of `x` in `F̄_Q` (least element `> x`; `x` itself if there is none). -/
def succ (Q : ℕ) (x : ℚ) : ℚ :=
  if h : ((Fset Q).filter fun y => x < y).Nonempty then ((Fset Q).filter fun y => x < y).min' h else x

/-- The predecessor of `x` in `F̄_Q` (largest element `< x`; `x` itself if there is none). -/
def pred (Q : ℕ) (x : ℚ) : ℚ :=
  if h : ((Fset Q).filter fun y => y < x).Nonempty then ((Fset Q).filter fun y => y < x).max' h else x

theorem succ_spec {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x < 1) :
    succ Q x ∈ Fset Q ∧ x < succ Q x ∧ ∀ y ∈ Fset Q, x < y → succ Q x ≤ y := by
  have hne : ((Fset Q).filter fun y => x < y).Nonempty := ⟨1, mem_filter.2 ⟨one_mem hQ, hx⟩⟩
  unfold succ
  rw [dif_pos hne]
  have hm := min'_mem _ hne
  rw [mem_filter] at hm
  exact ⟨hm.1, hm.2, fun y hy hxy => min'_le _ _ (mem_filter.2 ⟨hy, hxy⟩)⟩

theorem pred_spec {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : 0 < x) :
    pred Q x ∈ Fset Q ∧ pred Q x < x ∧ ∀ y ∈ Fset Q, y < x → y ≤ pred Q x := by
  have hne : ((Fset Q).filter fun y => y < x).Nonempty := ⟨0, mem_filter.2 ⟨zero_mem hQ, hx⟩⟩
  unfold pred
  rw [dif_pos hne]
  have hm := max'_mem _ hne
  rw [mem_filter] at hm
  exact ⟨hm.1, hm.2, fun y hy hxy => le_max' _ _ (mem_filter.2 ⟨hy, hxy⟩)⟩

/-- `x < y` are consecutive in `F̄_Q`. -/
def Cons (Q : ℕ) (x y : ℚ) : Prop := x ∈ Fset Q ∧ y ∈ Fset Q ∧ x < y ∧ ∀ z ∈ Fset Q, x < z → y ≤ z

theorem cons_succ {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fset Q) (hx1 : x < 1) : Cons Q x (succ Q x) := by
  obtain ⟨h1, h2, h3⟩ := succ_spec hQ hx1
  exact ⟨hx, h1, h2, h3⟩

theorem cons_pred {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fset Q) (hx0 : 0 < x) : Cons Q (pred Q x) x := by
  obtain ⟨h1, h2, h3⟩ := pred_spec hQ hx0
  refine ⟨h1, hx, h2, fun z hz hpz => ?_⟩
  by_contra hzx
  push_neg at hzx
  exact absurd (h3 z hz hzx) (not_le.2 hpz)

theorem Cons.lt_one {Q : ℕ} {x y : ℚ} (h : Cons Q x y) : x < 1 :=
  lt_of_lt_of_le h.2.2.1 (mem_Fset.1 h.2.1).2.1

theorem Cons.pos {Q : ℕ} {x y : ℚ} (h : Cons Q x y) : 0 < y :=
  lt_of_le_of_lt (mem_Fset.1 h.1).1 h.2.2.1

theorem Cons.succ_eq {Q : ℕ} (hQ : 1 ≤ Q) {x y : ℚ} (h : Cons Q x y) : succ Q x = y := by
  obtain ⟨s1, s2, s3⟩ := succ_spec hQ h.lt_one
  exact le_antisymm (s3 y h.2.1 h.2.2.1) (h.2.2.2 _ s1 s2)

theorem Cons.pred_eq {Q : ℕ} (hQ : 1 ≤ Q) {x y : ℚ} (h : Cons Q x y) : pred Q y = x := by
  obtain ⟨p1, p2, p3⟩ := pred_spec hQ h.pos
  refine le_antisymm ?_ (p3 x h.1 h.2.2.1)
  by_contra hc
  push_neg at hc
  exact absurd (h.2.2.2 _ p1 hc) (not_le.2 p2)

/-! ## Lemma 4.3 (P2)(1) -/

/-- **Lemma 4.3(1), both statements**: if `a/q < a′/q′` are consecutive in `F̄_Q`, then `a′q − aq′ = 1` and
`q + q′ ≥ Q + 1`. -/
theorem consecutive {Q : ℕ} {x y : ℚ} (h : Cons Q x y) :
    y.num * (x.den : ℤ) - x.num * (y.den : ℤ) = 1 ∧ Q + 1 ≤ x.den + y.den := by
  obtain ⟨hxF, hyF, hxy, hmin⟩ := h
  obtain ⟨hx0, -, hxQ⟩ := mem_Fset.1 hxF
  obtain ⟨-, hy1, hyQ⟩ := mem_Fset.1 hyF
  have hq : (0 : ℤ) < x.den := by exact_mod_cast x.den_pos
  have hq' : (0 : ℤ) < y.den := by exact_mod_cast y.den_pos
  have hqQ : (x.den : ℤ) ≤ Q := by exact_mod_cast hxQ
  have hq'Q : (y.den : ℤ) ≤ Q := by exact_mod_cast hyQ
  have hxe : x = (x.num : ℚ) / (x.den : ℤ) := by rw [Int.cast_natCast]; exact (Rat.num_div_den x).symm
  have hye : y = (y.num : ℚ) / (y.den : ℤ) := by rw [Int.cast_natCast]; exact (Rat.num_div_den y).symm
  set a : ℤ := x.num with ha
  set q : ℤ := (x.den : ℤ) with hqdef
  set a' : ℤ := y.num with ha'
  set q' : ℤ := (y.den : ℤ) with hq'def
  have hqQ' : (0 : ℚ) < q := by exact_mod_cast hq
  have hq'Q' : (0 : ℚ) < q' := by exact_mod_cast hq'
  -- `a < q` (since `x < 1`)
  have haq : a < q := by
    have h1 : x < 1 := lt_of_lt_of_le hxy hy1
    rw [hxe, div_lt_one hqQ'] at h1
    exact_mod_cast h1
  -- `D₁ = a′q − aq′ ≥ 1`
  have hD1 : 0 < a' * q - a * q' := by
    have h1 := hxy
    rw [hxe, hye, div_lt_div_iff₀ hqQ' hq'Q'] at h1
    have : a * q' < a' * q := by exact_mod_cast h1
    linarith
  -- Bézout: `X₀ q − a Y₀ = 1`
  have hg : Int.gcd q a = 1 := by
    have := x.reduced
    rw [Int.gcd, hqdef, Int.natAbs_natCast]
    exact Nat.Coprime.symm this
  have hbez : q * Int.gcdA q a + a * Int.gcdB q a = 1 := by
    have := Int.gcd_eq_gcd_ab q a
    rw [hg] at this
    exact_mod_cast this.symm
  set X0 : ℤ := Int.gcdA q a
  set Y0 : ℤ := -Int.gcdB q a
  set k : ℤ := ((Q : ℤ) - Y0) / q
  set Yv : ℤ := Y0 + q * k with hYv
  set Xv : ℤ := X0 + a * k with hXv
  have hXY : Xv * q - a * Yv = 1 := by
    have : Xv * q - a * Yv = q * X0 + a * Int.gcdB q a := by simp only [hXv, hYv, Y0]; ring
    rw [this, hbez]
  have hmod := Int.emod_add_mul_ediv ((Q : ℤ) - Y0) q
  have hm0 := Int.emod_nonneg ((Q : ℤ) - Y0) hq.ne'
  have hm1 := Int.emod_lt_of_pos ((Q : ℤ) - Y0) hq
  have hYvQ : Yv ≤ Q := by simp only [hYv]; linarith
  have hYvlow : (Q : ℤ) - q < Yv := by simp only [hYv]; linarith
  have hYv1 : 1 ≤ Yv := by linarith
  have hXvYv : Xv ≤ Yv := by
    have h1 : Xv * q ≤ Yv * q := by nlinarith
    exact le_of_mul_le_mul_right h1 hq
  have hYvQ' : (0 : ℚ) < Yv := by exact_mod_cast (by linarith : (0 : ℤ) < Yv)
  -- the fraction `z = Xv/Yv` lies in `F̄_Q` and `z > x`
  set z : ℚ := (Xv : ℚ) / Yv with hz
  have hxz : x < z := by
    rw [hxe, hz, div_lt_div_iff₀ hqQ' hYvQ']
    have : a * Yv < Xv * q := by linarith
    exact_mod_cast this
  have hzF : z ∈ Fset Q := by
    refine mem_Fset.2 ⟨le_trans hx0 hxz.le, ?_, ?_⟩
    · rw [hz, div_le_one hYvQ']; exact_mod_cast hXvYv
    · have hd : (z.den : ℤ) ∣ Yv := by
        have := Rat.den_dvd Xv Yv
        rwa [Rat.divInt_eq_div] at this
      have := Int.le_of_dvd (by linarith) hd
      exact_mod_cast this.trans hYvQ
  have hyz : y ≤ z := hmin z hzF hxz
  -- `D₂ = Xv q′ − a′ Yv ≥ 0`, and `q′ = q D₂ + Yv D₁`
  have hD2 : 0 ≤ Xv * q' - a' * Yv := by
    have h1 := hyz
    rw [hye, hz, div_le_div_iff₀ hq'Q' hYvQ'] at h1
    have : a' * Yv ≤ Xv * q' := by exact_mod_cast h1
    linarith
  have hid : q' = q * (Xv * q' - a' * Yv) + Yv * (a' * q - a * q') := by
    linear_combination (-q') * hXY
  have hD2z : Xv * q' - a' * Yv = 0 := by
    by_contra hne
    have h1 : 1 ≤ Xv * q' - a' * Yv := by omega
    have : q + Yv ≤ q' := by nlinarith
    linarith
  rw [hD2z, mul_zero, zero_add] at hid
  -- `D₁ ∣ a′` and `D₁ ∣ q′`, hence `D₁ = 1`
  have ha'e : a' = Xv * (a' * q - a * q') := by
    have h1 : Yv * a' = Yv * (Xv * (a' * q - a * q')) := by
      have : Xv * q' = a' * Yv := by linarith
      calc Yv * a' = Xv * q' := by linarith
        _ = Xv * (Yv * (a' * q - a * q')) := by rw [← hid]
        _ = Yv * (Xv * (a' * q - a * q')) := by ring
    exact mul_left_cancel₀ (by linarith : Yv ≠ 0) h1
  have hgy : Int.gcd a' q' = 1 := by
    rw [Int.gcd, hq'def, Int.natAbs_natCast]
    exact y.reduced
  have hdvd : a' * q - a * q' ∣ (Int.gcd a' q' : ℤ) :=
    Int.dvd_coe_gcd ⟨Xv, by rw [mul_comm]; exact ha'e⟩ ⟨Yv, by rw [mul_comm]; exact hid⟩
  rw [hgy, Nat.cast_one] at hdvd
  have hD1one : a' * q - a * q' = 1 := Int.eq_one_of_dvd_one hD1.le hdvd
  refine ⟨hD1one, ?_⟩
  rw [hD1one, mul_one] at hid
  have : (Q : ℤ) + 1 ≤ q + q' := by rw [hid]; linarith
  have h2 : ((Q + 1 : ℕ) : ℤ) ≤ ((x.den + y.den : ℕ) : ℤ) := by push_cast; exact this
  exact_mod_cast h2

/-- **Lemma 4.3(1)**: consecutive `a/q < a′/q′` in `F̄_Q` satisfy `a′q − aq′ = 1`. -/
theorem consecutive_det {Q : ℕ} {x y : ℚ} (h : Cons Q x y) :
    y.num * (x.den : ℤ) - x.num * (y.den : ℤ) = 1 := (consecutive h).1

/-- **Lemma 4.3(1)**: consecutive `a/q < a′/q′` in `F̄_Q` satisfy `q + q′ ≥ Q + 1`. -/
theorem consecutive_den_add {Q : ℕ} {x y : ℚ} (h : Cons Q x y) : Q + 1 ≤ x.den + y.den := (consecutive h).2

/-- The left neighbour of `1/1` is `(Q−1)/Q`: its denominator is `Q`. -/
theorem den_pred_one {Q : ℕ} (hQ : 1 ≤ Q) : (pred Q 1).den = Q := by
  have hc := cons_pred hQ (one_mem hQ) one_pos
  have h1 := consecutive_den_add hc
  have h2 := (mem_Fset.1 hc.1).2.2
  simp only [Rat.den_one] at h1
  omega

/-- For consecutive `a/q < a′/q′` and `Q ≥ 2`: `q + q′ < 2Q` (proof of Lemma 4.3(3)). -/
theorem cons_den_add_lt {Q : ℕ} (hQ : 2 ≤ Q) {x y : ℚ} (h : Cons Q x y) : x.den + y.den < 2 * Q := by
  have hx := (mem_Fset.1 h.1).2.2
  have hy := (mem_Fset.1 h.2.1).2.2
  by_contra hc
  have hxQ : x.den = Q := by omega
  have hyQ : y.den = Q := by omega
  have hd := consecutive_det h
  rw [hxQ, hyQ] at hd
  have h1 : (Q : ℤ) * (y.num - x.num) = 1 := by linear_combination hd
  have := Int.eq_one_of_mul_eq_one_right (by positivity) h1
  omega

/-! ## Arcs (Lemma 4.3(2)) -/

/-- The distinct points of `𝕋` in `F̄_Q`: `x ∈ F̄_Q` with `x < 1`. -/
def Fpt (Q : ℕ) : Finset ℚ := (Fset Q).filter (· < 1)

theorem mem_Fpt {Q : ℕ} {x : ℚ} : x ∈ Fpt Q ↔ x ∈ Fset Q ∧ x < 1 := mem_filter

/-- `q₊`: the denominator of the right neighbour. -/
def qplus (Q : ℕ) (x : ℚ) : ℕ := (succ Q x).den

/-- `q₋`: the denominator of the left neighbour on `𝕋` (for `0`, the neighbour `(Q−1)/Q` of `1/1`). -/
def qminus (Q : ℕ) (x : ℚ) : ℕ := if x = 0 then (pred Q 1).den else (pred Q x).den

/-- Lower end `−1/(q(q+q₋))` of the arc `𝔐(q,a)` (in `β`). -/
def lo (Q : ℕ) (x : ℚ) : ℝ := -(1 / ((x.den : ℝ) * ((x.den : ℝ) + qminus Q x)))

/-- Upper end `1/(q(q+q₊))` of the arc `𝔐(q,a)` (in `β`, excluded). -/
def hi (Q : ℕ) (x : ℚ) : ℝ := 1 / ((x.den : ℝ) * ((x.den : ℝ) + qplus Q x))

/-- **The arc `𝔐(q,a) = {a/q + β : −1/(q(q+q₋)) ≤ β < 1/(q(q+q₊))}` of `𝕋`**, as a `ℤ`-invariant subset of `ℝ`. -/
def arc (Q : ℕ) (x : ℚ) : Set ℝ := {α | ∃ k : ℤ, lo Q x ≤ α - x - k ∧ α - x - k < hi Q x}

/-- `δ_q = 1/(2qQ)`. -/
def delta (Q q : ℕ) : ℝ := 1 / (2 * (q : ℝ) * Q)

/-- **The core `𝔐₀(q,a) = {a/q + β : |β| ≤ δ_q}`** of `𝕋`, as a `ℤ`-invariant subset of `ℝ`. -/
def core (Q : ℕ) (x : ℚ) : Set ℝ := {α | ∃ k : ℤ, |α - x - k| ≤ delta Q x.den}

lemma den_pos_real (x : ℚ) : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos

lemma hi_pos (Q : ℕ) (x : ℚ) : 0 < hi Q x := by
  unfold hi; have := den_pos_real x; positivity

lemma lo_neg (Q : ℕ) (x : ℚ) : lo Q x < 0 := by
  unfold lo; have := den_pos_real x; have : (0 : ℝ) < 1 / ((x.den : ℝ) * ((x.den : ℝ) + qminus Q x)) := by
    positivity
  linarith

/-- For consecutive `x < y`: `x + 1/(q(q+q′)) = y − 1/(q′(q+q′))` (both are the mediant; uses (1)). -/
theorem cons_mid {Q : ℕ} {x y : ℚ} (h : Cons Q x y) :
    (x : ℝ) + 1 / ((x.den : ℝ) * ((x.den : ℝ) + y.den)) =
      (y : ℝ) - 1 / ((y.den : ℝ) * ((x.den : ℝ) + y.den)) := by
  have hd : (y.num : ℝ) * x.den - x.num * y.den = 1 := by
    have := consecutive_det h
    exact_mod_cast this
  have hq := den_pos_real x
  have hq' := den_pos_real y
  rw [Rat.cast_def x, Rat.cast_def y]
  field_simp
  linear_combination (-((x.den : ℝ) + y.den)) * hd

/-- Left end of the arc of `x ≠ 0` = right end of the arc of `pred x`. -/
theorem lo_eq_hi_pred {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) (hx0 : x ≠ 0) :
    (x : ℝ) + lo Q x = (pred Q x : ℝ) + hi Q (pred Q x) := by
  have hxF := (mem_Fpt.1 hx).1
  have hpos : 0 < x := lt_of_le_of_ne (mem_Fset.1 hxF).1 (Ne.symm hx0)
  have hc := cons_pred hQ hxF hpos
  have hm := cons_mid hc
  have hs : succ Q (pred Q x) = x := hc.succ_eq hQ
  unfold lo hi qminus qplus
  rw [if_neg hx0, hs, hm, add_comm ((x.den : ℝ)) _]
  ring

/-- The arc of `(Q−1)/Q = pred 1` ends at `1 − 1/(Q+1) = 1 + lo(0)`. -/
theorem hi_pred_one {Q : ℕ} (hQ : 1 ≤ Q) :
    (pred Q 1 : ℝ) + hi Q (pred Q 1) = 1 + lo Q 0 := by
  have hc := cons_pred hQ (one_mem hQ) one_pos
  have hm := cons_mid hc
  have hs : succ Q (pred Q 1) = 1 := hc.succ_eq hQ
  have hd := den_pred_one hQ
  unfold hi lo qplus qminus
  rw [hs, hm, if_pos rfl, hd]
  simp
  ring

/-- `x + hi x < succ x`. -/
theorem hi_lt_succ {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) :
    (x : ℝ) + hi Q x < (succ Q x : ℝ) := by
  have hc := cons_succ hQ (mem_Fpt.1 hx).1 (mem_Fpt.1 hx).2
  have hm := cons_mid hc
  unfold hi qplus
  rw [hm]
  have := den_pos_real (succ Q x)
  have := den_pos_real x
  have : (0 : ℝ) < 1 / (((succ Q x).den : ℝ) * ((x.den : ℝ) + (succ Q x).den)) := by positivity
  linarith

/-- Every arc lies in the fundamental domain `[lo(0), 1 + lo(0)) = [−1/(Q+1), 1 − 1/(Q+1))`. -/
theorem arc_in_domain {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) :
    lo Q 0 ≤ (x : ℝ) + lo Q x ∧ (x : ℝ) + hi Q x ≤ 1 + lo Q 0 := by
  have hxF := (mem_Fpt.1 hx).1
  have hx1 := (mem_Fpt.1 hx).2
  constructor
  · by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [lo_eq_hi_pred hQ hx hx0]
      have hpos : 0 < x := lt_of_le_of_ne (mem_Fset.1 hxF).1 (Ne.symm hx0)
      have hp0 : (0 : ℝ) ≤ (pred Q x : ℝ) := by exact_mod_cast (mem_Fset.1 (pred_spec hQ hpos).1).1
      linarith [hi_pos Q (pred Q x), lo_neg Q 0]
  · obtain ⟨p1, p2, p3⟩ := pred_spec hQ (one_pos : (0 : ℚ) < 1)
    have hxp : x ≤ pred Q 1 := p3 x hxF hx1
    rcases eq_or_lt_of_le hxp with h | h
    · rw [h, hi_pred_one hQ]
    · have hsx : succ Q x ≤ pred Q 1 := (succ_spec hQ hx1).2.2 _ p1 h
      have h1 := hi_lt_succ hQ hx
      have h2 : (succ Q x : ℝ) ≤ (pred Q 1 : ℝ) := by exact_mod_cast hsx
      have h3 := hi_pos Q (pred Q 1)
      have h4 := hi_pred_one hQ
      linarith

/-- For `x < x′` in `Fpt`, the arc of `x` ends before the arc of `x′` starts. -/
theorem arc_sep {Q : ℕ} (hQ : 1 ≤ Q) {x x' : ℚ} (hx : x ∈ Fpt Q) (hx' : x' ∈ Fpt Q) (hlt : x < x') :
    (x : ℝ) + hi Q x ≤ (x' : ℝ) + lo Q x' := by
  have hxF := (mem_Fpt.1 hx).1
  have hx'F := (mem_Fpt.1 hx').1
  have hx'0 : x' ≠ 0 := ne_of_gt (lt_of_le_of_lt (mem_Fset.1 hxF).1 hlt)
  have hpos : 0 < x' := lt_of_le_of_lt (mem_Fset.1 hxF).1 hlt
  rw [lo_eq_hi_pred hQ hx' hx'0]
  obtain ⟨p1, p2, p3⟩ := pred_spec hQ hpos
  have hxp : x ≤ pred Q x' := p3 x hxF hlt
  rcases eq_or_lt_of_le hxp with h | h
  · rw [h]
  · have hsx : succ Q x ≤ pred Q x' := (succ_spec hQ (mem_Fpt.1 hx).2).2.2 _ p1 h
    have h1 := hi_lt_succ hQ hx
    have h2 : (succ Q x : ℝ) ≤ (pred Q x' : ℝ) := by exact_mod_cast hsx
    linarith [hi_pos Q (pred Q x')]

/-- **Lemma 4.3(2), the arcs cover `𝕋`.** -/
theorem arc_exists {Q : ℕ} (hQ : 1 ≤ Q) (α : ℝ) : ∃ x ∈ Fpt Q, α ∈ arc Q x := by
  set k : ℤ := ⌊α - lo Q 0⌋
  set α' : ℝ := α - k
  have hk1 : lo Q 0 ≤ α' := by have := Int.floor_le (α - lo Q 0); simp only [α']; linarith
  have hk2 : α' < 1 + lo Q 0 := by have := Int.lt_floor_add_one (α - lo Q 0); simp only [α']; linarith
  have h0 : (0 : ℚ) ∈ Fpt Q := mem_Fpt.2 ⟨zero_mem hQ, one_pos⟩
  set S := (Fpt Q).filter fun y : ℚ => (y : ℝ) + lo Q y ≤ α'
  have hS : S.Nonempty := ⟨0, mem_filter.2 ⟨h0, by simpa using hk1⟩⟩
  set x := S.max' hS
  have hxS := max'_mem S hS
  rw [mem_filter] at hxS
  obtain ⟨hx, hxlo⟩ := hxS
  refine ⟨x, hx, k, by linarith, ?_⟩
  by_contra hc
  push_neg at hc
  have hx1 := (mem_Fpt.1 hx).2
  obtain ⟨s1, s2, s3⟩ := succ_spec hQ hx1
  have hcons := cons_succ hQ (mem_Fpt.1 hx).1 hx1
  by_cases hs1 : succ Q x < 1
  · have hsF : succ Q x ∈ Fpt Q := mem_Fpt.2 ⟨s1, hs1⟩
    have hs0 : succ Q x ≠ 0 := ne_of_gt (lt_of_le_of_lt (mem_Fset.1 (mem_Fpt.1 hx).1).1 s2)
    have he := lo_eq_hi_pred hQ hsF hs0
    rw [hcons.pred_eq hQ] at he
    have hmem : succ Q x ∈ S := mem_filter.2 ⟨hsF, by rw [he]; linarith⟩
    exact absurd (le_max' S _ hmem) (not_le.2 s2)
  · have hs1' : succ Q x = 1 := le_antisymm (mem_Fset.1 s1).2.1 (not_lt.1 hs1)
    have hp : pred Q 1 = x := by rw [← hs1']; exact hcons.pred_eq hQ
    have := hi_pred_one hQ
    rw [hp] at this
    linarith

/-- **Lemma 4.3(2), the arcs are disjoint** (representation `α = x + β + k`: `x` and `k` are unique). -/
theorem arc_unique_k {Q : ℕ} (hQ : 1 ≤ Q) {x x' : ℚ} (hx : x ∈ Fpt Q) (hx' : x' ∈ Fpt Q) {α : ℝ} {k k' : ℤ}
    (h1 : lo Q x ≤ α - x - k) (h2 : α - x - k < hi Q x) (h1' : lo Q x' ≤ α - x' - k')
    (h2' : α - x' - k' < hi Q x') : x = x' ∧ k = k' := by
  have d := arc_in_domain hQ hx
  have d' := arc_in_domain hQ hx'
  have hkk : k = k' := by
    have hlt1 : ((k' : ℝ) - k) < 1 := by linarith
    have hlt2 : ((k : ℝ) - k') < 1 := by linarith
    have a1 : k' - k < 1 := by exact_mod_cast hlt1
    have a2 : k - k' < 1 := by exact_mod_cast hlt2
    omega
  subst hkk
  refine ⟨?_, rfl⟩
  rcases lt_trichotomy x x' with h | h | h
  · have := arc_sep hQ hx hx' h; linarith
  · exact h
  · have := arc_sep hQ hx' hx h; linarith

/-- **Lemma 4.3(2), the arcs are disjoint.** -/
theorem arc_unique {Q : ℕ} (hQ : 1 ≤ Q) {x x' : ℚ} (hx : x ∈ Fpt Q) (hx' : x' ∈ Fpt Q) {α : ℝ}
    (h : α ∈ arc Q x) (h' : α ∈ arc Q x') : x = x' := by
  obtain ⟨k, h1, h2⟩ := h
  obtain ⟨k', h1', h2'⟩ := h'
  exact (arc_unique_k hQ hx hx' h1 h2 h1' h2').1

/-- `q + q₋ ≥ Q + 1` (for `0`: `1 + Q`). -/
theorem den_add_qminus {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) : Q + 1 ≤ x.den + qminus Q x := by
  unfold qminus
  by_cases hx0 : x = 0
  · rw [if_pos hx0, den_pred_one hQ, hx0]; simp
  · rw [if_neg hx0]
    have hxF := (mem_Fpt.1 hx).1
    have hpos : 0 < x := lt_of_le_of_ne (mem_Fset.1 hxF).1 (Ne.symm hx0)
    have := consecutive_den_add (cons_pred hQ hxF hpos)
    omega

/-- `q + q₊ ≥ Q + 1`. -/
theorem den_add_qplus {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) : Q + 1 ≤ x.den + qplus Q x :=
  consecutive_den_add (cons_succ hQ (mem_Fpt.1 hx).1 (mem_Fpt.1 hx).2)

/-- **Lemma 4.3(2), last statement**: on the arc, `|β| ≤ 1/(q(Q+1))`. -/
theorem arc_beta_le {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) {β : ℝ} (h1 : lo Q x ≤ β)
    (h2 : β < hi Q x) : |β| ≤ 1 / ((x.den : ℝ) * ((Q : ℝ) + 1)) := by
  have hq := den_pos_real x
  have hp : ((Q : ℝ) + 1) ≤ (x.den : ℝ) + qplus Q x := by exact_mod_cast den_add_qplus hQ hx
  have hm : ((Q : ℝ) + 1) ≤ (x.den : ℝ) + qminus Q x := by exact_mod_cast den_add_qminus hQ hx
  have hQ1 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have ehi : hi Q x ≤ 1 / ((x.den : ℝ) * ((Q : ℝ) + 1)) := by
    unfold hi
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hp hq.le)
  have elo : -(1 / ((x.den : ℝ) * ((Q : ℝ) + 1))) ≤ lo Q x := by
    unfold lo
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hm hq.le))
  rw [abs_le]
  constructor <;> linarith

/-! ## Cores (Lemma 4.3(3)) -/

/-- **Lemma 4.3(3)**: for `Q ≥ 2`, `δ_q < 1/(q(q+q₊))` and `δ_q < 1/(q(q+q₋))`, i.e. the closed core
`[a/q − δ_q, a/q + δ_q]` lies in the interior `(a/q + lo, a/q + hi)` of the arc. -/
theorem core_lt_arc {Q : ℕ} (hQ : 2 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) :
    delta Q x.den < hi Q x ∧ lo Q x < -delta Q x.den := by
  have hQ1 : 1 ≤ Q := le_trans (by norm_num) hQ
  have hxF := (mem_Fpt.1 hx).1
  have hq := den_pos_real x
  have hQp : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hp : x.den + qplus Q x < 2 * Q := cons_den_add_lt hQ (cons_succ hQ1 hxF (mem_Fpt.1 hx).2)
  have hm : x.den + qminus Q x < 2 * Q := by
    unfold qminus
    by_cases hx0 : x = 0
    · rw [if_pos hx0, den_pred_one hQ1, hx0]; simp; omega
    · rw [if_neg hx0]
      have hpos : 0 < x := lt_of_le_of_ne (mem_Fset.1 hxF).1 (Ne.symm hx0)
      have := cons_den_add_lt hQ (cons_pred hQ1 hxF hpos)
      omega
  have hp' : (x.den : ℝ) + qplus Q x < 2 * Q := by exact_mod_cast hp
  have hm' : (x.den : ℝ) + qminus Q x < 2 * Q := by exact_mod_cast hm
  have hpp : (0 : ℝ) < (x.den : ℝ) + qplus Q x := by positivity
  have hmm : (0 : ℝ) < (x.den : ℝ) + qminus Q x := by positivity
  unfold delta hi lo
  constructor
  · rw [show 2 * (x.den : ℝ) * Q = (x.den : ℝ) * (2 * Q) by ring]
    exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hp' hq)
  · rw [neg_lt_neg_iff, show 2 * (x.den : ℝ) * Q = (x.den : ℝ) * (2 * Q) by ring]
    exact one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hm' hq)

/-- The core lies in the arc (`Q ≥ 2`). -/
theorem core_subset_arc {Q : ℕ} (hQ : 2 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) {β : ℝ}
    (hβ : |β| ≤ delta Q x.den) : lo Q x ≤ β ∧ β < hi Q x := by
  obtain ⟨h1, h2⟩ := core_lt_arc hQ hx
  rw [abs_le] at hβ
  constructor <;> linarith [hβ.1, hβ.2]

/-- **Lemma 4.3(3)**: the cores are pairwise disjoint (`Q ≥ 2`). -/
theorem core_disjoint {Q : ℕ} (hQ : 2 ≤ Q) {x x' : ℚ} (hx : x ∈ Fpt Q) (hx' : x' ∈ Fpt Q) {α : ℝ}
    (h : α ∈ core Q x) (h' : α ∈ core Q x') : x = x' := by
  have hQ1 : 1 ≤ Q := le_trans (by norm_num) hQ
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  obtain ⟨a1, a2⟩ := core_subset_arc hQ hx hk
  obtain ⟨b1, b2⟩ := core_subset_arc hQ hx' hk'
  exact (arc_unique_k hQ1 hx hx' a1 a2 b1 b2).1

/-! ## Lemma 4.3(4), gap statement -/

/-- **Lemma 4.3(4), last statement**: if `α = a/q + β ∈ 𝔐(q,a) ∖ 𝔐₀(q,a)` then `δ_q < |β| ≤ 1/(q(Q+1))`. -/
theorem gap_beta {Q : ℕ} (hQ : 1 ≤ Q) {x : ℚ} (hx : x ∈ Fpt Q) {β : ℝ} (h1 : lo Q x ≤ β) (h2 : β < hi Q x)
    (hgap : ¬ |β| ≤ delta Q x.den) : delta Q x.den < |β| ∧ |β| ≤ 1 / ((x.den : ℝ) * ((Q : ℝ) + 1)) :=
  ⟨not_le.1 hgap, arc_beta_le hQ hx h1 h2⟩

end

end Goldbach.Analytic.Farey
