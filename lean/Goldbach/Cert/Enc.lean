import Mathlib

/-!
# Rational enclosures (Phase 5, step 2a)

`Enc x l u` means `l ≤ x ≤ u`. The lemmas below propagate rational enclosures through
`+, −, ·, /, √, log, max, x ↦ max 0 x, x^n, x^{1/3}`; every side condition is a rational
inequality closed by `norm_num` in the generated certificates (`Goldbach/Cert/SharpBounds.lean`
etc., generator `code/numerics/lean_certs/gen_sharp.py`).

Transcendental inputs: `π` (`Real.pi_gt_d20`, `Real.pi_lt_d20`), `e = exp 1`
(`Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`), `log 2` (`Real.log_two_near_10`), the Taylor
series of `log (1 - x)` with remainder (`Real.abs_log_sub_add_sum_range_le`) and the Euler
constant (`Real.one_half_lt_eulerMascheroniConstant`,
`Real.eulerMascheroniConstant_lt_two_thirds`). No `sorry`, no `native_decide`.
-/

namespace Goldbach.Cert

open Real Finset

/-- `Enc x l u` : `l ≤ x ≤ u` (a closed rational enclosure of the real number `x`). -/
def Enc (x l u : ℝ) : Prop := l ≤ x ∧ x ≤ u

namespace Enc

variable {x y a b c d l u : ℝ}

theorem lit (q : ℝ) : Enc q q q := ⟨le_rfl, le_rfl⟩

theorem of_eq (h : x = y) (hy : Enc y l u) : Enc x l u := h ▸ hy

theorem weaken (h : Enc x a b) (hl : l ≤ a) (hu : b ≤ u) : Enc x l u :=
  ⟨hl.trans h.1, h.2.trans hu⟩

theorem nonneg (h : Enc x a b) (ha : 0 ≤ a) : 0 ≤ x := ha.trans h.1

theorem pos (h : Enc x a b) (ha : 0 < a) : 0 < x := lt_of_lt_of_le ha h.1

theorem add (hx : Enc x a b) (hy : Enc y c d) (hl : l ≤ a + c) (hu : b + d ≤ u) :
    Enc (x + y) l u :=
  ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

theorem sub (hx : Enc x a b) (hy : Enc y c d) (hl : l ≤ a - d) (hu : b - c ≤ u) :
    Enc (x - y) l u :=
  ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

theorem neg (hx : Enc x a b) (hl : l ≤ -b) (hu : -a ≤ u) : Enc (-x) l u :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Product, both factors nonnegative. -/
theorem mul_nn (hx : Enc x a b) (hy : Enc y c d) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hl : l ≤ a * c) (hu : b * d ≤ u) : Enc (x * y) l u := by
  refine ⟨hl.trans (mul_le_mul hx.1 hy.1 hc (ha.trans hx.1)), le_trans ?_ hu⟩
  exact mul_le_mul hx.2 hy.2 (hc.trans hy.1) ((ha.trans hx.1).trans hx.2)

/-- Product, `x ≥ 0` and `y ≤ 0`. -/
theorem mul_nn_np (hx : Enc x a b) (hy : Enc y c d) (ha : 0 ≤ a) (hd : d ≤ 0)
    (hl : l ≤ b * c) (hu : a * d ≤ u) : Enc (x * y) l u := by
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hy0 : y ≤ 0 := hy.2.trans hd
  constructor
  · nlinarith [hx.1, hx.2, hy.1, hy.2]
  · nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- Product, `x ≥ 0` and `y` of either sign (`c ≤ 0 ≤ d`). -/
theorem mul_nn_mixed (hx : Enc x a b) (hy : Enc y c d) (ha : 0 ≤ a) (hc : c ≤ 0) (hd : 0 ≤ d)
    (hl : l ≤ b * c) (hu : b * d ≤ u) : Enc (x * y) l u := by
  have hx0 : 0 ≤ x := ha.trans hx.1
  constructor
  · nlinarith [hx.1, hx.2, hy.1, hy.2]
  · nlinarith [hx.1, hx.2, hy.1, hy.2]

/-- Quotient, numerator `≥ 0`, denominator `> 0`. -/
theorem div_nn (hx : Enc x a b) (hy : Enc y c d) (ha : 0 ≤ a) (hc : 0 < c)
    (hl : l ≤ a / d) (hu : b / c ≤ u) : Enc (x / y) l u := by
  have hy0 : 0 < y := lt_of_lt_of_le hc hy.1
  have hd : 0 < d := lt_of_lt_of_le hy0 hy.2
  have hx0 : 0 ≤ x := ha.trans hx.1
  constructor
  · refine hl.trans ?_
    calc a / d ≤ x / d := div_le_div_of_nonneg_right hx.1 hd.le
      _ ≤ x / y := div_le_div_of_nonneg_left hx0 hy0 hy.2
  · refine le_trans ?_ hu
    calc x / y ≤ b / y := div_le_div_of_nonneg_right hx.2 hy0.le
      _ ≤ b / c := div_le_div_of_nonneg_left (hx0.trans hx.2) hc hy.1

/-- Quotient, numerator `≤ 0`, denominator `> 0`. -/
theorem div_np (hx : Enc x a b) (hy : Enc y c d) (hb : b ≤ 0) (hc : 0 < c)
    (hl : l ≤ a / c) (hu : b / d ≤ u) : Enc (x / y) l u := by
  have h := div_nn (neg hx le_rfl le_rfl) hy (by linarith) hc (le_refl (-b / d))
    (le_refl (-a / c))
  rw [neg_div] at h
  refine ⟨hl.trans ?_, le_trans ?_ hu⟩
  · have := h.2; rw [neg_div] at this; linarith
  · have := h.1; rw [neg_div] at this; linarith

theorem sqrt (hx : Enc x a b) (hl0 : 0 ≤ l) (hl : l ^ 2 ≤ a) (hu0 : 0 ≤ u) (hu : b ≤ u ^ 2) :
    Enc (Real.sqrt x) l u :=
  ⟨(Real.le_sqrt hl0 (le_trans (sq_nonneg l) (hl.trans hx.1))).2 (hl.trans hx.1),
    (Real.sqrt_le_left hu0).2 (hx.2.trans hu)⟩

theorem log (hx : Enc x a b) (ha : 0 < a) (hl : l ≤ Real.log a) (hu : Real.log b ≤ u) :
    Enc (Real.log x) l u :=
  ⟨hl.trans (Real.log_le_log ha hx.1),
    le_trans (Real.log_le_log (lt_of_lt_of_le ha hx.1) hx.2) hu⟩

theorem pow_nn (hx : Enc x a b) (ha : 0 ≤ a) (n : ℕ) (hl : l ≤ a ^ n) (hu : b ^ n ≤ u) :
    Enc (x ^ n) l u :=
  ⟨hl.trans (pow_le_pow_left₀ ha hx.1 n),
    le_trans (pow_le_pow_left₀ (ha.trans hx.1) hx.2 n) hu⟩

theorem emax (hx : Enc x a b) (hy : Enc y c d) (hl : l ≤ a) (hu1 : b ≤ u) (hu2 : d ≤ u) :
    Enc (Max.max x y) l u :=
  ⟨hl.trans (hx.1.trans (le_max_left _ _)), max_le (hx.2.trans hu1) (hy.2.trans hu2)⟩

/-- `max 0 x` for `x ≤ 0`. -/
theorem pos_of_nonpos (hx : Enc x a b) (hb : b ≤ 0) : Enc (Max.max 0 x) 0 0 := by
  have : Max.max 0 x = 0 := max_eq_left (hx.2.trans hb)
  rw [this]; exact lit 0

/-- `max 0 x` for `x ≥ 0`. -/
theorem pos_of_nonneg (hx : Enc x a b) (ha : 0 ≤ a) : Enc (Max.max 0 x) a b := by
  have : Max.max 0 x = x := max_eq_right (ha.trans hx.1)
  rw [this]; exact hx

/-- Cube root `x^{1/3}` (real power). -/
theorem cbrt (hx : Enc x a b) (hl0 : 0 ≤ l) (hl : l ^ 3 ≤ a) (hu0 : 0 ≤ u) (hu : b ≤ u ^ 3) :
    Enc (x ^ ((1 : ℝ) / 3)) l u := by
  have hx0 : 0 ≤ x := le_trans (pow_nonneg hl0 3) (hl.trans hx.1)
  have e1 : ∀ z : ℝ, 0 ≤ z → (z ^ 3) ^ ((1 : ℝ) / 3) = z := by
    intro z hz
    have := Real.pow_rpow_inv_natCast hz (n := 3) (by norm_num)
    simpa [one_div] using this
  have h3 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  constructor
  · calc l = (l ^ 3) ^ ((1 : ℝ) / 3) := (e1 l hl0).symm
      _ ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (pow_nonneg hl0 3) (hl.trans hx.1) h3
  · calc x ^ ((1 : ℝ) / 3) ≤ (u ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow hx0 (hx.2.trans hu) h3
      _ = u := e1 u hu0

end Enc

/-! ## Constants -/

/-- `π ∈ [3.14159265358979323846, 3.14159265358979323847]` (Mathlib, `Real.pi_gt_d20`,
`Real.pi_lt_d20`). -/
theorem enc_pi : Enc Real.pi (314159265358979323846 / 10 ^ 20) (314159265358979323847 / 10 ^ 20) :=
  ⟨by have := Real.pi_gt_d20; norm_num at this ⊢; linarith,
   by have := Real.pi_lt_d20; norm_num at this ⊢; linarith⟩

/-- `e ∈ [2.7182818283, 2.7182818286]` (Mathlib `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`). -/
theorem enc_e : Enc (Real.exp 1) (27182818283 / 10 ^ 10) (27182818286 / 10 ^ 10) :=
  ⟨by have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith,
   by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith⟩

/-- `1/2 < γ < 2/3` (Mathlib). -/
theorem enc_gamma : Enc Real.eulerMascheroniConstant (1 / 2) (2 / 3) :=
  ⟨Real.one_half_lt_eulerMascheroniConstant.le, Real.eulerMascheroniConstant_lt_two_thirds.le⟩

/-- `e^{-2} = (e^{-1})^2 ∈ [1/(2.7182818286)^2, 1/(2.7182818283)^2]`. -/
theorem enc_exp_neg_two :
    Enc (Real.exp (-2)) (1 / (27182818286 / 10 ^ 10) ^ 2) (1 / (27182818283 / 10 ^ 10) ^ 2) := by
  have h : Real.exp (-2) = 1 / Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]; norm_num
  rw [h]
  have he := enc_e
  have h1 : (0 : ℝ) < 27182818283 / 10 ^ 10 := by norm_num
  have hl := pow_le_pow_left₀ h1.le he.1 2
  have hu := pow_le_pow_left₀ (h1.le.trans he.1) he.2 2
  constructor
  · exact one_div_le_one_div_of_le (by positivity) hu
  · exact one_div_le_one_div_of_le (by positivity) hl

/-! ## Logarithms of positive rationals via the series of `log (1 - x)` -/

theorem log2_ge : (287209 / 414355 - 1 / 10 ^ 10 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_near_10; rw [abs_le] at this; linarith [this.1]

theorem log2_le : Real.log 2 ≤ 287209 / 414355 + 1 / 10 ^ 10 := by
  have := Real.log_two_near_10; rw [abs_le] at this; linarith [this.2]

/-- Two-sided Taylor bound of `log (1 - x)` (Mathlib `Real.abs_log_sub_add_sum_range_le`). -/
theorem log_one_sub_bounds {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤ Real.log (1 - x) ∧
    Real.log (1 - x) ≤ -(∑ i ∈ range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Lower bound of `log q` from `q ≥ 2^k (1 - x)`. -/
theorem log_ge_up {q x l : ℝ} (k n : ℕ) (hx : |x| < 1) (hq : 2 ^ k * (1 - x) ≤ q)
    (hl : l ≤ k * (287209 / 414355 - 1 / 10 ^ 10) - (∑ i ∈ range n, x ^ (i + 1) / (i + 1))
      - |x| ^ (n + 1) / (1 - |x|)) : l ≤ Real.log q := by
  have h1x : 0 < 1 - x := by have := le_abs_self x; linarith
  have hpos : 0 < 2 ^ k * (1 - x) := by positivity
  have hlog : Real.log (2 ^ k * (1 - x)) = k * Real.log 2 + Real.log (1 - x) := by
    rw [Real.log_mul (by positivity) h1x.ne', Real.log_pow]
  have := Real.log_le_log hpos hq
  have hb := (log_one_sub_bounds hx n).1
  have hk : (k : ℝ) * (287209 / 414355 - 1 / 10 ^ 10) ≤ k * Real.log 2 :=
    mul_le_mul_of_nonneg_left log2_ge (Nat.cast_nonneg k)
  linarith

/-- Upper bound of `log q` from `0 < q ≤ 2^k (1 - x)`. -/
theorem log_le_up {q x u : ℝ} (k n : ℕ) (hx : |x| < 1) (hq0 : 0 < q) (hq : q ≤ 2 ^ k * (1 - x))
    (hu : k * (287209 / 414355 + 1 / 10 ^ 10) - (∑ i ∈ range n, x ^ (i + 1) / (i + 1))
      + |x| ^ (n + 1) / (1 - |x|) ≤ u) : Real.log q ≤ u := by
  have h1x : 0 < 1 - x := by have := le_abs_self x; linarith
  have hlog : Real.log (2 ^ k * (1 - x)) = k * Real.log 2 + Real.log (1 - x) := by
    rw [Real.log_mul (by positivity) h1x.ne', Real.log_pow]
  have := Real.log_le_log hq0 hq
  have hb := (log_one_sub_bounds hx n).2
  have hk : (k : ℝ) * Real.log 2 ≤ k * (287209 / 414355 + 1 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left log2_le (Nat.cast_nonneg k)
  linarith

/-- Lower bound of `log q` from `q ≥ (1 - x) / 2^k`. -/
theorem log_ge_down {q x l : ℝ} (k n : ℕ) (hx : |x| < 1) (hq : (1 - x) / 2 ^ k ≤ q)
    (hl : l ≤ -(k * (287209 / 414355 + 1 / 10 ^ 10)) - (∑ i ∈ range n, x ^ (i + 1) / (i + 1))
      - |x| ^ (n + 1) / (1 - |x|)) : l ≤ Real.log q := by
  have h1x : 0 < 1 - x := by have := le_abs_self x; linarith
  have hpos : 0 < (1 - x) / 2 ^ k := by positivity
  have hlog : Real.log ((1 - x) / 2 ^ k) = Real.log (1 - x) - k * Real.log 2 := by
    rw [Real.log_div h1x.ne' (by positivity), Real.log_pow]
  have := Real.log_le_log hpos hq
  have hb := (log_one_sub_bounds hx n).1
  have hk : (k : ℝ) * Real.log 2 ≤ k * (287209 / 414355 + 1 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left log2_le (Nat.cast_nonneg k)
  linarith

/-- Upper bound of `log q` from `0 < q ≤ (1 - x) / 2^k`. -/
theorem log_le_down {q x u : ℝ} (k n : ℕ) (hx : |x| < 1) (hq0 : 0 < q)
    (hq : q ≤ (1 - x) / 2 ^ k)
    (hu : -(k * (287209 / 414355 - 1 / 10 ^ 10)) - (∑ i ∈ range n, x ^ (i + 1) / (i + 1))
      + |x| ^ (n + 1) / (1 - |x|) ≤ u) : Real.log q ≤ u := by
  have h1x : 0 < 1 - x := by have := le_abs_self x; linarith
  have hlog : Real.log ((1 - x) / 2 ^ k) = Real.log (1 - x) - k * Real.log 2 := by
    rw [Real.log_div h1x.ne' (by positivity), Real.log_pow]
  have := Real.log_le_log hq0 hq
  have hb := (log_one_sub_bounds hx n).2
  have hk : (k : ℝ) * (287209 / 414355 - 1 / 10 ^ 10) ≤ k * Real.log 2 :=
    mul_le_mul_of_nonneg_left log2_ge (Nat.cast_nonneg k)
  linarith

end Goldbach.Cert
