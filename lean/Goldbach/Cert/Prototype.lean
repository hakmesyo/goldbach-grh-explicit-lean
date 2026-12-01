import Mathlib

/-!
# Numerical certificates — prototypes (Phase 5, step 1)

Three easy numerical certificates for the constant `C` of Theorem A
(`code/notes/lemmas_4c_part3.md` §9.2 box; values from
`results/4d_C/20261126-221304/metrics.json`). No `sorry`, no `native_decide`; only
`norm_num`, Mathlib's Taylor bound `Real.exp_bound'` and elementary order lemmas.

* `F1_le`: `F1 = 1/(1 − b^{−1/2}) ≤ 196646464807/10^11` for `b = 207/50`
  (metrics `result.F1[1]`).
* `m_b_ge`: `m_b(λ) = min(4/b² e^{−2/(bλ)}, 4 e^{−2/λ}) ≥ 94247443667/10^12` for
  `b = 207/50, λ = 667/1250` (metrics `result.m_b[0]`), both branches; hence
  `F3 = 1/m_b ≤ 10^12/94247443667`.
* `C_formula_*`: rational arithmetic of the boxed formula
  `C = F1·F2·(1−η_*)^{−2}·F3·K⁺_* + N_*/(2X₀^{1/2}(log X₀)^3)` from rational upper bounds of the
  factors. With the 12-decimal bounds reported in metrics.json the composed bound is
  `≤ 5.1222` but **not** `≤ 25610976263/5000000000` (both proved below): the reported rounded
  factor bounds are too coarse to certify the last digits of the 4d upper bound.
  **Sürüm 1.0 (geçersiz, Sürüm 1.1):** Theorem A was stated with `C = 51222/10000 = 5.1222`.
  Since definitions.md Sürüm 1.1 (user decision 2026-11-26) the constant of `TheoremA_final` is
  `C = 513/100 = 5.13`; the lemmas below that compare with `51222/10000` remain true and are
  used as intermediate steps (`5.1222 ≤ 5.13`) by the link theorems in
  `Goldbach/TheoremA.lean` (`C_formula_reported_le_C_A`, `C_le_C_A_of_factor_bounds`).
-/

namespace Goldbach.Cert

open Real

/-! ## Generic Taylor lemma -/

/-- Lower bound for `exp (-y)` from an upper bound `U` of the Taylor majorant of `exp y`
(`Real.exp_bound'`, valid for `0 ≤ y ≤ 1`). -/
theorem one_div_le_exp_neg {y U : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (n : ℕ) (hn : 0 < n)
    (hU : (∑ m ∈ Finset.range n, y ^ m / m.factorial) + y ^ n * (n + 1) / (n.factorial * n) ≤ U) :
    1 / U ≤ Real.exp (-y) := by
  have hexp : Real.exp y ≤ U := (Real.exp_bound' h0 h1 hn).trans hU
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos y) hexp

/-! ## Certificate 1: F1 for b = 207/50 -/

/-- `b^{−1/2} = 1/√b` for `b ≥ 0`. -/
theorem rpow_neg_half {b : ℝ} (hb : 0 ≤ b) : b ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt b := by
  rw [Real.rpow_neg hb, Real.sqrt_eq_rpow, inv_eq_one_div]

/-- `F1(b) = 1/(1 − b^{−1/2})` (lemmas_4c_part3.md §9.2), with `b^{−1/2}` the real power. -/
noncomputable def F1 (b : ℝ) : ℝ := 1 / (1 - b ^ (-(1 / 2 : ℝ)))

/-- `F1(207/50) ≤ 196646464807/100000000000 = 1.96646464807`
(metrics.json → `result.F1`, upper end). Reduction: `F1 = s/(s−1)` with `s = √b`, and
`s ≥ U/(U−1)` follows from `b ≥ (U/(U−1))^2`, a rational inequality. -/
theorem F1_le : F1 (207 / 50) ≤ 196646464807 / 100000000000 := by
  have hb : (0 : ℝ) ≤ 207 / 50 := by norm_num
  have hrw := rpow_neg_half hb
  unfold F1
  rw [hrw]
  have hs : (196646464807 / 96646464807 : ℝ) ≤ Real.sqrt (207 / 50) := by
    rw [Real.le_sqrt (by norm_num) hb]
    norm_num
  have hspos : (0 : ℝ) < Real.sqrt (207 / 50) := lt_of_lt_of_le (by norm_num) hs
  have hinv : 1 / Real.sqrt (207 / 50) ≤ 96646464807 / 196646464807 := by
    rw [div_le_div_iff₀ hspos (by norm_num)]
    nlinarith
  have hden : (100000000000 / 196646464807 : ℝ) ≤ 1 - 1 / Real.sqrt (207 / 50) := by
    linarith
  calc 1 / (1 - 1 / Real.sqrt (207 / 50))
      ≤ 1 / (100000000000 / 196646464807 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) hden
    _ = 196646464807 / 100000000000 := by norm_num

/-! ## Certificate 2: m_b for b = 207/50, λ = 667/1250 -/

/-- `m_b(λ) = min(4/b² · e^{−2/(bλ)}, 4 e^{−2/λ})` (lemmas_4c_part3.md §9.2, lemmas_4b P7). -/
noncomputable def m_b (b lam : ℝ) : ℝ :=
  min (4 / b ^ 2 * Real.exp (-2 / (b * lam))) (4 * Real.exp (-2 / lam))

/-- Upper bound of `exp(625/1334)` by the Taylor majorant with 16 terms
(`625/1334 = (2/λ)/8`, `λ = 667/1250`). -/
theorem exp_neg_y2_ge :
    1 / (7988105753907660336138121 / 5000000000000000000000000 : ℝ) ≤
      Real.exp (-(625 / 1334)) := by
  apply one_div_le_exp_neg (by norm_num) (by norm_num) 16 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- The active branch: `4 e^{−2/λ} ≥ 94247443667/10^12` for `λ = 667/1250`
(metrics.json → `result.m_b` lower end, `result.m_b_active = "4 e^{-2/lam}"`).
`e^{−2/λ} = (e^{−625/1334})^8`. -/
theorem branch2_ge :
    (94247443667 / 1000000000000 : ℝ) ≤ 4 * Real.exp (-2 / (667 / 1250)) := by
  have h8 : Real.exp (-2 / (667 / 1250 : ℝ)) = Real.exp (-(625 / 1334)) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h8]
  have hpos : (0 : ℝ) ≤ 1 / (7988105753907660336138121 / 5000000000000000000000000 : ℝ) := by
    norm_num
  have hp := pow_le_pow_left₀ hpos exp_neg_y2_ge 8
  calc (94247443667 / 1000000000000 : ℝ)
      ≤ 4 * (1 / (7988105753907660336138121 / 5000000000000000000000000 : ℝ)) ^ 8 := by
        norm_num
    _ ≤ 4 * Real.exp (-(625 / 1334)) ^ 8 := by linarith

/-- Upper bound of `exp(62500/138069)` (10 Taylor terms); `62500/138069 = (2/(bλ))/2`. -/
theorem exp_neg_y1_ge :
    1 / (786254328341 / 500000000000 : ℝ) ≤ Real.exp (-(62500 / 138069)) := by
  apply one_div_le_exp_neg (by norm_num) (by norm_num) 10 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- The other branch: `4/b² e^{−2/(bλ)} ≥ 94247443667/10^12` (it is ≈ 0.0943785). -/
theorem branch1_ge :
    (94247443667 / 1000000000000 : ℝ) ≤
      4 / (207 / 50) ^ 2 * Real.exp (-2 / ((207 / 50) * (667 / 1250))) := by
  have h2 : Real.exp (-2 / ((207 / 50 : ℝ) * (667 / 1250))) =
      Real.exp (-(62500 / 138069)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  have hpos : (0 : ℝ) ≤ 1 / (786254328341 / 500000000000 : ℝ) := by norm_num
  have hp := pow_le_pow_left₀ hpos exp_neg_y1_ge 2
  calc (94247443667 / 1000000000000 : ℝ)
      ≤ 4 / (207 / 50) ^ 2 * (1 / (786254328341 / 500000000000 : ℝ)) ^ 2 := by norm_num
    _ ≤ 4 / (207 / 50) ^ 2 * Real.exp (-(62500 / 138069)) ^ 2 := by
        have h4 : (0 : ℝ) ≤ 4 / (207 / 50) ^ 2 := by norm_num
        exact mul_le_mul_of_nonneg_left hp h4

/-- `m_b(207/50, 667/1250) ≥ 94247443667/10^12` (metrics.json → `result.m_b`, lower end). -/
theorem m_b_ge : (94247443667 / 1000000000000 : ℝ) ≤ m_b (207 / 50) (667 / 1250) :=
  le_min branch1_ge branch2_ge

/-- `F3 = 1/m_b ≤ 10^12/94247443667` (≈ 10.6103673595). Note: this is slightly above the
12-decimal value `result.F3[1] = 10.610367359421` of metrics.json, which was rounded from the
interval of `F3` itself, not from the rounded `m_b`. -/
theorem F3_le : 1 / m_b (207 / 50) (667 / 1250) ≤ 1000000000000 / 94247443667 := by
  have h := one_div_le_one_div_of_le (by norm_num) m_b_ge
  simpa using h

/-! ## Certificate 3: rational arithmetic of the boxed C formula -/

/-- The boxed formula of lemmas_4c_part3.md §9.2 as a function of its factors:
`C = F1 · F2 · (1 − η)^{−2} · F3 · K + Nterm`. -/
noncomputable def C_formula (F1 F2 eta F3 K Nt : ℝ) : ℝ :=
  F1 * F2 * (1 / (1 - eta) ^ 2) * F3 * K + Nt

/-- Monotonicity: upper bounds of the (nonnegative) factors give an upper bound of `C`. -/
theorem C_formula_le {F1 F2 eta F3 K Nt uF1 uF2 ueta uF3 uK uNt : ℝ}
    (h1 : 0 ≤ F1) (h1' : F1 ≤ uF1) (h2 : 0 ≤ F2) (h2' : F2 ≤ uF2)
    (_he : 0 ≤ eta) (he' : eta ≤ ueta) (heu : ueta < 1)
    (h3 : 0 ≤ F3) (h3' : F3 ≤ uF3) (hK : 0 ≤ K) (hK' : K ≤ uK) (hN : Nt ≤ uNt) :
    C_formula F1 F2 eta F3 K Nt ≤ C_formula uF1 uF2 ueta uF3 uK uNt := by
  unfold C_formula
  have hpos : 0 < 1 - ueta := by linarith
  have hpos' : 0 < 1 - eta := by linarith
  have hG : 1 / (1 - eta) ^ 2 ≤ 1 / (1 - ueta) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ hpos.le (by linarith) 2
  have hG0 : 0 ≤ 1 / (1 - eta) ^ 2 := by positivity
  have hA : F1 * F2 ≤ uF1 * uF2 := mul_le_mul h1' h2' h2 (h1.trans h1')
  have hB : F1 * F2 * (1 / (1 - eta) ^ 2) ≤ uF1 * uF2 * (1 / (1 - ueta) ^ 2) :=
    mul_le_mul hA hG hG0 (mul_nonneg (h1.trans h1') (h2.trans h2'))
  have hC : F1 * F2 * (1 / (1 - eta) ^ 2) * F3 ≤ uF1 * uF2 * (1 / (1 - ueta) ^ 2) * uF3 :=
    mul_le_mul hB h3' h3 (by
      have : 0 ≤ 1 / (1 - ueta) ^ 2 := by positivity
      exact mul_nonneg (mul_nonneg (h1.trans h1') (h2.trans h2')) this)
  have hD : F1 * F2 * (1 / (1 - eta) ^ 2) * F3 * K ≤
      uF1 * uF2 * (1 / (1 - ueta) ^ 2) * uF3 * uK :=
    mul_le_mul hC hK' hK (by
      have : 0 ≤ 1 / (1 - ueta) ^ 2 := by positivity
      exact mul_nonneg (mul_nonneg (mul_nonneg (h1.trans h1') (h2.trans h2')) this)
        (h3.trans h3'))
  linarith

/-- With the metrics.json upper bounds `F1 ≤ 1.96646464807`, `F2 ≤ 2.29455888013`,
`η_* ≤ 5102753/500000000000`, `F3 ≤ 10^12/94247443667` (from `F3_le`),
`K⁺_* ≤ 0.102689894867`, `Nterm ≤ 0.205737132093`, the composed bound is `≤ 5.1222`.
Sürüm 1.0 (geçersiz, Sürüm 1.1): `5.1222` is no longer the constant of Theorem A (now `5.13`);
this lemma stays as an intermediate step of `Goldbach.C_formula_reported_le_C_A`. -/
theorem C_formula_reported_le :
    C_formula (196646464807 / 100000000000) (229455888013 / 100000000000)
      (5102753 / 500000000000) (1000000000000 / 94247443667)
      (102689894867 / 1000000000000) (205737132093 / 1000000000000) ≤ 51222 / 10000 := by
  unfold C_formula
  norm_num

/-- …but the same composed bound is **strictly larger** than the 4d upper bound
`25610976263/5000000000 = 5.1221952526` (metrics.json → `result.C_rational_upper`).

**Sürüm 1.0 (geçersiz, Sürüm 1.1) — the note below explains the former choice
`C = 51222/10000`; since Sürüm 1.1 `TheoremA_final` uses `C = 513/100`, because the Lean-feasible
coarse cuts measured in `results/4d_C_lean/20261126-231232` give at most `5.126956813229`.**
Former note — why `C = 51222/10000` was chosen for `TheoremA_final`: the 4d enclosure of the boxed formula
is `[5.122195252598, 5.1221952526]` (`result.C_interval`), so stating `C = 5.1221952526` leaves a
margin of at most `2·10⁻¹²`, and already the 12-decimal factor bounds overshoot it (this lemma).
Every factor would then need relative precision ≲ 10⁻¹³ (P = 10⁸ Euler products, quadratures,
box maxima) in Lean. Rounding up to `5.1222` (user decision 2026-11-26, option (a)) leaves a
margin of `4.7474·10⁻⁶` above the 4d bound, and the composition of the reported factor
bounds is `≤ 5.1222` (`C_formula_reported_le`). -/
theorem C_formula_reported_not_le :
    ¬ C_formula (196646464807 / 100000000000) (229455888013 / 100000000000)
      (5102753 / 500000000000) (1000000000000 / 94247443667)
      (102689894867 / 1000000000000) (205737132093 / 1000000000000) ≤
        25610976263 / 5000000000 := by
  unfold C_formula
  norm_num

/-- **Conditional composition** (prototype of the final assembly): `F1` and `F3` are the
certified values for `b = 207/50`, `λ = 667/1250`; the factors not yet certified in Lean
(`F2`, `η_*`, `K⁺_*`, `Nterm`) enter as explicit hypotheses with their metrics.json bounds.
Conclusion: `C ≤ 5.1222`. Sürüm 1.0 (geçersiz, Sürüm 1.1): Theorem A now uses `C = 5.13`;
this lemma is the intermediate step of `Goldbach.C_le_C_A_of_factor_bounds`. -/
theorem C_le_of_factor_bounds {F2 eta K Nt : ℝ}
    (h2 : 0 ≤ F2) (h2' : F2 ≤ 229455888013 / 100000000000)
    (he : 0 ≤ eta) (he' : eta ≤ 5102753 / 500000000000)
    (hK : 0 ≤ K) (hK' : K ≤ 102689894867 / 1000000000000)
    (hN : Nt ≤ 205737132093 / 1000000000000) :
    C_formula (F1 (207 / 50)) F2 eta (1 / m_b (207 / 50) (667 / 1250)) K Nt ≤ 51222 / 10000 := by
  have hF1pos : 0 ≤ F1 (207 / 50) := by
    have hb : (0 : ℝ) ≤ 207 / 50 := by norm_num
    have hrw := rpow_neg_half hb
    have hs1 : (1 : ℝ) ≤ Real.sqrt (207 / 50) := by
      rw [Real.le_sqrt (by norm_num) hb]; norm_num
    have hle : 1 / Real.sqrt (207 / 50) ≤ 1 := by
      rw [div_le_one (lt_of_lt_of_le one_pos hs1)]; exact hs1
    unfold F1
    rw [hrw]
    exact div_nonneg zero_le_one (by linarith)
  have hmb : (0 : ℝ) < m_b (207 / 50) (667 / 1250) := lt_of_lt_of_le (by norm_num) m_b_ge
  have hF3pos : 0 ≤ 1 / m_b (207 / 50) (667 / 1250) := (one_div_pos.2 hmb).le
  exact (C_formula_le hF1pos F1_le h2 h2' he he' (by norm_num) hF3pos F3_le hK hK' hN).trans
    C_formula_reported_le

end Goldbach.Cert

