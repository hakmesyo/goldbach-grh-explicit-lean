import Goldbach.Cert.BoxCore

/-!
# Certificates N07 and N08: the split hypothesis (G) with `n₀^{D1}` and `n₀^ζ` (Phase 5, step 2b)

`code/notes/lemmas_4c_part3.md` §4R (Lemma G′ (Rev. 1)); majorants of part 1 P3d (D1 = BMOR
Thm 1.1, D2 = Bellotti–Wong Thm 1.1 second estimate, constants verbatim);
`code/lean/FAZ5_PLAN.md` §1, items N07, N08.

Proved here (all `q ≥ 3`, `t ≥ 0` real, `n₁ = 1/π`):

* `G_D1` : `N^{+,+1}_q(t) ≤ (t/π + n₀^{D1}) log(q(t+e))` with `n₀^{D1} = 372453/500000`
  (Sürüm 1.4: for the majorant `max(0, 𝒫_q(max(t, 5/7)))` without the `ℓ ≤ 1.567 ⇒ 0` branch; same constant,
  `results/D1_weaken_impact/20261127-231447/metrics.json → variants.V1.n0D1_interval`)
  (= `0.744906`, the 4d value `results/4d_C/20261126-221304/metrics.json → n0.n0_D1_used`);
* `G_zeta` : `2 N⁺_ζ(t) ≤ (t/π + n₀^ζ) log(t+e)` with `n₀^ζ = 3091053/500000`
  (= `6.182106`, 4d value `n0.n0_zeta_used`).

**Route (differs from the box route of Lemma G′(2), same statement (G_D1)/(G_ζ)).**
No box subdivision is needed:
* D1, `t < 5/7`: `N^{+,+1}_q(t)` is the constant `max(0, 𝒫_q(5/7))` and the right side is
  `≥ n₀ log(qe)`; with `y = log q`, `𝒫_q(5/7)` is `(5/(7π) + 0.22737) y + 2 log(1 + y + c₁₉) + const`,
  and the tangent-line bound `log u ≤ u/k + log k − 1` at the tangent point
  `k = 1378497/200000` (`≈ 1 + ℓ_q(5/7)` at the maximiser `log q ≈ 6.7318`) turns
  `𝒫_q(5/7) ≤ n₀(y+1)` into two rational inequalities (margins `6.9·10⁻⁷`, `2.1·10⁻⁶`;
  the exact supremum is `0.74490512378…`).
* D1, `t ≥ 5/7`: `M_q(t) ≤ (t/π) G`, `ℓ_q(t) ≤ G − log(2π)`, tangent bound at `k = 4`:
  `𝒫_q(t) − (t/π)G ≤ 0.72737 G − 0.27 ≤ n₀ G` (crude; `n₀ ≥ 0.72737`).
* ζ, `t < e`: the plateau `2N⁺_ζ(e) = 7.77234 − (e/π) log(2π) ≤ n₀^ζ` (margin `1.2·10⁻⁷`).
* ζ, `t ≥ e`: `log t ≤ t/e`, `log log t ≤ log t − 1`, `log(2π) ≥ 1.79` give
  `2N⁺_ζ(t) − (t/π) log(t+e) ≤ 7.297 − 0.71 t ≤ 5.37 ≤ n₀^ζ`.
-/

namespace Goldbach.Cert.Box

open Real

/-! ## Definitions (part 1 P3d, verbatim D1 / D2 constants) -/

/-- `ℓ_q(t) = log(q(t+2)/(2π))`. -/
noncomputable def ellD1 (q t : ℝ) : ℝ := log (q * (t + 2) / (2 * π))

/-- `M_q(t) = (t/π) log(qt/(2πe))`. -/
noncomputable def MD1 (q t : ℝ) : ℝ := t / π * log (q * t / (2 * π * exp 1))

/-- `𝓔(ℓ) = 0.22737 ℓ + 2 log(1+ℓ) − 0.5`. -/
noncomputable def ED1 (l : ℝ) : ℝ := 22737 / 100000 * l + 2 * log (1 + l) - 1 / 2

/-- `𝒫_q(t) = M_q(t) + 1/4 + 𝓔(ℓ_q(t))` (σ = +1). -/
noncomputable def PD1 (q t : ℝ) : ℝ := MD1 q t + 1 / 4 + ED1 (ellD1 q t)

/-- D1's majorant `N^{+,+1}_q(t)` (part 1 P3d; definitions.md Sürüm 1.4, `Goldbach.D1_used`): for `t ≥ 5/7` it is
`max(0, 𝒫_q(t))`; for `0 ≤ t < 5/7` it equals its value at `5/7`. Sürüm 1.4 removed the branch "`0` if
`ℓ_q(t) ≤ 1.567`" (the `ℓ ≤ 1.567 ⇒ N = 0` clause of [BMOR, Thm 1.1] is no longer assumed); the
majorant is now `max(0, 𝒫_q(max(t, 5/7)))` for every `ℓ`. -/
noncomputable def NplusD1 (q t : ℝ) : ℝ :=
  if 5 / 7 ≤ t then max 0 (PD1 q t) else max 0 (PD1 q (5 / 7))

/-- D2's main term plus error, `𝓑(t) = (t/2π) log(t/(2πe)) + 0.11200 log t + 0.12567 log log t
+ 3.77417` (Bellotti–Wong Thm 1.1, second estimate; `t ≥ e`). -/
noncomputable def BZ (t : ℝ) : ℝ :=
  t / (2 * π) * log (t / (2 * π * exp 1)) + 14 / 125 * log t +
    12567 / 100000 * log (log t) + 377417 / 100000

/-- `N⁺_ζ(t) = max(0, 𝓑(t))` for `t ≥ e`, and `N⁺_ζ(e)` for `0 ≤ t < e` (part 1 P3d). -/
noncomputable def NplusZeta (t : ℝ) : ℝ :=
  if t < exp 1 then max 0 (BZ (exp 1)) else max 0 (BZ t)

/-- `n₀^{D1} = 372453/500000` (4d value). -/
noncomputable def n0D1 : ℝ := 372453 / 500000

/-- `n₀^ζ = 3091053/500000` (4d value). -/
noncomputable def n0Zeta : ℝ := 3091053 / 500000

/-! ## Elementary facts -/

theorem e_gt_27 : (27 / 10 : ℝ) < exp 1 := by
  have := e_lo; norm_num at this; linarith

theorem e_lt_28 : exp 1 < (28 / 10 : ℝ) := by
  have := e_hi; norm_num at this; linarith

theorem log_six_ge : (179 / 100 : ℝ) ≤ log 6 := by
  apply le_log_of_expHi_le (by norm_num) 2 10 (by norm_num) (by norm_num) (by norm_num)
  simp only [expHi, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem log_two_pi_ge_crude : (179 / 100 : ℝ) ≤ log (2 * π) := by
  have h6 : (6 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
  exact log_six_ge.trans (log_le_log (by norm_num) h6)

theorem log_four_le : log 4 ≤ (13862943616 / 10000000000 : ℝ) := by
  have h : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h]; norm_num at this ⊢; linarith

theorem one_div_pi_le : 1 / π ≤ (100000000000000000000 / 314159265358979323846 : ℝ) := by
  rw [div_le_div_iff₀ pi_pos (by norm_num)]
  have := pi_lo; linarith

theorem one_div_pi_ge : (100000000000000000000 / 314159265358979323847 : ℝ) ≤ 1 / π := by
  rw [div_le_div_iff₀ (by norm_num) pi_pos]
  have := pi_hi; linarith

/-! ## N07: (G_D1) -/

/-- Rational upper bound of `log(5/(14π))` (`≈ −2.17435`). -/
theorem log_c5_le : log (5 / (14 * π)) ≤ -(2174349303029 / 1000000000000 : ℝ) := by
  have hpi := pi_lo
  have h1 : 5 / (14 * π) ≤ 5 / (14 * (314159265358979323846 / 100000000000000000000 : ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h2 : log (5 / (14 * (314159265358979323846 / 100000000000000000000 : ℝ))) ≤
      -(2174349303029 / 1000000000000 : ℝ) := by
    apply log_le_neg_of_le_log_inv (by norm_num)
    apply le_log_of_expHi_le (by norm_num) 3 13 (by norm_num) (by norm_num) (by norm_num)
    simp only [expHi, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact (log_le_log (by positivity) h1).trans h2

/-- Rational upper bound of `log(19/(14π))` (`≈ −0.839348`). -/
theorem log_c19_le : log (19 / (14 * π)) ≤ -(839348236297 / 1000000000000 : ℝ) := by
  have hpi := pi_lo
  have h1 : 19 / (14 * π) ≤ 19 / (14 * (314159265358979323846 / 100000000000000000000 : ℝ)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have h2 : log (19 / (14 * (314159265358979323846 / 100000000000000000000 : ℝ))) ≤
      -(839348236297 / 1000000000000 : ℝ) := by
    apply log_le_neg_of_le_log_inv (by norm_num)
    apply le_log_of_expHi_le (by norm_num) 1 13 (by norm_num) (by norm_num) (by norm_num)
    simp only [expHi, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact (log_le_log (by positivity) h1).trans h2

/-- `log k ≤ 482607921909/250000000000` for the tangent point `k = 1378497/200000`. -/
theorem log_k_le : log (1378497 / 200000 : ℝ) ≤ 482607921909 / 250000000000 := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 15 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- `ℓ_q(t) > 0` for `q ≥ 3`, `t ≥ 5/7` (`q(t+2) ≥ 57/7 > 2π`). Replaces the hypothesis `ℓ_q(t) > 1.567` of
`PD1_five_sevenths_le`, `PD1_ge_le`, which was used there only through `1 + ℓ > 0` (definitions.md Sürüm 1.4). -/
theorem ellD1_pos {q t : ℝ} (hq : 3 ≤ q) (ht : 5 / 7 ≤ t) : 0 < ellD1 q t := by
  unfold ellD1
  have hpi := Real.pi_lt_d2
  have hpi0 := pi_pos
  apply Real.log_pos
  rw [one_lt_div (by positivity)]
  nlinarith

/-- The plateau `0 ≤ t < 5/7`: `𝒫_q(5/7) ≤ n₀^{D1} log(qe)` for every `q ≥ 3` (Sürüm 1.4: no condition on
`ℓ_q(5/7)`). -/
theorem PD1_five_sevenths_le {q : ℝ} (hq : 3 ≤ q) :
    PD1 q (5 / 7) ≤ n0D1 * log (q * exp 1) := by
  have hq0 : 0 < q := by linarith
  have hpi0 := pi_pos
  set y := log q with hy
  have hy0 : 0 ≤ y := log_nonneg (by linarith)
  have hX : log (q * (5 / 7) / (2 * π * exp 1)) = y + log (5 / (14 * π)) - 1 := by
    rw [show q * (5 / 7) / (2 * π * exp 1) = q * (5 / (14 * π)) / exp 1 by field_simp; ring,
      log_div (by positivity) (exp_pos 1).ne', log_mul hq0.ne' (by positivity), log_exp]
  have hL : ellD1 q (5 / 7) = y + log (19 / (14 * π)) := by
    unfold ellD1
    rw [show q * (5 / 7 + 2) / (2 * π) = q * (19 / (14 * π)) by field_simp; ring,
      log_mul hq0.ne' (by positivity)]
  have hqe : log (q * exp 1) = y + 1 := by rw [log_mul hq0.ne' (exp_pos 1).ne', log_exp]
  have h5 := log_c5_le
  have h19 := log_c19_le
  have hk := log_k_le
  have hl0 := ellD1_pos hq (le_refl (5 / 7 : ℝ))
  set ℓ := ellD1 q (5 / 7) with hℓ
  have hpos : 0 < 1 + ℓ := by linarith
  have htan := log_le_tangent hpos (by norm_num : (0 : ℝ) < 1378497 / 200000)
  set X := log (q * (5 / 7) / (2 * π * exp 1)) with hXdef
  have hM : MD1 q (5 / 7) = 5 / 7 * (1 / π * X) := by
    unfold MD1; rw [← hXdef]; ring
  have hIu := one_div_pi_le
  have hIl := one_div_pi_ge
  have hIX : 1 / π * X ≤ (100000000000000000000 / 314159265358979323846 : ℝ) * X ∨
      1 / π * X ≤ (100000000000000000000 / 314159265358979323847 : ℝ) * X := by
    rcases le_or_gt 0 X with h | h
    · exact Or.inl (mul_le_mul_of_nonneg_right hIu h)
    · exact Or.inr (mul_le_mul_of_nonpos_right hIl h.le)
  unfold PD1 ED1
  rw [hM, hqe]
  unfold n0D1
  rcases hIX with h | h <;> nlinarith

/-- The range `t ≥ 5/7`: `𝒫_q(t) ≤ (t/π + n₀^{D1}) log(q(t+e))` for every `q ≥ 3` (Sürüm 1.4: no condition on
`ℓ_q(t)`). -/
theorem PD1_ge_le {q t : ℝ} (hq : 3 ≤ q) (ht : 5 / 7 ≤ t) :
    PD1 q t ≤ (t / π + n0D1) * log (q * (t + exp 1)) := by
  have hq0 : 0 < q := by linarith
  have ht0 : 0 < t := by linarith
  have hpi0 := pi_pos
  have he := e_gt_27
  set G := log (q * (t + exp 1)) with hG
  have hG0 : 0 ≤ G := log_nonneg (by nlinarith)
  have h1 : MD1 q t ≤ t / π * G := by
    unfold MD1
    apply mul_le_mul_of_nonneg_left _ (div_nonneg ht0.le hpi0.le)
    apply log_le_log (by positivity)
    have h2pe : 1 ≤ 2 * π * exp 1 := by nlinarith [Real.pi_gt_three]
    calc q * t / (2 * π * exp 1) ≤ q * t := div_le_self (by positivity) h2pe
      _ ≤ q * (t + exp 1) := by nlinarith [exp_pos 1]
  have h2 : ellD1 q t ≤ G - 179 / 100 := by
    unfold ellD1
    rw [log_div (by positivity) (by positivity)]
    have := log_two_pi_ge_crude
    have : log (q * (t + 2)) ≤ G := log_le_log (by positivity) (by nlinarith)
    linarith
  have hl0 := ellD1_pos hq ht
  set ℓ := ellD1 q t with hℓ
  have hpos : 0 < 1 + ℓ := by linarith
  have h3 : log (1 + ℓ) ≤ log (1 + (G - 179 / 100)) := log_le_log hpos (by linarith)
  have h4 := log_le_tangent (by linarith : (0 : ℝ) < 1 + (G - 179 / 100))
    (by norm_num : (0 : ℝ) < 4)
  have h5 := log_four_le
  unfold PD1 ED1
  rw [← hℓ]
  unfold n0D1
  nlinarith

/-- **N07, (G_D1)**: for all real `q ≥ 3`, `t ≥ 0`,
`N^{+,+1}_q(t) ≤ (t/π + n₀^{D1}) log(q(t+e))` with `n₀^{D1} = 372453/500000`. -/
theorem G_D1 {q t : ℝ} (hq : 3 ≤ q) (ht : 0 ≤ t) :
    NplusD1 q t ≤ (t / π + n0D1) * log (q * (t + exp 1)) := by
  have hq0 : 0 < q := by linarith
  have hpi0 := pi_pos
  have he := e_gt_27
  have hG0 : 0 ≤ log (q * (t + exp 1)) := log_nonneg (by nlinarith)
  have hn : (0 : ℝ) ≤ n0D1 := by unfold n0D1; norm_num
  have hR : 0 ≤ (t / π + n0D1) * log (q * (t + exp 1)) :=
    mul_nonneg (add_nonneg (div_nonneg ht hpi0.le) hn) hG0
  unfold NplusD1
  split_ifs with h1
  · exact max_le hR (PD1_ge_le hq h1)
  · push Not at h1
    refine max_le hR ?_
    have hA := PD1_five_sevenths_le hq
    have hmono : log (q * exp 1) ≤ log (q * (t + exp 1)) :=
      log_le_log (by positivity) (by nlinarith)
    have hB : n0D1 * log (q * exp 1) ≤ n0D1 * log (q * (t + exp 1)) :=
      mul_le_mul_of_nonneg_left hmono hn
    have hC : 0 ≤ t / π * log (q * (t + exp 1)) := mul_nonneg (div_nonneg ht hpi0.le) hG0
    nlinarith

/-! ## N08: (G_ζ) -/

/-- Rational lower bound of `log(2π)` (`≈ 1.837877`). -/
theorem log_two_pi_ge : (229734633301 / 125000000000 : ℝ) ≤ log (2 * π) := by
  have hpi := pi_lo
  have h1 : log (2 * (314159265358979323846 / 100000000000000000000 : ℝ)) ≤ log (2 * π) :=
    log_le_log (by norm_num) (by linarith)
  refine le_trans ?_ h1
  apply le_log_of_expHi_le (by norm_num) 2 13 (by norm_num) (by norm_num) (by norm_num)
  simp only [expHi, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-- `𝓑(e) = 3.88617 − (e/2π) log(2π)`. -/
theorem BZ_e : BZ (exp 1) = 14 / 125 + 377417 / 100000 - exp 1 / (2 * π) * log (2 * π) := by
  have hpi0 := pi_pos
  unfold BZ
  rw [show exp 1 / (2 * π * exp 1) = 1 / (2 * π) by field_simp, log_exp, Real.log_one,
    one_div, Real.log_inv]
  ring

/-- The plateau value: `2 N⁺_ζ(e) ≤ n₀^ζ` (margin `1.2·10⁻⁷`). -/
theorem two_BZ_e_le : 2 * BZ (exp 1) ≤ n0Zeta := by
  rw [BZ_e]
  have hl := log_two_pi_ge
  have he := e_lo
  have hI := one_div_pi_ge
  have hpi0 := pi_pos
  have hE0 : (0 : ℝ) ≤ 363916618873 / 133877442384 - 1 / 10 ^ 20 := by norm_num
  -- `e/π · log(2π) ≥ e_lo · (1/π_hi) · L`
  have hprod : (363916618873 / 133877442384 - 1 / 10 ^ 20 : ℝ) *
      (100000000000000000000 / 314159265358979323847) * (229734633301 / 125000000000) ≤
      exp 1 * (1 / π) * log (2 * π) := by
    apply mul_le_mul (mul_le_mul he hI (by norm_num) (exp_pos 1).le) hl (by norm_num)
    exact mul_nonneg (exp_pos 1).le (by positivity)
  have hrw : exp 1 / (2 * π) * log (2 * π) = (exp 1 * (1 / π) * log (2 * π)) / 2 := by
    field_simp
  rw [hrw]
  unfold n0Zeta
  norm_num at hprod ⊢
  linarith

/-- For `t ≥ e`: `2𝓑(t) ≤ (t/π + n₀^ζ) log(t+e)`. -/
theorem two_BZ_le {t : ℝ} (ht : exp 1 ≤ t) : 2 * BZ t ≤ (t / π + n0Zeta) * log (t + exp 1) := by
  have he := e_gt_27
  have he' := e_lt_28
  have hpi0 := pi_pos
  have ht0 : 0 < t := by linarith
  have hlogt : log t = log (t / exp 1) + 1 := by
    rw [log_div ht0.ne' (exp_pos 1).ne', log_exp]; ring
  have h1 : log t ≤ t / exp 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos ht0 (exp_pos 1)); linarith
  have hlt1 : 1 ≤ log t := by
    have := log_le_log (exp_pos 1) ht; rwa [log_exp] at this
  have h2 : log (log t) ≤ log t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hG1 : 1 ≤ log (t + exp 1) := by
    have := log_le_log (exp_pos 1) (by linarith : exp 1 ≤ t + exp 1); rwa [log_exp] at this
  have h3 : log (t / (2 * π * exp 1)) ≤ log (t + exp 1) - 179 / 100 - 1 := by
    rw [log_div ht0.ne' (by positivity), log_mul (by positivity) (exp_pos 1).ne', log_exp]
    have := log_two_pi_ge_crude
    have : log t ≤ log (t + exp 1) := log_le_log ht0 (by linarith)
    linarith
  have h4 : t / (2 * π) * log (t / (2 * π * exp 1)) ≤
      t / (2 * π) * (log (t + exp 1) - 179 / 100 - 1) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have hIl := one_div_pi_ge
  have htpi : t * (100000000000000000000 / 314159265358979323847) ≤ t / π := by
    rw [show t / π = t * (1 / π) by ring]; exact mul_le_mul_of_nonneg_left hIl ht0.le
  have hte : t / exp 1 ≤ t * (10 / 27) := by
    rw [div_le_iff₀ (exp_pos 1)]; nlinarith
  have hsplit : t / (2 * π) * (log (t + exp 1) - 179 / 100 - 1) =
      (t / π * log (t + exp 1)) / 2 - (t / π) * (279 / 200) := by
    field_simp; ring
  unfold BZ
  rw [show (t / π + n0Zeta) * log (t + exp 1) =
      t / π * log (t + exp 1) + n0Zeta * log (t + exp 1) by ring]
  unfold n0Zeta
  nlinarith

/-- **N08, (G_ζ)**: for all `t ≥ 0`, `2 N⁺_ζ(t) ≤ (t/π + n₀^ζ) log(t+e)` with
`n₀^ζ = 3091053/500000`. -/
theorem G_zeta {t : ℝ} (ht : 0 ≤ t) :
    2 * NplusZeta t ≤ (t / π + n0Zeta) * log (t + exp 1) := by
  have hpi0 := pi_pos
  have hG1 : 1 ≤ log (t + exp 1) := by
    have := log_le_log (exp_pos 1) (by linarith : exp 1 ≤ t + exp 1); rwa [log_exp] at this
  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num
  have hC : 0 ≤ t / π * log (t + exp 1) := mul_nonneg (div_nonneg ht hpi0.le) (by linarith)
  have hR : n0Zeta ≤ (t / π + n0Zeta) * log (t + exp 1) := by nlinarith
  have hR0 : 0 ≤ (t / π + n0Zeta) * log (t + exp 1) := hn.trans hR
  unfold NplusZeta
  split_ifs with h
  · rcases le_total (BZ (exp 1)) 0 with hb | hb
    · rw [max_eq_left hb]; linarith
    · rw [max_eq_right hb]; exact two_BZ_e_le.trans hR
  · push Not at h
    rcases le_total (BZ t) 0 with hb | hb
    · rw [max_eq_left hb]; linarith
    · rw [max_eq_right hb]; exact two_BZ_le h

end Goldbach.Cert.Box
