/-
Faz 5 M6b (Y1). Paper: Lemma `lem:A1`, "Moreover" sentence (`paper/sections/s8_variance.tex`; notes
`lemmas_4c_part2.md` §1.3, Lemma A3): for `s > 0` and `Ψ` on `[0, 2πδ/ν]`,
`∫_{−δ}^{δ} |Y(β)|^{−s} Ψ(2π|β|/ν) dβ = ν^{1−s}/π ∫_0^{2πδ/ν} (1+u²)^{−s/2} Ψ(u) du`,
with `Y(β) = ν − 2πiβ` = `Farey.Yb N β`, `ν = 1/(λN)` = `LowOrder.nu N` (not redefined).

* `lemmaA3`: the identity (the paper's substitution `u = 2πβ/ν`, `|Y| = ν(1+u²)^{1/2}`, evenness in `β`). The paper
  states it for measurable `Ψ ≥ 0` (Lebesgue integrals, possibly `+∞`); the Lean statement assumes that `Ψ` is
  interval-integrable on `[0, 2πδ/ν]` (Bochner integrals; this is the case in every use in §8, where the integrals
  are finite).
* `integral_core_normYb_inv`: `s = 1`, `Ψ = 1`: `∫_{−δ}^{δ} |Y|^{−1} = (1/π) arsinh(2πδ/ν)`.
  (`s = 2`, `Ψ = 1` is `integral_core_normYb_sq`, M5e.)
No hypothesis (GRH, D1, D2, L11 not used).
-/
import Goldbach.Analytic.Laplace
import Goldbach.Analytic.ArcBound

open Complex MeasureTheory Filter Topology Set

namespace Goldbach.Analytic.Farey

noncomputable section

open Goldbach.Analytic.LowOrder Goldbach.Cert.Sharp Goldbach.Analytic

/-- `|Y(β)|^{−s} = ν^{−s}(1 + (2π|β|/ν)²)^{−s/2}`. -/
theorem norm_Yb_rpow_neg {N : ℝ} (hN : 0 < lam * N) (s β : ℝ) :
    ‖Yb N β‖ ^ (-s) = nu N ^ (-s) * (1 + (2 * Real.pi / nu N * |β|) ^ 2) ^ (-s / 2) := by
  have hν := nu_pos_of hN
  rw [norm_Yb hN, Real.mul_rpow hν.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity)]
  have hu : uOf N β = 2 * Real.pi / nu N * |β| := by
    unfold uOf nu
    field_simp
  rw [hu]
  congr 2
  ring

/-- **Lemma A3** (paper: Lemma `lem:A1`, last sentence). -/
theorem lemmaA3 {N : ℝ} (hN : 0 < lam * N) {s : ℝ} {δ : ℝ} (hδ : 0 ≤ δ) {Ψ : ℝ → ℝ}
    (hΨ : IntervalIntegrable Ψ volume 0 (2 * Real.pi * δ / nu N)) :
    ∫ β in (-δ)..δ, ‖Yb N β‖ ^ (-s) * Ψ (2 * Real.pi * |β| / nu N) =
      nu N ^ (1 - s) / Real.pi *
        ∫ u in (0 : ℝ)..(2 * Real.pi * δ / nu N), (1 + u ^ 2) ^ (-s / 2) * Ψ u := by
  have hν := nu_pos_of hN
  set c : ℝ := 2 * Real.pi / nu N with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  set g : ℝ → ℝ := fun u => (1 + u ^ 2) ^ (-s / 2) * Ψ u with hg
  have hint : ∀ β, ‖Yb N β‖ ^ (-s) * Ψ (2 * Real.pi * |β| / nu N) = nu N ^ (-s) * g (c * |β|) := by
    intro β
    rw [norm_Yb_rpow_neg hN, show 2 * Real.pi * |β| / nu N = c * |β| by rw [hc]; ring]
    simp only [hg]
    ring
  simp_rw [hint]
  rw [intervalIntegral.integral_const_mul]
  set G : ℝ → ℝ := fun β => g (c * |β|) with hG
  -- integrability of `β ↦ g(cβ)` on `[0, δ]`
  have hcδ : 2 * Real.pi * δ / nu N = c * δ := by rw [hc]; ring
  have hgint : IntervalIntegrable g volume 0 (c * δ) := by
    rw [← hcδ]
    have hcont : ContinuousOn (fun u : ℝ => (1 + u ^ 2) ^ (-s / 2)) (Set.uIcc 0 (2 * Real.pi * δ / nu N)) := by
      apply ContinuousOn.rpow_const (by fun_prop)
      intro u _; left; positivity
    exact hΨ.continuousOn_mul hcont
  have hpos : IntervalIntegrable (fun β => g (c * β)) volume 0 δ := by
    have h := hgint.comp_mul_left (c := c)
    simpa [mul_div_assoc, mul_div_cancel_left₀ _ hc0.ne'] using h
  have hEq : Set.EqOn G (fun β => g (c * β)) (Set.uIcc 0 δ) := by
    intro β hβ
    rw [Set.uIcc_of_le hδ] at hβ
    simp only [hG, abs_of_nonneg hβ.1]
  have hGpos : IntervalIntegrable G volume 0 δ := by
    rw [intervalIntegrable_iff] at hpos ⊢
    exact hpos.congr_fun (fun β hβ => (hEq (Set.uIoc_subset_uIcc hβ)).symm) measurableSet_uIoc
  have hGeven : (fun x => G (-x)) = G := by
    funext x; simp only [hG, abs_neg]
  have hGneg : IntervalIntegrable G volume (-δ) 0 := by
    rw [IntervalIntegrable.iff_comp_neg, neg_neg, neg_zero, hGeven]
    exact hGpos.symm
  have hsplit : ∫ β in (-δ)..δ, G β = (∫ β in (-δ)..0, G β) + ∫ β in (0 : ℝ)..δ, G β :=
    (intervalIntegral.integral_add_adjacent_intervals hGneg hGpos).symm
  have hneg : ∫ β in (-δ)..0, G β = ∫ β in (0 : ℝ)..δ, G β := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := δ) G
    rw [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr (fun x _ => by simp only [hG, abs_neg])
  have hposeq : ∫ β in (0 : ℝ)..δ, G β = c⁻¹ * ∫ u in (0 : ℝ)..(c * δ), g u := by
    rw [intervalIntegral.integral_congr hEq, intervalIntegral.integral_comp_mul_left _ hc0.ne', mul_zero,
      smul_eq_mul]
  show nu N ^ (-s) * ∫ β in (-δ)..δ, G β = _
  rw [hsplit, hneg, hposeq, hcδ]
  have hpow : nu N ^ (1 - s) = nu N * nu N ^ (-s) := by
    rw [sub_eq_add_neg, Real.rpow_add hν, Real.rpow_one]
  rw [hpow, hc]
  field_simp
  ring

/-- `∫_{−δ}^{δ} |Y|^{−1} = (1/π) arsinh(2πδ/ν)` (Lemma A3 with `s = 1`, `Ψ = 1`). -/
theorem integral_core_normYb_inv {N : ℝ} (hN : 0 < lam * N) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ β in (-δ)..δ, ‖Yb N β‖⁻¹ = 1 / Real.pi * Real.arsinh (2 * Real.pi * δ / nu N) := by
  have h := lemmaA3 hN (s := 1) hδ (Ψ := fun _ => 1) intervalIntegrable_const
  simp only [mul_one, sub_self, Real.rpow_zero, Real.rpow_neg_one] at h
  rw [h]
  congr 1
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi * δ / nu N),
      HasDerivAt Real.arsinh ((1 + x ^ 2) ^ (-1 / 2 : ℝ)) x := by
    intro x _
    have h1 := Real.hasDerivAt_arsinh x
    have e : (1 + x ^ 2) ^ (-1 / 2 : ℝ) = (√(1 + x ^ 2))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
      norm_num
    rw [e]; exact h1
  have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ (-1 / 2 : ℝ)) := by
    apply Continuous.rpow_const (by fun_prop)
    intro x; left; positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _), Real.arsinh_zero,
    sub_zero]

end

end Goldbach.Analytic.Farey
