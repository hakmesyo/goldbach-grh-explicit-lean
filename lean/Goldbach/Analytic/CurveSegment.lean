/-
Faz 5 M5a. Paper Lemma 7.2 (`lem:P3eprime`, "Curve and segment"); notes `lemmas_4c_part1.md` P3e′.

Paper: `0 < t_min ≤ 1`, `v` continuous and strictly decreasing on `[t_min,1]` with `v ≥ 0`,
`𝓡 = {(t,u) : t_min ≤ t ≤ 1, 0 ≤ u ≤ v_t}`, `G : 𝓡 → [0,∞)` nondecreasing in `t` for fixed `u`; then
`sup_𝓡 G = max(sup_t G(t,v_t), sup_{0≤u≤v_1} G(1,u))`.

Lean (`curve_segment_le`) proves the upper-bound form that is used (Lemma 7.4): every bound `M` of `G` on the curve and on
the segment bounds `G` on `𝓡`. It is MORE GENERAL than the paper: `v` need only be continuous on `[t_min,1]` (no
monotonicity of `v`, no sign condition on `v` or `G`, `t_min` arbitrary real), and `G` need be nondecreasing in `t`
only between points of `𝓡` (`G t u ≤ G t' u` whenever `t_min ≤ t ≤ t' ≤ 1`, `0 ≤ u ≤ v t'`). The reverse inequality
`≥` of the paper is the statement that curve and segment points lie in `𝓡` (`curve_mem`, `segment_mem`).
Since `sup` of an arbitrary function need not exist in `ℝ`, the paper's equality of suprema is expressed by these
two facts (together they give equality of the suprema whenever the latter exist).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set

namespace Goldbach.Analytic

/-- **Lemma 7.2 (P3e′), upper-bound form.** If `v` is continuous on `[t_min, 1]`, `G` is nondecreasing in `t` between
points of `𝓡`, and `G ≤ M` on the curve `{(t, v t)}` and on the segment `{(1,u) : 0 ≤ u ≤ v 1}`, then `G ≤ M` on
`𝓡 = {(t,u) : t_min ≤ t ≤ 1, 0 ≤ u ≤ v t}`. -/
theorem curve_segment_le {tmin : ℝ} {v : ℝ → ℝ} (hv : ContinuousOn v (Icc tmin 1))
    {G : ℝ → ℝ → ℝ}
    (hG : ∀ t t' u, tmin ≤ t → t ≤ t' → t' ≤ 1 → 0 ≤ u → u ≤ v t' → G t u ≤ G t' u)
    {M : ℝ} (hcurve : ∀ t, tmin ≤ t → t ≤ 1 → G t (v t) ≤ M)
    (hseg : ∀ u, 0 ≤ u → u ≤ v 1 → G 1 u ≤ M) :
    ∀ t u, tmin ≤ t → t ≤ 1 → 0 ≤ u → u ≤ v t → G t u ≤ M := by
  intro t u ht0 ht1 hu0 hut
  rcases le_or_gt u (v 1) with h1 | h1
  · -- `(1,u) ∈ 𝓡`: monotonicity in `t`
    exact (hG t 1 u ht0 ht1 le_rfl hu0 h1).trans (hseg u hu0 h1)
  · -- `v 1 < u ≤ v t`: the intermediate value theorem on `[t,1]` gives `v t_u = u`
    have hsub : Icc t 1 ⊆ Icc tmin 1 := Icc_subset_Icc ht0 le_rfl
    have hivt := intermediate_value_Icc' ht1 (hv.mono hsub)
    obtain ⟨tu, ⟨htu0, htu1⟩, hvtu⟩ := hivt ⟨h1.le, hut⟩
    have hle : G t u ≤ G tu u := hG t tu u ht0 htu0 htu1 hu0 (le_of_eq hvtu.symm)
    have hc := hcurve tu (ht0.trans htu0) htu1
    rw [hvtu] at hc
    exact hle.trans hc

/-- Curve points lie in `𝓡` (the `≥` direction of Lemma 7.2). -/
theorem curve_mem {tmin t : ℝ} {v : ℝ → ℝ} (hv0 : 0 ≤ v t) (ht0 : tmin ≤ t) (ht1 : t ≤ 1) :
    tmin ≤ t ∧ t ≤ 1 ∧ 0 ≤ v t ∧ v t ≤ v t :=
  ⟨ht0, ht1, hv0, le_rfl⟩

/-- Segment points lie in `𝓡` (the `≥` direction of Lemma 7.2). -/
theorem segment_mem {tmin u : ℝ} {v : ℝ → ℝ} (htmin : tmin ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ v 1) :
    tmin ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧ 0 ≤ u ∧ u ≤ v 1 :=
  ⟨htmin, le_rfl, hu0, hu1⟩

end Goldbach.Analytic
