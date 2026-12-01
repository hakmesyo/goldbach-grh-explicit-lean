/-
Faz 5 M3 (prerequisite Ö1 of `reviews/2026-11-27_critic_M1.md`). Residue theorem on rectangles for
poles of order at most two: `∮ (u - p)⁻² du = 0` for `p` in the open rectangle, and the decomposed
form `f = g + a/(u-p)² + (simple pole)`. Used for the residue of
`F(s) = -(L'/L)(s,χ) Γ(s) Y^{-s}` at `s = 0` for even primitive `χ` of modulus `q > 1`, where
`F(s) = -1/s² + R₀/s + O(1)` (paper Lemma 5.8, proof step "Residues"; notes `lemmas_4c_part1.md`
P3c step 3 and `lemmas_4c_part3.md` §1 P3c* proof step 1–2).
-/
import Goldbach.Analytic.RectResidue

open Complex Set intervalIntegral MeasureTheory Filter Topology

namespace Goldbach.Analytic

noncomputable section

/-- FTC for `d · (c + t d)⁻²` along a segment avoiding `0`: the primitive is `-(c + t d)⁻¹`. -/
lemma integral_inv_sq_affine (a b : ℝ) (c d : ℂ) (h : ∀ t ∈ uIcc a b, c + (t : ℂ) * d ≠ 0) :
    ∫ t : ℝ in a..b, d * ((c + (t : ℂ) * d) ^ 2)⁻¹ = (c + a * d)⁻¹ - (c + b * d)⁻¹ := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => -(c + (t : ℂ) * d)⁻¹) (d * ((c + (t : ℂ) * d) ^ 2)⁻¹) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℂ => c + u * d) d (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const d).const_add c
    have h2 := (h1.inv (h t ht)).neg
    have h3 := h2.comp_ofReal
    convert h3 using 1
    field_simp
  have hcont : ContinuousOn (fun t : ℝ => d * ((c + (t : ℂ) * d) ^ 2)⁻¹) (uIcc a b) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀
    · fun_prop
    · intro t ht; exact pow_ne_zero 2 (h t ht)
  rw [integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  ring

/-- **Ö1 (a).** For `p` in the open rectangle, `∮ (u - p)⁻² du = 0`. -/
theorem rectIntegral_inv_sub_sq (z w p : ℂ) (h1 : z.re < p.re) (h2 : p.re < w.re)
    (h3 : z.im < p.im) (h4 : p.im < w.im) :
    rectIntegral (fun u => ((u - p) ^ 2)⁻¹) z w = 0 := by
  have hB : (∫ x : ℝ in z.re..w.re, ((((x : ℂ) + z.im * I) - p) ^ 2)⁻¹) =
      ((z.im * I - p) + z.re * 1)⁻¹ - ((z.im * I - p) + w.re * 1)⁻¹ := by
    rw [← integral_inv_sq_affine]
    · refine integral_congr fun x _ => ?_
      simp only [one_mul, mul_one]; ring_nf
    · intro t _ h0
      have := congrArg im h0; simp at this; linarith
  have hT : (∫ x : ℝ in z.re..w.re, ((((x : ℂ) + w.im * I) - p) ^ 2)⁻¹) =
      ((w.im * I - p) + z.re * 1)⁻¹ - ((w.im * I - p) + w.re * 1)⁻¹ := by
    rw [← integral_inv_sq_affine]
    · refine integral_congr fun x _ => ?_
      simp only [one_mul, mul_one]; ring_nf
    · intro t _ h0
      have := congrArg im h0; simp at this; linarith
  have hR : I • (∫ y : ℝ in z.im..w.im, ((((w.re : ℂ) + y * I) - p) ^ 2)⁻¹) =
      ((w.re - p) + z.im * I)⁻¹ - ((w.re - p) + w.im * I)⁻¹ := by
    rw [← integral_inv_sq_affine, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · refine integral_congr fun x _ => ?_
      ring_nf
    · intro t _ h0
      have := congrArg re h0; simp at this; linarith
  have hL : I • (∫ y : ℝ in z.im..w.im, ((((z.re : ℂ) + y * I) - p) ^ 2)⁻¹) =
      ((z.re - p) + z.im * I)⁻¹ - ((z.re - p) + w.im * I)⁻¹ := by
    rw [← integral_inv_sq_affine, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · refine integral_congr fun x _ => ?_
      ring_nf
    · intro t _ h0
      have := congrArg re h0; simp at this; linarith
  unfold rectIntegral
  rw [hB, hT, hR, hL]
  ring_nf

/-- Continuity of `(u - p)⁻²` off `p`. -/
lemma continuousOn_inv_sub_sq {K : Set ℂ} {p : ℂ} (hp : p ∉ K) :
    ContinuousOn (fun u => ((u - p) ^ 2)⁻¹) K :=
  (Continuous.continuousOn (by fun_prop : Continuous fun u : ℂ => (u - p) ^ 2)).inv₀ fun u hu h =>
    hp (by rwa [sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h)] at hu)

/-- **Ö1 (b), residue theorem for poles of order ≤ 2.** Let `U` be open and contain the closed
rectangle, `S` a finite set of points of the open rectangle, `f` complex differentiable on `U \ S`,
and for every `p ∈ S`: `(u - p)(f(u) - a_p (u - p)⁻²) → r_p` as `u → p`, `u ≠ p` (so `a_p` is the
coefficient of `(u-p)⁻²` and `r_p` the residue). Then `∮ f = 2πi ∑_{p ∈ S} r_p`. -/
theorem rectIntegral_eq_of_poles2 (z w : ℂ) (S : Finset ℂ) (hS : ∀ p ∈ S, InOpenRect z w p)
    (U : Set ℂ) (hU : IsOpen U) (hRU : closedRect z w ⊆ U) (f : ℂ → ℂ) (a r : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hres : ∀ p ∈ S, Tendsto (fun u => (u - p) * (f u - a p * ((u - p) ^ 2)⁻¹)) (𝓝[≠] p)
      (𝓝 (r p))) :
    rectIntegral f z w = 2 * Real.pi * I * ∑ p ∈ S, r p := by
  classical
  set h : ℂ → ℂ := fun u => ∑ p ∈ S, a p * ((u - p) ^ 2)⁻¹ with hh
  set g : ℂ → ℂ := fun u => f u - h u with hg
  set K := closedRect z w \ (S : Set ℂ)
  have hK : EdgesIn K z w := edgesIn_closedRect_diff z w S hS
  have hhc : ContinuousOn h K := continuousOn_finsetSum _ fun p hp =>
    continuousOn_const.mul (continuousOn_inv_sub_sq (fun hm => hm.2 (Finset.mem_coe.2 hp)))
  have hfc : ContinuousOn f K := by
    intro u hu
    have hu' : u ∈ U \ (S : Set ℂ) := ⟨hRU hu.1, hu.2⟩
    exact ((hf u hu').differentiableAt
      ((hU.sdiff S.finite_toSet.isClosed).mem_nhds hu')).continuousAt.continuousWithinAt
  have hgi : RectInt g z w := RectInt.of_continuousOn (hfc.sub hhc) hK
  have hhi : RectInt h z w := RectInt.of_continuousOn hhc hK
  have hsplit : rectIntegral f z w = rectIntegral g z w + rectIntegral h z w := by
    rw [← rectIntegral_add hgi hhi]
    congr 1
    funext u
    simp [hg]
  have hh0 : rectIntegral h z w = 0 := by
    show rectIntegral (fun u => ∑ p ∈ S, (fun p u => a p * ((u - p) ^ 2)⁻¹) p u) z w = 0
    rw [rectIntegral_finsetSum S (fun p u => a p * ((u - p) ^ 2)⁻¹) (fun p hp => RectInt.of_continuousOn (continuousOn_const.mul
      (continuousOn_inv_sub_sq (K := K) (fun hm => hm.2 (Finset.mem_coe.2 hp)))) hK)]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [rectIntegral_const_mul, rectIntegral_inv_sub_sq z w p (hS p hp).1 (hS p hp).2.1
      (hS p hp).2.2.1 (hS p hp).2.2.2, mul_zero]
  have hgd : DifferentiableOn ℂ g (U \ (S : Set ℂ)) := by
    refine hf.sub ?_
    intro u hu
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun p hp => ?_
    refine (differentiableAt_const _).mul (((differentiableAt_id.sub_const p).pow 2).inv ?_)
    refine pow_ne_zero 2 (sub_ne_zero.2 fun he => hu.2 ?_)
    simp only [id] at he
    subst he
    exact Finset.mem_coe.2 hp
  have hgres : ∀ q ∈ S, Tendsto (fun u => (u - q) * g u) (𝓝[≠] q) (𝓝 (r q)) := by
    intro q hq
    have hE : ∀ u, (u - q) * g u = (u - q) * (f u - a q * ((u - q) ^ 2)⁻¹) -
        (u - q) * ∑ p ∈ S.erase q, a p * ((u - p) ^ 2)⁻¹ := by
      intro u
      simp only [hg, hh]
      rw [← Finset.add_sum_erase S (fun p => a p * ((u - p) ^ 2)⁻¹) hq]
      ring
    simp_rw [hE]
    have h0 : r q = r q - (q - q) * ∑ p ∈ S.erase q, a p * ((q - p) ^ 2)⁻¹ := by simp
    rw [h0]
    refine (hres q hq).sub ?_
    refine Tendsto.mul ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) ?_
    refine tendsto_finsetSum _ fun p hp => ?_
    have hpq : (q - p) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (sub_ne_zero.2 (fun he => (Finset.ne_of_mem_erase hp) he.symm))
    exact (continuousAt_const.mul
      (((continuous_id.sub continuous_const).pow 2).continuousAt.inv₀ hpq)).tendsto.mono_left
        nhdsWithin_le_nhds
  rw [hsplit, hh0, add_zero]
  exact rectIntegral_eq_of_simplePoles z w S hS U hU hRU g r hgd hgres

end

end Goldbach.Analytic
