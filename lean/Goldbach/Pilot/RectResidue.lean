/-
Faz 5 pilot (not imported by the root `Goldbach.lean`).
Residue theorem on rectangles for simple poles, built from Mathlib's rectangle Cauchy–Goursat
theorem `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable`.
Orientation and edge convention are those of Mathlib: `z` is the lower-left corner, `w` the
upper-right corner.
-/
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Complex Set intervalIntegral MeasureTheory Filter Topology

namespace Goldbach.Pilot

noncomputable section

/-- The boundary integral of `f` over the rectangle with corners `z` (lower left) and `w`
(upper right), in Mathlib's convention. -/
def rectIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

/-! ### R1: `∮ (u - p)⁻¹ du = 2πi` for `p` inside the rectangle -/

/-- FTC along a segment that stays in the slit plane. -/
lemma integral_div_affine (a b : ℝ) (c d : ℂ)
    (h : ∀ t ∈ uIcc a b, c + (t : ℂ) * d ∈ slitPlane) :
    ∫ t : ℝ in a..b, d / (c + (t : ℂ) * d) = log (c + b * d) - log (c + a * d) := by
  have hderiv : ∀ t ∈ uIcc a b,
      HasDerivAt (fun t : ℝ => log (c + (t : ℂ) * d)) (d / (c + (t : ℂ) * d)) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => c + (t : ℂ) * d) d t := by
      have := ((hasDerivAt_id t).ofReal_comp).mul_const d
      simpa using this.const_add c
    exact h1.clog_real (h t ht)
  have hcont : ContinuousOn (fun t : ℝ => d / (c + (t : ℂ) * d)) (uIcc a b) := by
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro t ht; exact slitPlane_ne_zero (h t ht)
  exact integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)

lemma log_sub_log_neg_of_im_pos {x : ℂ} (hx : 0 < x.im) : log x - log (-x) = Real.pi * I := by
  simp only [log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hx]
  push_cast; ring

lemma log_sub_log_neg_of_im_neg {x : ℂ} (hx : x.im < 0) : log x - log (-x) = -(Real.pi * I) := by
  simp only [log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hx]
  push_cast; ring

/-- **R1.** For `p` in the open rectangle, the boundary integral of `(u - p)⁻¹` is `2πi`. -/
theorem rectIntegral_inv_sub (z w p : ℂ) (h1 : z.re < p.re) (h2 : p.re < w.re)
    (h3 : z.im < p.im) (h4 : p.im < w.im) :
    rectIntegral (fun u => (u - p)⁻¹) z w = 2 * Real.pi * I := by
  -- bottom edge
  have hB : (∫ x : ℝ in z.re..w.re, (((x : ℂ) + z.im * I) - p)⁻¹) =
      log ((z.im * I - p) + w.re * 1) - log ((z.im * I - p) + z.re * 1) := by
    rw [← integral_div_affine]
    · refine integral_congr fun x _ => ?_
      simp only [mul_one, one_div]; ring_nf
    · intro t _
      refine Or.inr ?_
      simp; linarith
  -- top edge
  have hT : (∫ x : ℝ in z.re..w.re, (((x : ℂ) + w.im * I) - p)⁻¹) =
      log ((w.im * I - p) + w.re * 1) - log ((w.im * I - p) + z.re * 1) := by
    rw [← integral_div_affine]
    · refine integral_congr fun x _ => ?_
      simp only [mul_one, one_div]; ring_nf
    · intro t _
      refine Or.inr ?_
      simp; linarith
  -- right edge
  have hR : I • (∫ y : ℝ in z.im..w.im, (((w.re : ℂ) + y * I) - p)⁻¹) =
      log ((w.re - p) + w.im * I) - log ((w.re - p) + z.im * I) := by
    rw [← integral_div_affine, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · refine integral_congr fun x _ => ?_
      rw [div_eq_mul_inv]; ring_nf
    · intro t _
      refine Or.inl ?_
      simp; linarith
  -- left edge
  have hL : I • (∫ y : ℝ in z.im..w.im, (((z.re : ℂ) + y * I) - p)⁻¹) =
      log ((p - z.re) + w.im * (-I)) - log ((p - z.re) + z.im * (-I)) := by
    rw [← integral_div_affine, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · refine integral_congr fun x _ => ?_
      have : (p - z.re) + (x : ℂ) * (-I) = -(((z.re : ℂ) + x * I) - p) := by ring
      rw [this, div_neg, div_eq_mul_inv]; ring
    · intro t _
      refine Or.inl ?_
      simp; linarith
  unfold rectIntegral
  rw [hB, hT, hR, hL]
  -- corners relative to p
  set a : ℂ := (z.re + z.im * I) - p with ha
  set d : ℂ := (z.re + w.im * I) - p with hd
  have ea1 : (z.im * I - p) + z.re * 1 = a := by rw [ha]; ring
  have ed1 : (w.im * I - p) + z.re * 1 = d := by rw [hd]; ring
  have ea2 : (p - z.re) + z.im * (-I) = -a := by rw [ha]; ring
  have ed2 : (p - z.re) + w.im * (-I) = -d := by rw [hd]; ring
  have e1 : (z.im * I - p) + w.re * 1 = (w.re - p) + z.im * I := by ring
  have e2 : (w.im * I - p) + w.re * 1 = (w.re - p) + w.im * I := by ring
  rw [ea1, ed1, ea2, ed2, e1, e2]
  have hda : log d - log (-d) = Real.pi * I := log_sub_log_neg_of_im_pos (by rw [hd]; simp; linarith)
  have haa : log a - log (-a) = -(Real.pi * I) :=
    log_sub_log_neg_of_im_neg (by rw [ha]; simp; linarith)
  linear_combination hda - haa

/-! ### Linearity of `rectIntegral` -/

/-- Interval integrability of `f` on the four edges. -/
structure RectInt (f : ℂ → ℂ) (z w : ℂ) : Prop where
  b : IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re
  t : IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re
  r : IntervalIntegrable (fun y : ℝ => f (w.re + y * I)) volume z.im w.im
  l : IntervalIntegrable (fun y : ℝ => f (z.re + y * I)) volume z.im w.im

/-- The four edges lie in `K`. -/
def EdgesIn (K : Set ℂ) (z w : ℂ) : Prop :=
  (∀ x ∈ uIcc z.re w.re, ((x : ℂ) + z.im * I) ∈ K ∧ ((x : ℂ) + w.im * I) ∈ K) ∧
  (∀ y ∈ uIcc z.im w.im, ((w.re : ℂ) + y * I) ∈ K ∧ ((z.re : ℂ) + y * I) ∈ K)

lemma RectInt.of_continuousOn {f : ℂ → ℂ} {K : Set ℂ} {z w : ℂ} (hf : ContinuousOn f K)
    (hK : EdgesIn K z w) : RectInt f z w where
  b := (hf.comp (by fun_prop) fun x hx => (hK.1 x hx).1).intervalIntegrable
  t := (hf.comp (by fun_prop) fun x hx => (hK.1 x hx).2).intervalIntegrable
  r := (hf.comp (by fun_prop) fun y hy => (hK.2 y hy).1).intervalIntegrable
  l := (hf.comp (by fun_prop) fun y hy => (hK.2 y hy).2).intervalIntegrable

lemma rectIntegral_congr {f g : ℂ → ℂ} {K : Set ℂ} {z w : ℂ} (hK : EdgesIn K z w)
    (h : EqOn f g K) : rectIntegral f z w = rectIntegral g z w := by
  unfold rectIntegral
  rw [integral_congr (fun x hx => h (hK.1 x hx).1), integral_congr (fun x hx => h (hK.1 x hx).2),
    integral_congr (fun y hy => h (hK.2 y hy).1), integral_congr (fun y hy => h (hK.2 y hy).2)]

lemma rectIntegral_add {f g : ℂ → ℂ} {z w : ℂ} (hf : RectInt f z w) (hg : RectInt g z w) :
    rectIntegral (fun u => f u + g u) z w = rectIntegral f z w + rectIntegral g z w := by
  unfold rectIntegral
  rw [integral_add hf.b hg.b, integral_add hf.t hg.t, integral_add hf.r hg.r,
    integral_add hf.l hg.l]
  simp only [smul_eq_mul]; ring

lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectIntegral (fun u => c * f u) z w = c * rectIntegral f z w := by
  unfold rectIntegral
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]; ring

lemma rectIntegral_finsetSum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) {z w : ℂ}
    (h : ∀ i ∈ S, RectInt (F i) z w) :
    rectIntegral (fun u => ∑ i ∈ S, F i u) z w = ∑ i ∈ S, rectIntegral (F i) z w := by
  unfold rectIntegral
  rw [integral_finsetSum (fun i hi => (h i hi).b), integral_finsetSum (fun i hi => (h i hi).t),
    integral_finsetSum (fun i hi => (h i hi).r), integral_finsetSum (fun i hi => (h i hi).l)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.smul_sum]

/-! ### R2: residue theorem for a function given as holomorphic part plus simple poles -/

/-- Closed rectangle with corners `z`, `w`. -/
def closedRect (z w : ℂ) : Set ℂ := uIcc z.re w.re ×ℂ uIcc z.im w.im

/-- `p` lies in the open rectangle with lower-left corner `z` and upper-right corner `w`. -/
def InOpenRect (z w p : ℂ) : Prop := z.re < p.re ∧ p.re < w.re ∧ z.im < p.im ∧ p.im < w.im

lemma edgesIn_closedRect_diff (z w : ℂ) (S : Finset ℂ) (hS : ∀ p ∈ S, InOpenRect z w p) :
    EdgesIn (closedRect z w \ (S : Set ℂ)) z w := by
  refine ⟨fun x hx => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun y hy => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · simp [closedRect, mem_reProdIm, hx, left_mem_uIcc, right_mem_uIcc]
  · intro hp; have := (hS _ hp).2.2.1; simp at this
  · simp [closedRect, mem_reProdIm, hx, left_mem_uIcc, right_mem_uIcc]
  · intro hp; have := (hS _ hp).2.2.2; simp at this
  · simp [closedRect, mem_reProdIm, hy, left_mem_uIcc, right_mem_uIcc]
  · intro hp; have := (hS _ hp).2.1; simp at this
  · simp [closedRect, mem_reProdIm, hy, left_mem_uIcc, right_mem_uIcc]
  · intro hp; have := (hS _ hp).1; simp at this

lemma continuousOn_inv_sub {K : Set ℂ} {p : ℂ} (hp : p ∉ K) :
    ContinuousOn (fun u => (u - p)⁻¹) K :=
  (Continuous.continuousOn (by fun_prop : Continuous fun u : ℂ => u - p)).inv₀ fun u hu h =>
    hp (by rwa [sub_eq_zero.1 h] at hu)

/-- **R2 (residue theorem, decomposed form).** If on the closed rectangle minus the finite set
`S` of points of the open rectangle `f = g + ∑_{p ∈ S} r p / (u - p)`, where `g` is continuous on
the closed rectangle and complex differentiable on the open rectangle off a countable set, then
`∮ f = 2πi ∑_{p ∈ S} r p`. -/
theorem rectIntegral_eq_of_decomp (z w : ℂ) (S : Finset ℂ) (hS : ∀ p ∈ S, InOpenRect z w p)
    (r : ℂ → ℂ) (f g : ℂ → ℂ) (T : Set ℂ) (hT : T.Countable)
    (hgc : ContinuousOn g (closedRect z w))
    (hgd : ∀ x ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ T,
      DifferentiableAt ℂ g x)
    (hfg : ∀ u ∈ closedRect z w \ (S : Set ℂ), f u = g u + ∑ p ∈ S, r p * (u - p)⁻¹) :
    rectIntegral f z w = 2 * Real.pi * I * ∑ p ∈ S, r p := by
  set K := closedRect z w \ (S : Set ℂ)
  have hK : EdgesIn K z w := edgesIn_closedRect_diff z w S hS
  have hpole : ∀ p ∈ S, RectInt (fun u => r p * (u - p)⁻¹) z w := fun p hp =>
    RectInt.of_continuousOn (continuousOn_const.mul (continuousOn_inv_sub
      (K := K) (fun h => h.2 (Finset.mem_coe.2 hp)))) hK
  have hsum : RectInt (fun u => ∑ p ∈ S, r p * (u - p)⁻¹) z w :=
    RectInt.of_continuousOn (K := K) (continuousOn_finsetSum _ fun p hp =>
      continuousOn_const.mul (continuousOn_inv_sub (fun h => h.2 (Finset.mem_coe.2 hp)))) hK
  have hgi : RectInt g z w := RectInt.of_continuousOn (hgc.mono sdiff_subset) hK
  rw [rectIntegral_congr hK hfg, rectIntegral_add hgi hsum, rectIntegral_finsetSum S _ hpole]
  have hg0 : rectIntegral g z w = 0 :=
    integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g z w T hT hgc hgd
  rw [hg0, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [rectIntegral_const_mul, rectIntegral_inv_sub z w p (hS p hp).1 (hS p hp).2.1
    (hS p hp).2.2.1 (hS p hp).2.2.2]
  ring

/-! ### R3: simple poles given by `(u - p) f(u) → r p` (removable singularity) -/

lemma eventually_nmem_finset_nhds {S : Finset ℂ} {u : ℂ} (hu : u ∉ S) :
    ∀ᶠ v in 𝓝 u, v ∉ S :=
  (S.finite_toSet.isClosed.isOpen_compl).mem_nhds hu

lemma eventually_nmem_finset_punctured {S : Finset ℂ} (q : ℂ) :
    ∀ᶠ v in 𝓝[≠] q, v ∉ S := by
  have h1 : ∀ᶠ v in 𝓝 q, v ∉ ((S.erase q : Finset ℂ) : Set ℂ) :=
    ((S.erase q).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with v hv hne
  intro hvS
  exact hv (by simp [Finset.mem_erase, hvS, show v ≠ q from hne])

/-- **R3 (residue theorem, simple poles).** Let `U` be an open set containing the closed
rectangle, `S` a finite set of points of the open rectangle, `f` complex differentiable on
`U \ S`, and `(u - p) f(u) → r p` as `u → p` (`u ≠ p`) for every `p ∈ S`. Then
`∮ f = 2πi ∑_{p ∈ S} r p`. -/
theorem rectIntegral_eq_of_simplePoles (z w : ℂ) (S : Finset ℂ) (hS : ∀ p ∈ S, InOpenRect z w p)
    (U : Set ℂ) (hU : IsOpen U) (hRU : closedRect z w ⊆ U) (f : ℂ → ℂ) (r : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hres : ∀ p ∈ S, Tendsto (fun u => (u - p) * f u) (𝓝[≠] p) (𝓝 (r p))) :
    rectIntegral f z w = 2 * Real.pi * I * ∑ p ∈ S, r p := by
  classical
  set g₀ : ℂ → ℂ := fun u => f u - ∑ p ∈ S, r p * (u - p)⁻¹ with hg₀
  -- `g₀` is differentiable off `S` in `U`
  have hg₀d : ∀ u ∈ U, u ∉ S → DifferentiableAt ℂ g₀ u := by
    intro u hu huS
    have hfu : DifferentiableAt ℂ f u :=
      (hf u ⟨hu, by simpa using huS⟩).differentiableAt
        ((hU.sdiff S.finite_toSet.isClosed).mem_nhds ⟨hu, by simpa using huS⟩)
    refine hfu.sub (DifferentiableAt.fun_sum fun p hp => ?_)
    refine (differentiableAt_const _).mul ((differentiableAt_id.sub_const p).inv ?_)
    intro h; rw [id, sub_eq_zero] at h; exact huS (h ▸ hp)
  -- at a pole, `g₀` has a limit
  have hlim : ∀ q ∈ S, Tendsto g₀ (𝓝[≠] q) (𝓝 (limUnder (𝓝[≠] q) g₀)) := by
    intro q hq
    have hqU : q ∈ U := hRU (by
      obtain ⟨h1, h2, h3, h4⟩ := hS q hq
      simp only [closedRect, mem_reProdIm]
      exact ⟨Icc_subset_uIcc ⟨h1.le, h2.le⟩, Icc_subset_uIcc ⟨h3.le, h4.le⟩⟩)
    refine tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hqU), eventually_nmem_finset_punctured (S := S) q]
        with v hvU hvS
      exact hg₀d v hvU hvS
    · rw [Asymptotics.isLittleO_iff_tendsto']
      swap
      · filter_upwards [self_mem_nhdsWithin] with v hv h
        exact absurd h (inv_ne_zero (sub_ne_zero.2 hv))
      -- `(g₀ v - g₀ q) / (v - q)⁻¹ = (v - q) f v - r q - ∑_{p ≠ q} ... - (v - q) g₀ q`
      have hE : ∀ᶠ v in 𝓝[≠] q, (g₀ v - g₀ q) / (v - q)⁻¹ =
          ((v - q) * f v - r q) - (v - q) * ∑ p ∈ S.erase q, r p * (v - p)⁻¹ - (v - q) * g₀ q := by
        filter_upwards [self_mem_nhdsWithin] with v hv
        have hvq : v - q ≠ 0 := sub_ne_zero.2 hv
        have e : g₀ v = f v - (r q * (v - q)⁻¹ + ∑ p ∈ S.erase q, r p * (v - p)⁻¹) := by
          simp only [hg₀]; rw [Finset.add_sum_erase S (fun p => r p * (v - p)⁻¹) hq]
        rw [div_inv_eq_mul, e]
        linear_combination (-r q) * inv_mul_cancel₀ hvq
      refine Tendsto.congr' (EventuallyEq.symm hE) ?_
      have h0 : (0 : ℂ) = (r q - r q) - (q - q) * ∑ p ∈ S.erase q, r p * (q - p)⁻¹ -
          (q - q) * g₀ q := by simp
      rw [h0]
      refine ((((hres q hq).sub tendsto_const_nhds)).sub ?_).sub ?_
      · refine Tendsto.mul ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds) ?_
        refine tendsto_finsetSum _ fun p hp => ?_
        have hpq : q - p ≠ 0 := sub_ne_zero.2 (fun h => (Finset.ne_of_mem_erase hp) h.symm)
        exact (continuousAt_const.mul
          ((continuous_id.sub continuous_const).continuousAt.inv₀ hpq)).tendsto.mono_left
            nhdsWithin_le_nhds
      · exact ((continuous_id.sub continuous_const).mul continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
  -- the repaired holomorphic part
  set g : ℂ → ℂ := fun u => if u ∈ S then limUnder (𝓝[≠] u) g₀ else g₀ u with hg
  have hgg₀ : ∀ u, u ∉ S → g =ᶠ[𝓝 u] g₀ := fun u hu => by
    filter_upwards [eventually_nmem_finset_nhds hu] with v hv
    simp [hg, hv]
  have hgc : ContinuousOn g (closedRect z w) := by
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    by_cases huS : u ∈ S
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have hgu : g u = limUnder (𝓝[≠] u) g₀ := by simp [hg, huS]
      rw [hgu]
      refine (hlim u huS).congr' ?_
      filter_upwards [eventually_nmem_finset_punctured (S := S) u] with v hv
      simp [hg, hv]
    · exact ((hg₀d u (hRU hu) huS).continuousAt).congr (hgg₀ u huS).symm
  have hgd : ∀ x ∈ Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im) \
      (S : Set ℂ), DifferentiableAt ℂ g x := by
    intro x hx
    have hxS : x ∉ S := by simpa using hx.2
    have hxU : x ∈ U := hRU (by
      have h := hx.1
      simp only [mem_reProdIm] at h
      simp only [closedRect, mem_reProdIm, uIcc]
      exact ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩)
    exact (hg₀d x hxU hxS).congr_of_eventuallyEq (hgg₀ x hxS)
  refine rectIntegral_eq_of_decomp z w S hS r f g (S : Set ℂ) S.finite_toSet.countable hgc hgd ?_
  intro u hu
  have huS : u ∉ S := by simpa using hu.2
  simp [hg, huS, hg₀]

/-! ### R4: argument principle on rectangles -/

lemma InOpenRect.mem_closedRect {z w p : ℂ} (h : InOpenRect z w p) : p ∈ closedRect z w := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [closedRect, mem_reProdIm]
  exact ⟨Icc_subset_uIcc ⟨h1.le, h2.le⟩, Icc_subset_uIcc ⟨h3.le, h4.le⟩⟩

/-- Local computation: if `f = (u - ρ)^n g` near `ρ` with `g` analytic, `g ρ ≠ 0`, then
`(u - ρ) f'(u)/f(u) → n`. -/
lemma tendsto_sub_mul_logDeriv_aux {f g : ℂ → ℂ} {ρ : ℂ} (n : ℕ) (hga : AnalyticAt ℂ g ρ)
    (hg0 : g ρ ≠ 0) (hfg : ∀ᶠ z in 𝓝 ρ, f z = (z - ρ) ^ n • g z) :
    Tendsto (fun u => (u - ρ) * (deriv f u / f u)) (𝓝[≠] ρ) (𝓝 (n : ℂ)) := by
  have hfg' : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ n • g z := hfg
  have hgne : ∀ᶠ u in 𝓝 ρ, g u ≠ 0 := hga.continuousAt.eventually_ne hg0
  have hgan : ∀ᶠ u in 𝓝 ρ, AnalyticAt ℂ g u := hga.eventually_analyticAt
  have hE : ∀ᶠ u in 𝓝[≠] ρ, (u - ρ) * (deriv f u / f u) = n + (u - ρ) * (deriv g u / g u) := by
    filter_upwards [nhdsWithin_le_nhds hgne, nhdsWithin_le_nhds hgan,
      nhdsWithin_le_nhds hfg'.eventuallyEq_nhds, self_mem_nhdsWithin] with u hgu hgau hfu hu
    have hu' : u - ρ ≠ 0 := sub_ne_zero.2 hu
    have hd : deriv f u = n * (u - ρ) ^ (n - 1) * g u + (u - ρ) ^ n * deriv g u := by
      rw [hfu.deriv_eq]
      have h1 : HasDerivAt (fun z : ℂ => (z - ρ) ^ n) (n * (u - ρ) ^ (n - 1)) u := by
        simpa using ((hasDerivAt_id' u).sub_const ρ).fun_pow n
      have := h1.fun_mul hgau.differentiableAt.hasDerivAt
      simpa [smul_eq_mul] using this.deriv
    have hfu' : f u = (u - ρ) ^ n * g u := by simpa [smul_eq_mul] using hfu.self_of_nhds
    rw [hd, hfu']
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      field_simp
      push_cast
      ring
  refine Tendsto.congr' (EventuallyEq.symm hE) ?_
  have hc : ContinuousAt (fun u => (n : ℂ) + (u - ρ) * (deriv g u / g u)) ρ :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (hga.deriv.continuousAt.div hga.continuousAt hg0))
  simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

/-- The residue of `f'/f` at a point where `f` has finite order is the order. -/
lemma tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hne : analyticOrderAt f ρ ≠ ⊤) :
    Tendsto (fun u => (u - ρ) * (deriv f u / f u)) (𝓝[≠] ρ)
      (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
  obtain ⟨g, hga, hg0, hfg⟩ := (hf.analyticOrderNatAt_eq_iff hne).1 rfl
  exact tendsto_sub_mul_logDeriv_aux _ hga hg0 hfg

/-- **R4 (argument principle on a rectangle).** Let `f` be analytic on an open set `U`
containing the closed rectangle, with no zeros in `U` outside the finite set `S` of points of the
open rectangle. Then `∮ f'/f = 2πi ∑_{ρ ∈ S} ord_ρ f`. -/
theorem rectIntegral_logDeriv (z w : ℂ) (S : Finset ℂ) (hS : ∀ p ∈ S, InOpenRect z w p)
    (U : Set ℂ) (hU : IsOpen U) (hRU : closedRect z w ⊆ U) (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hz : ∀ u ∈ U, u ∉ S → f u ≠ 0) :
    rectIntegral (fun u => deriv f u / f u) z w =
      2 * Real.pi * I * ∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℂ) := by
  refine rectIntegral_eq_of_simplePoles z w S hS U hU hRU _ _ ?_ ?_
  · intro u hu
    have huS : u ∉ S := by simpa using hu.2
    exact (((hf.deriv u hu.1).differentiableAt).div (hf u hu.1).differentiableAt
      (hz u hu.1 huS)).differentiableWithinAt
  · intro ρ hρ
    have hρU : ρ ∈ U := hRU (hS ρ hρ).mem_closedRect
    refine tendsto_sub_mul_logDeriv (hf ρ hρU) ?_
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    have h1 : ∀ᶠ u in 𝓝[≠] ρ, f u ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hρU),
        eventually_nmem_finset_punctured (S := S) ρ] with u hu huS
      exact hz u hu huS
    have h2 : ∀ᶠ u in 𝓝[≠] ρ, f u = 0 := nhdsWithin_le_nhds htop
    obtain ⟨u, hu1, hu2⟩ := (h2.and h1).exists
    exact hu2 hu1

/-! ### E3: contour shift between two vertical lines (limit `T → ∞`) -/

/-- Horizontal edges vanish in the limit under uniform decay in the strip. -/
lemma tendsto_horizontal_edge {f : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ σ ∈ Icc a b, ∀ t : ℝ, T₀ ≤ |t| → ‖f (σ + t * I)‖ ≤ ε)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun n : ℕ => ∫ x : ℝ in a..b, f (x + ((s * n : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hba : 0 < b - a := by linarith
  obtain ⟨T₀, hT₀⟩ := hdecay (ε / (2 * (b - a))) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge T₀
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_zero_right]
  have hbound : ∀ x ∈ uIoc a b, ‖f (x + ((s * n : ℝ) : ℂ) * I)‖ ≤ ε / (2 * (b - a)) := by
    intro x hx
    rw [uIoc_of_le hab.le] at hx
    refine hT₀ x ⟨hx.1.le, hx.2⟩ _ ?_
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    rcases hs with rfl | rfl <;> simp <;> linarith
  calc ‖∫ x : ℝ in a..b, f (x + ((s * n : ℝ) : ℂ) * I)‖ ≤ ε / (2 * (b - a)) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε / 2 := by rw [abs_of_pos hba]; field_simp
    _ < ε := by linarith

/-- **E3 (contour shift).** Let `a < b`, `f` complex differentiable on an open set containing the
closed strip `a ≤ Re s ≤ b` except at a finite set `S` of simple poles in the open strip with
residues `r p`, integrable on the two vertical lines, and `‖f(σ+it)‖ → 0` as `|t| → ∞` uniformly
in `σ ∈ [a,b]`. Then `∫_ℝ f(b+it) dt - ∫_ℝ f(a+it) dt = 2π ∑_{p ∈ S} r p`. -/
theorem integral_vertical_sub_eq (a b : ℝ) (hab : a < b) (S : Finset ℂ)
    (hS : ∀ p ∈ S, a < p.re ∧ p.re < b) (U : Set ℂ) (hU : IsOpen U)
    (hUs : {z : ℂ | a ≤ z.re ∧ z.re ≤ b} ⊆ U) (f : ℂ → ℂ) (r : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f (U \ (S : Set ℂ)))
    (hres : ∀ p ∈ S, Tendsto (fun u => (u - p) * f u) (𝓝[≠] p) (𝓝 (r p)))
    (hia : Integrable (fun t : ℝ => f (a + t * I))) (hib : Integrable (fun t : ℝ => f (b + t * I)))
    (hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ σ ∈ Icc a b, ∀ t : ℝ, T₀ ≤ |t| → ‖f (σ + t * I)‖ ≤ ε) :
    (∫ t : ℝ, f (b + t * I)) - (∫ t : ℝ, f (a + t * I)) = 2 * Real.pi * ∑ p ∈ S, r p := by
  -- the rectangle identity for every large `n`
  have hev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ S, |p.im| < n := by
    rw [Filter.eventually_all_finset]
    intro p _
    obtain ⟨N, hN⟩ := exists_nat_gt |p.im|
    filter_upwards [eventually_ge_atTop N] with n hn
    exact lt_of_lt_of_le hN (by exact_mod_cast hn)
  have hrect : ∀ᶠ n : ℕ in atTop,
      (∫ x : ℝ in a..b, f (x + ((-1 * n : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in a..b, f (x + ((1 * n : ℝ) : ℂ) * I)) +
        I * ((∫ y : ℝ in (-(n : ℝ))..n, f (b + y * I)) -
          (∫ y : ℝ in (-(n : ℝ))..n, f (a + y * I))) = 2 * Real.pi * I * ∑ p ∈ S, r p := by
    filter_upwards [hev] with n hn
    have hR := rectIntegral_eq_of_simplePoles (⟨a, -(n : ℝ)⟩ : ℂ) (⟨b, (n : ℝ)⟩ : ℂ) S
      (fun p hp => by
        have h1 := hn p hp
        rw [abs_lt] at h1
        exact ⟨(hS p hp).1, (hS p hp).2, show -(n : ℝ) < p.im by linarith [h1.1],
          show p.im < (n : ℝ) by linarith [h1.2]⟩)
      U hU (fun z hz => hUs (by
        simp only [closedRect, mem_reProdIm, uIcc_of_le hab.le] at hz
        exact ⟨hz.1.1, hz.1.2⟩)) f r hf hres
    rw [← hR]
    unfold rectIntegral
    simp only [neg_mul, one_mul, smul_eq_mul]
    ring
  -- limits
  have hVb := intervalIntegral_tendsto_integral hib
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hVa := intervalIntegral_tendsto_integral hia
    (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hB := tendsto_horizontal_edge hab hdecay (-1) (Or.inr rfl)
  have hT := tendsto_horizontal_edge hab hdecay 1 (Or.inl rfl)
  have hlim := (hB.sub hT).add ((hVb.sub hVa).const_mul I)
  have hlim' : Tendsto (fun n : ℕ =>
      (∫ x : ℝ in a..b, f (x + ((-1 * n : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in a..b, f (x + ((1 * n : ℝ) : ℂ) * I)) +
        I * ((∫ y : ℝ in (-(n : ℝ))..n, f (b + y * I)) -
          (∫ y : ℝ in (-(n : ℝ))..n, f (a + y * I)))) atTop
      (𝓝 (2 * Real.pi * I * ∑ p ∈ S, r p)) :=
    tendsto_const_nhds.congr' (hrect.mono fun n hn => hn.symm)
  have huniq := tendsto_nhds_unique (by simpa [Function.comp_def] using hlim) hlim'
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have key : I * ((∫ t : ℝ, f (b + t * I)) - (∫ t : ℝ, f (a + t * I))) =
      I * (2 * Real.pi * ∑ p ∈ S, r p) := by
    linear_combination huniq
  exact mul_left_cancel₀ hI key

end

end Goldbach.Pilot

#print axioms Goldbach.Pilot.rectIntegral_inv_sub
#print axioms Goldbach.Pilot.rectIntegral_eq_of_decomp
#print axioms Goldbach.Pilot.rectIntegral_eq_of_simplePoles
#print axioms Goldbach.Pilot.rectIntegral_logDeriv
#print axioms Goldbach.Pilot.integral_vertical_sub_eq
