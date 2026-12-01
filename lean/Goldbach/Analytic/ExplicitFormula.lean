/-
Faz 5 M3. Paper Lemma 5.8 (`lem:P3c`, explicit formula in Laplace form), proof steps
"Residues" and "Rectangle" (notes `lemmas_4c_part1.md` P3c steps 2–5, with Lemma H′ in place of
Lemma H, `lemmas_4c_part3.md` §11.3).

Main results of this file:
* `rect_identity`: for χ primitive (any modulus `q ≥ 1`; GRH not assumed), `Y ≠ 0`, and heights
  `T₋, T₊ > 0` such that `L(σ ± iT_±, χ) ≠ 0` for `σ ∈ [-1/2, 2]`, the boundary integral of
  `F(s) = -(L'/L)(s,χ) Γ(s) Y^{-s}` over the rectangle `[-1/2, 2] × [-T₋, T₊]` equals
  `2πi (𝟙_{q=1} Y^{-1} + R₀(χ,Y) - ∑_{ρ} m_ρ Γ(ρ) Y^{-ρ})`, the sum over the (finitely many)
  zeros `ρ` with `0 < Re ρ < 1`, `-T₋ < Im ρ < T₊`, counted with multiplicity `m_ρ`;
* `rect_identity_goodHeights`: the same along the good heights of Lemma H′ (D1, D2), for every
  `T₀ ≥ 12`, with the bound `‖L'/L‖ ≤ A′(T₀+1)` on the horizontal edges;
* `norm_horizontal_edge_le`: the bound of the paper for a horizontal edge.
-/
import Goldbach.Analytic.ExplicitPrereq
import Goldbach.Analytic.GoodHeights
import Goldbach.Analytic.GammaDecay

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

variable {q : ℕ} [NeZero q]

/-- Zeros of `L(·,χ)` with `0 < Re ρ < 1` and `-T₋ < Im ρ < T₊` (open rectangle). -/
def zeroRect (χ : DirichletCharacter ℂ q) (Tm Tp : ℝ) : Set ℂ :=
  {ρ | 0 < ρ.re ∧ ρ.re < 1 ∧ -Tm < ρ.im ∧ ρ.im < Tp ∧ LFunction χ ρ = 0}

lemma zeroRect_finite {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (Tm Tp : ℝ) :
    (zeroRect χ Tm Tp).Finite := by
  refine (bmorZeroSet_finite hχ (max Tm Tp)).subset ?_
  rintro ρ ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, abs_le.2 ⟨?_, ?_⟩, h5⟩
  · have := le_max_left Tm Tp; linarith
  · exact h4.le.trans (le_max_right _ _)

/-- Lower-left corner `-1/2 - iT₋`. -/
def zC (Tm : ℝ) : ℂ := ⟨-1 / 2, -Tm⟩

/-- Upper-right corner `2 + iT₊`. -/
def wC (Tp : ℝ) : ℂ := ⟨2, Tp⟩

/-- The residue of `F` at a pole `p` in the strip: `R₀(χ,Y)` at `0`, `Y^{-1}` at `1` (`q = 1`),
`-m_p Γ(p) Y^{-p}` at a zero `p`. -/
def resF (χ : DirichletCharacter ℂ q) (Y p : ℂ) : ℂ :=
  if p = 0 then R0 χ Y else if p = 1 then Y ^ (-(1 : ℂ)) else
    -(analyticOrderNatAt (LFunction χ) p : ℂ) * Gamma p * Y ^ (-p)

/-- **Rectangle identity** (paper Lemma 5.8, proof steps "Residues" and "Rectangle"). -/
theorem rect_identity {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {Y : ℂ} (hY : Y ≠ 0)
    {Tm Tp : ℝ} (hTm : 0 < Tm) (hTp : 0 < Tp)
    (hp : ∀ σ ∈ Icc (-1 / 2 : ℝ) 2, LFunction χ ((σ : ℂ) + (Tp : ℂ) * I) ≠ 0)
    (hm : ∀ σ ∈ Icc (-1 / 2 : ℝ) 2, LFunction χ ((σ : ℂ) - (Tm : ℂ) * I) ≠ 0) :
    rectIntegral (explicitIntegrand χ Y) (zC Tm) (wC Tp) =
      2 * Real.pi * I * ((if q = 1 then Y ^ (-(1 : ℂ)) else 0) + R0 χ Y +
        ∑ ρ ∈ (zeroRect_finite hχ Tm Tp).toFinset,
          -(analyticOrderNatAt (LFunction χ) ρ : ℂ) * Gamma ρ * Y ^ (-ρ)) := by
  classical
  set Zf := (zeroRect_finite hχ Tm Tp).toFinset with hZf
  set E1 : Finset ℂ := if q = 1 then {1} else ∅ with hE1
  set S : Finset ℂ := insert 0 (Zf ∪ E1) with hS
  have hmemZ : ∀ ρ, ρ ∈ Zf ↔ ρ ∈ zeroRect χ Tm Tp := fun ρ => Set.Finite.mem_toFinset _
  have hzre : (zC Tm).re = -1 / 2 := rfl
  have hzim : (zC Tm).im = -Tm := rfl
  have hwre : (wC Tp).re = 2 := rfl
  have hwim : (wC Tp).im = Tp := rfl
  -- the poles lie in the open rectangle
  have hSin : ∀ p ∈ S, InOpenRect (zC Tm) (wC Tp) p := by
    intro p hp
    simp only [InOpenRect, hzre, hzim, hwre, hwim]
    rcases Finset.mem_insert.1 hp with rfl | hp
    · simp only [zero_re, zero_im]; exact ⟨by norm_num, by norm_num, by linarith, hTp⟩
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨h1, h2, h3, h4, -⟩ := (hmemZ p).1 hp
      exact ⟨by linarith, by linarith, h3, h4⟩
    · rw [hE1] at hp
      split_ifs at hp
      · rw [Finset.mem_singleton.1 hp]
        simp only [one_re, one_im]; exact ⟨by norm_num, by norm_num, by linarith, hTp⟩
      · simp at hp
  -- the open set `U`
  set B : Set ℂ := {s | -1 < s.re ∧ s.re < 3 ∧ -(Tm + 1) < s.im ∧ s.im < Tp + 1} with hB
  set Bad : Set ℂ := Goldbach.bmorZeroSet χ (max Tm Tp + 1) \ closedRect (zC Tm) (wC Tp)
    with hBad
  have hBadf : Bad.Finite := (bmorZeroSet_finite hχ _).subset sdiff_subset
  set U : Set ℂ := B \ Bad with hU
  have hBo : IsOpen B :=
    (isOpen_lt continuous_const continuous_re).and ((isOpen_lt continuous_re continuous_const).and
      ((isOpen_lt continuous_const continuous_im).and (isOpen_lt continuous_im continuous_const)))
  have hUo : IsOpen U := hBo.sdiff hBadf.isClosed
  have hrect : ∀ s ∈ closedRect (zC Tm) (wC Tp),
      -1 / 2 ≤ s.re ∧ s.re ≤ 2 ∧ -Tm ≤ s.im ∧ s.im ≤ Tp := by
    intro s hs
    simp only [closedRect, mem_reProdIm, hzre, hzim, hwre, hwim] at hs
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hs
    exact ⟨hs.1.1, hs.1.2, hs.2.1, hs.2.2⟩
  have hRU : closedRect (zC Tm) (wC Tp) ⊆ U := by
    intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := hrect s hs
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, fun h => h.2 hs⟩
  -- holomorphy off the poles
  have hf : DifferentiableOn ℂ (explicitIntegrand χ Y) (U \ (S : Set ℂ)) := by
    rintro s ⟨⟨hsB, hsBad⟩, hsS⟩
    have hsS' : s ∉ S := hsS
    have hs0 : s ≠ 0 := fun h => hsS' (by rw [h]; exact Finset.mem_insert_self _ _)
    have hs1 : q = 1 → s ≠ 1 := fun hq h => hsS' (by
      rw [h, hS, hE1, ite_eq_left hq]; simp)
    have hL : LFunction χ s ≠ 0 := by
      intro hz
      obtain ⟨h1, h2⟩ := lemmaZ_4_zero_mem_wide hχ hsB.1 hs0 hs1 hz
      have hbm : s ∈ Goldbach.bmorZeroSet χ (max Tm Tp + 1) := by
        refine ⟨h1, h2, abs_le.2 ⟨?_, ?_⟩, hz⟩
        · have := le_max_left Tm Tp; linarith [hsB.2.2.1]
        · have := le_max_right Tm Tp; linarith [hsB.2.2.2]
      have hsr : s ∈ closedRect (zC Tm) (wC Tp) := by
        by_contra hc; exact hsBad ⟨hbm, hc⟩
      obtain ⟨r1, r2, r3, r4⟩ := hrect s hsr
      rcases eq_or_lt_of_le r4 with he | hlt
      · apply hp s.re ⟨r1, r2⟩
        have e : (s.re : ℂ) + (Tp : ℂ) * I = s := by
          apply Complex.ext <;> simp [he]
        rw [e]; exact hz
      rcases eq_or_lt_of_le r3 with he | hgt
      · apply hm s.re ⟨r1, r2⟩
        have e : (s.re : ℂ) - (Tm : ℂ) * I = s := by
          apply Complex.ext <;> simp [← he]
        rw [e]; exact hz
      exact hsS' (Finset.mem_insert_of_mem (Finset.mem_union_left _
        ((hmemZ s).2 ⟨h1, h2, hgt, hlt, hz⟩)))
    exact (lemmaZ_4_differentiableAt_wide hχ hY hsB.1 hs0 hs1 hL).differentiableWithinAt
  -- residues
  set a : ℂ → ℂ := fun p => if p = 0 then -(ordZero χ : ℂ) else 0 with ha
  have hres : ∀ p ∈ S, Tendsto (fun u => (u - p) * (explicitIntegrand χ Y u -
      a p * ((u - p) ^ 2)⁻¹)) (𝓝[≠] p) (𝓝 (resF χ Y p)) := by
    intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp'
    · simp only [ha, resF, ite_eq_left rfl]
      exact tendsto_residue_origin hχ hY
    rcases Finset.mem_union.1 hp' with hpZ | hpE
    · obtain ⟨h1, h2, -, -, -⟩ := (hmemZ p).1 hpZ
      have hp0 : p ≠ 0 := fun h => by rw [h] at h1; simp at h1
      have hp1 : p ≠ 1 := fun h => by rw [h] at h2; simp at h2
      simp only [ha, resF, ite_eq_right hp0, ite_eq_right hp1, zero_mul, sub_zero]
      exact tendsto_residue_rho hχ Y h1 h2
    · rw [hE1] at hpE
      split_ifs at hpE with hq
      · rw [Finset.mem_singleton.1 hpE]
        subst hq
        simp only [ha, resF, one_ne_zero, ite_false, ite_true, zero_mul, sub_zero]
        exact tendsto_residue_one χ Y
      · simp at hpE
  rw [rectIntegral_eq_of_poles2 (zC Tm) (wC Tp) S hSin U hUo hRU _ a (resF χ Y) hf hres]
  congr 1
  -- evaluate the sum of residues
  have h0 : (0 : ℂ) ∉ Zf ∪ E1 := by
    intro h
    rcases Finset.mem_union.1 h with h | h
    · have := ((hmemZ 0).1 h).1; simp at this
    · rw [hE1] at h; split_ifs at h <;> simp at h
  have hdisj : Disjoint Zf E1 := by
    rw [Finset.disjoint_left]
    intro p hpZ hpE
    rw [hE1] at hpE
    split_ifs at hpE
    · rw [Finset.mem_singleton.1 hpE] at hpZ
      have := ((hmemZ 1).1 hpZ).2.1; simp at this
    · simp at hpE
  rw [hS, Finset.sum_insert h0, Finset.sum_union hdisj]
  have hZsum : ∑ p ∈ Zf, resF χ Y p =
      ∑ ρ ∈ Zf, -(analyticOrderNatAt (LFunction χ) ρ : ℂ) * Gamma ρ * Y ^ (-ρ) := by
    refine Finset.sum_congr rfl fun p hpZ => ?_
    obtain ⟨h1, h2, -, -, -⟩ := (hmemZ p).1 hpZ
    have hp0 : p ≠ 0 := fun h => by rw [h] at h1; simp at h1
    have hp1 : p ≠ 1 := fun h => by rw [h] at h2; simp at h2
    simp only [resF, ite_eq_right hp0, ite_eq_right hp1]
  have hEsum : ∑ p ∈ E1, resF χ Y p = if q = 1 then Y ^ (-(1 : ℂ)) else 0 := by
    rw [hE1]
    split_ifs
    · simp [resF]
    · simp
  rw [hZsum, hEsum, show resF χ Y 0 = R0 χ Y by simp [resF]]
  ring

/-! ### Horizontal edges (paper Lemma 5.8, proof step "Rectangle", bound and limit `0`) -/

/-- `‖Y^{-(σ+it)}‖ ≤ (‖Y‖^{1/2} + ‖Y‖^{-2}) e^{|arg Y| |t|}` for `-1/2 ≤ σ ≤ 2` (eq:Ys). -/
lemma norm_cpow_neg_le {Y : ℂ} (hY : Y ≠ 0) {σ t : ℝ} (h1 : -1 / 2 ≤ σ) (h2 : σ ≤ 2) :
    ‖Y ^ (-((σ : ℂ) + t * I))‖ ≤
      (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) * Real.exp (|arg Y| * |t|) := by
  rw [norm_cpow_of_ne_zero hY]
  have hre : (-((σ : ℂ) + t * I)).re = -σ := by simp
  have him : (-((σ : ℂ) + t * I)).im = -t := by simp
  rw [hre, him]
  have hpos : 0 < ‖Y‖ := norm_pos_iff.2 hY
  have hA : ‖Y‖ ^ (-σ) ≤ ‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ) := by
    rcases le_or_gt 1 ‖Y‖ with h | h
    · have := Real.rpow_le_rpow_of_exponent_le h (show -σ ≤ 1 / 2 by linarith)
      linarith [Real.rpow_nonneg hpos.le (-2 : ℝ)]
    · have := Real.rpow_le_rpow_of_exponent_ge hpos h.le (show -2 ≤ -σ by linarith)
      linarith [Real.rpow_nonneg hpos.le (1 / 2 : ℝ)]
  have hB : 1 / Real.exp (arg Y * -t) ≤ Real.exp (|arg Y| * |t|) := by
    rw [one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    have := le_abs_self (arg Y * t)
    rw [abs_mul] at this
    linarith
  rw [div_eq_mul_one_div]
  exact mul_le_mul hA hB (by positivity) (by positivity)

/-- Pointwise bound for `F` on a horizontal line `Im s = t`, `|t| ≥ 1`, given `‖L'/L‖ ≤ A`
(Lemma G(5) and (eq:Ys)). -/
theorem norm_explicitIntegrand_le {χ : DirichletCharacter ℂ q} {Y : ℂ} (hY : Y ≠ 0)
    {σ t A : ℝ} (h1 : -1 / 2 ≤ σ) (h2 : σ ≤ 2) (ht : 1 ≤ |t|)
    (hA : ‖deriv (LFunction χ) ((σ : ℂ) + t * I) / LFunction χ ((σ : ℂ) + t * I)‖ ≤ A) :
    ‖explicitIntegrand χ Y ((σ : ℂ) + t * I)‖ ≤
      A * (Real.exp 1 * √Real.pi * (Real.pi * |t| / 2) ^ 2 * Real.exp (-(Real.pi * |t| / 2))) *
        ((‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) * Real.exp (|arg Y| * |t|)) := by
  unfold explicitIntegrand
  rw [norm_mul, norm_mul, norm_neg]
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  exact mul_le_mul (mul_le_mul hA (norm_Gamma_strip σ t h1 h2 ht) (norm_nonneg _) hA0)
    (norm_cpow_neg_le hY h1 h2) (norm_nonneg _) (mul_nonneg hA0 (by positivity))

/-- **Horizontal edge bound** (paper Lemma 5.8, proof, "Rectangle"): for `Re Y > 0`,
`1 ≤ T₀ ≤ |t| ≤ T₀ + 1` and `‖L'/L(σ+it)‖ ≤ A` on `σ ∈ [-1/2, 2]`,
`‖∫_{-1/2}^{2} F(x+it) dx‖ ≤ (5/2) A e√π (π(T₀+1)/2)² (‖Y‖^{1/2}+‖Y‖^{-2}) e^{-ε_Y T₀}`,
`ε_Y = π/2 - |arg Y| > 0`. (The paper has the factor `1/(2π)` in front and `M_Γ ≤ √π`,
`max` in place of the sum.) -/
theorem norm_horizontal_edge_le {χ : DirichletCharacter ℂ q} {Y : ℂ} (hYre : 0 < Y.re)
    {t T₀ A : ℝ} (hT₀ : 1 ≤ T₀) (ht1 : T₀ ≤ |t|) (ht2 : |t| ≤ T₀ + 1)
    (hA : ∀ σ ∈ Icc (-1 / 2 : ℝ) 2,
      ‖deriv (LFunction χ) ((σ : ℂ) + t * I) / LFunction χ ((σ : ℂ) + t * I)‖ ≤ A) :
    ‖∫ x in (-1 / 2 : ℝ)..2, explicitIntegrand χ Y ((x : ℂ) + t * I)‖ ≤
      5 / 2 * (A * (Real.exp 1 * √Real.pi * (Real.pi * (T₀ + 1) / 2) ^ 2) *
        (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
          Real.exp (-((Real.pi / 2 - |arg Y|) * T₀))) := by
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  have harg : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYre)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 ⟨by norm_num, by norm_num⟩)
  have hbound : ∀ x ∈ uIoc (-1 / 2 : ℝ) 2, ‖explicitIntegrand χ Y ((x : ℂ) + t * I)‖ ≤
      A * (Real.exp 1 * √Real.pi * (Real.pi * (T₀ + 1) / 2) ^ 2) *
        (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) * Real.exp (-((Real.pi / 2 - |arg Y|) * T₀)) := by
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have hx' : x ∈ Icc (-1 / 2 : ℝ) 2 := ⟨hx.1.le, hx.2⟩
    refine (norm_explicitIntegrand_le hY hx'.1 hx'.2 (by linarith) (hA x hx')).trans ?_
    have hpi := Real.pi_pos
    have hC : 0 ≤ ‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ) := by positivity
    have hsq : (Real.pi * |t| / 2) ^ 2 ≤ (Real.pi * (T₀ + 1) / 2) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      have := mul_le_mul_of_nonneg_left ht2 hpi.le
      linarith
    have hexp : Real.exp (-(Real.pi * |t| / 2)) * Real.exp (|arg Y| * |t|) ≤
        Real.exp (-((Real.pi / 2 - |arg Y|) * T₀)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ Real.pi / 2 - |arg Y| by linarith)
      nlinarith
    calc A * (Real.exp 1 * √Real.pi * (Real.pi * |t| / 2) ^ 2 * Real.exp (-(Real.pi * |t| / 2))) *
          ((‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) * Real.exp (|arg Y| * |t|))
        = A * (Real.exp 1 * √Real.pi * (Real.pi * |t| / 2) ^ 2) *
          (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
            (Real.exp (-(Real.pi * |t| / 2)) * Real.exp (|arg Y| * |t|)) := by ring
      _ ≤ A * (Real.exp 1 * √Real.pi * (Real.pi * (T₀ + 1) / 2) ^ 2) *
          (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
            Real.exp (-((Real.pi / 2 - |arg Y|) * T₀)) := by
        apply mul_le_mul _ hexp (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hC
        apply mul_le_mul_of_nonneg_left _ hA0
        exact mul_le_mul_of_nonneg_left hsq (by positivity)
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans (le_of_eq ?_)
  rw [show |(2 : ℝ) - -1 / 2| = 5 / 2 by norm_num]
  ring

/-- `(x+1)^3 e^{-εx} → 0` as `x → ∞` (`ε > 0`). -/
lemma tendsto_cube_mul_exp_neg {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun x : ℝ => (x + 1) ^ 3 * Real.exp (-(ε * x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ε * (x + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_id).const_mul_atTop hε
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp h1
  have h3 := h2.const_mul (Real.exp ε / ε ^ 3)
  rw [mul_zero] at h3
  refine h3.congr fun x => ?_
  simp only [Function.comp_apply]
  rw [mul_pow, show -(ε * (x + 1)) = -(ε * x) + -ε by ring, Real.exp_add, Real.exp_neg ε]
  field_simp

/-- The horizontal-edge bound tends to `0` as `T₀ → ∞` (only this limit is used; the constant
`A′` of Lemma H′ enters nowhere else). -/
theorem tendsto_horizontal_bound {Y : ℂ} (hYre : 0 < Y.re) (A : ℝ) :
    Tendsto (fun T₀ : ℝ => 5 / 2 * (A * (T₀ + 1) * (Real.exp 1 * √Real.pi *
      (Real.pi * (T₀ + 1) / 2) ^ 2) * (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
        Real.exp (-((Real.pi / 2 - |arg Y|) * T₀)))) atTop (𝓝 0) := by
  have harg : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYre)
  have h := (tendsto_cube_mul_exp_neg (show 0 < Real.pi / 2 - |arg Y| by linarith)).const_mul
    (5 / 2 * (A * (Real.exp 1 * √Real.pi * (Real.pi / 2) ^ 2) *
      (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ))))
  rw [mul_zero] at h
  refine h.congr fun x => ?_
  ring

/-! ### The limit `T₀ → ∞` along the good heights of Lemma H′ -/

/-- The term `m_ρ Γ(ρ) Y^{-ρ}` of the zero sum, as a function on `ℂ` (it is `0` unless
`0 < Re ρ < 1` and `L(ρ,χ) = 0`, see `zeroTerm_eq_zero_of_ne`); the sum over `ℂ` is the sum
over the multiset `𝒵(χ)`. -/
def zeroTerm (χ : DirichletCharacter ℂ q) (Y ρ : ℂ) : ℂ :=
  if 0 < ρ.re ∧ ρ.re < 1 then (analyticOrderNatAt (LFunction χ) ρ : ℂ) * Gamma ρ * Y ^ (-ρ)
  else 0

lemma zeroTerm_eq_zero_of_ne {χ : DirichletCharacter ℂ q} {Y ρ : ℂ} (h : LFunction χ ρ ≠ 0) :
    zeroTerm χ Y ρ = 0 := by
  have : analyticOrderNatAt (LFunction χ) ρ = 0 := by
    simp [analyticOrderNatAt, analyticOrderAt_eq_zero.2 (Or.inr h)]
  simp [zeroTerm, this]

/-- Partial sums of the zero series over the rectangles converge to its sum, as the heights
tend to `∞`. -/
lemma tendsto_zeroSum {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {Y Zs : ℂ}
    (hZ : HasSum (zeroTerm χ Y) Zs) {Tm Tp : ℕ → ℝ} (hm : ∀ n : ℕ, (n : ℝ) ≤ Tm n)
    (hp : ∀ n : ℕ, (n : ℝ) ≤ Tp n) :
    Tendsto (fun n => ∑ ρ ∈ (zeroRect_finite hχ (Tm n) (Tp n)).toFinset, zeroTerm χ Y ρ)
      atTop (𝓝 Zs) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F0, hF0⟩ := Metric.tendsto_atTop.1 hZ ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (∑ ρ ∈ F0, |ρ.im|)
  refine ⟨N, fun n hn => ?_⟩
  set Zf := (zeroRect_finite hχ (Tm n) (Tp n)).toFinset
  have hsub : ∑ ρ ∈ Zf, zeroTerm χ Y ρ = ∑ ρ ∈ Zf ∪ F0, zeroTerm χ Y ρ := by
    refine Finset.sum_subset Finset.subset_union_left fun x hx hxn => ?_
    have hxF : x ∈ F0 := (Finset.mem_union.1 hx).resolve_left hxn
    by_contra hg
    have hstrip : 0 < x.re ∧ x.re < 1 := by
      by_contra hs; exact hg (by simp [zeroTerm, hs])
    have hL : LFunction χ x = 0 := by
      by_contra hL; exact hg (zeroTerm_eq_zero_of_ne hL)
    have him : |x.im| < n := by
      have h1 : |x.im| ≤ ∑ ρ ∈ F0, |ρ.im| :=
        Finset.single_le_sum (f := fun ρ : ℂ => |ρ.im|) (fun _ _ => abs_nonneg _) hxF
      have h2 : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    apply hxn
    rw [Set.Finite.mem_toFinset]
    refine ⟨hstrip.1, hstrip.2, ?_, ?_, hL⟩
    · have := neg_abs_le x.im; linarith [hm n]
    · have := le_abs_self x.im; linarith [hp n]
  rw [hsub]
  exact hF0 _ Finset.subset_union_right

/-- **Lemma 5.8 (P3c), limit step**, given the three analytic inputs that are not yet in Lean
(M3b): integrability on the right edge `Re s = 2` and on the left edge `Re s = -1/2`, and
summability of the zero series. Under (D1), (D2) (through Lemma H′) and for χ primitive,
`Re Y > 0`:
`(1/2π) ∫ F(2+it) dt = 𝟙_{q=1} Y^{-1} - ∑_ρ m_ρ Γ(ρ) Y^{-ρ} + R₀(χ,Y) + (1/2π) ∫ F(-1/2+it) dt`.
GRH is not used here (it enters only through the summability input). -/
theorem explicit_formula_of_inputs (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {Y : ℂ} (hYre : 0 < Y.re)
    (hright : Integrable (fun t : ℝ => explicitIntegrand χ Y ((2 : ℂ) + t * I)))
    (hleft : Integrable (fun t : ℝ => explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I)))
    {Zs : ℂ} (hZ : HasSum (zeroTerm χ Y) Zs) :
    1 / (2 * Real.pi) * ∫ t : ℝ, explicitIntegrand χ Y ((2 : ℂ) + t * I) =
      (if q = 1 then Y ^ (-(1 : ℂ)) else 0) - Zs + R0 χ Y +
        1 / (2 * Real.pi) * ∫ t : ℝ, explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I) := by
  classical
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  obtain ⟨A, hA⟩ := lemmaHprime hD1 hD2 hχ
  choose Tp hTp Tm hTm hPQ using
    fun n : ℕ => hA ((n : ℝ) + 12) (by linarith [n.cast_nonneg (α := ℝ)])
  set F := explicitIntegrand χ Y with hF
  set c : ℂ := if q = 1 then Y ^ (-(1 : ℂ)) else 0 with hc
  have hT0 : Tendsto (fun n : ℕ => (n : ℝ) + 12) atTop atTop :=
    tendsto_atTop_add_const_right _ 12 tendsto_natCast_atTop_atTop
  have hTp_pos : ∀ n, 0 < Tp n := fun n => by linarith [(hTp n).1, n.cast_nonneg (α := ℝ)]
  have hTm_pos : ∀ n, 0 < Tm n := fun n => by linarith [(hTm n).1, n.cast_nonneg (α := ℝ)]
  -- the rectangle identity for every `n`
  have hR : ∀ n, rectIntegral F (zC (Tm n)) (wC (Tp n)) =
      2 * Real.pi * I * (c + R0 χ Y -
        ∑ ρ ∈ (zeroRect_finite hχ (Tm n) (Tp n)).toFinset, zeroTerm χ Y ρ) := by
    intro n
    rw [rect_identity hχ hY (hTm_pos n) (hTp_pos n) (fun σ hσ => ((hPQ n).1 σ hσ).1)
      (fun σ hσ => ((hPQ n).2 σ hσ).1)]
    congr 1
    rw [← hc, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    obtain ⟨h1, h2, -⟩ := (Set.Finite.mem_toFinset _).1 hρ
    simp only [zeroTerm, h1, h2, and_self, ite_true]
    ring
  -- decomposition into edges
  set bot : ℕ → ℂ := fun n => ∫ x in (-1 / 2 : ℝ)..2, F ((x : ℂ) + ((-Tm n : ℝ) : ℂ) * I)
    with hbotd
  set top : ℕ → ℂ := fun n => ∫ x in (-1 / 2 : ℝ)..2, F ((x : ℂ) + ((Tp n : ℝ) : ℂ) * I)
    with htopd
  set rgt : ℕ → ℂ := fun n => ∫ y in (-Tm n)..(Tp n), F (((2 : ℝ) : ℂ) + (y : ℂ) * I)
    with hrgtd
  set lft : ℕ → ℂ := fun n => ∫ y in (-Tm n)..(Tp n), F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
    with hlftd
  have hdec : ∀ n, rectIntegral F (zC (Tm n)) (wC (Tp n)) =
      bot n - top n + I * rgt n - I * lft n := fun n => rfl
  -- horizontal edges → 0
  have hbot : Tendsto bot atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_horizontal_bound hYre A).comp hT0)
    have h12 : (1 : ℝ) ≤ (n : ℝ) + 12 := by linarith [n.cast_nonneg (α := ℝ)]
    have habs : |(-Tm n : ℝ)| = Tm n := by rw [abs_neg, abs_of_pos (hTm_pos n)]
    refine norm_horizontal_edge_le hYre h12 (by rw [habs]; exact (hTm n).1)
      (by rw [habs]; exact (hTm n).2) fun σ hσ => ?_
    have e : (σ : ℂ) + ((-Tm n : ℝ) : ℂ) * I = (σ : ℂ) - (Tm n : ℂ) * I := by push_cast; ring
    rw [e]
    exact ((hPQ n).2 σ hσ).2
  have htop : Tendsto top atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) ((tendsto_horizontal_bound hYre A).comp hT0)
    have h12 : (1 : ℝ) ≤ (n : ℝ) + 12 := by linarith [n.cast_nonneg (α := ℝ)]
    have habs : |(Tp n : ℝ)| = Tp n := abs_of_pos (hTp_pos n)
    exact norm_horizontal_edge_le hYre h12 (by rw [habs]; exact (hTp n).1)
      (by rw [habs]; exact (hTp n).2) fun σ hσ => ((hPQ n).1 σ hσ).2
  -- vertical edges → full integrals
  have hTpt : Tendsto Tp atTop atTop := tendsto_atTop_mono (fun n => (hTp n).1) hT0
  have hTmt : Tendsto (fun n => -Tm n) atTop atBot :=
    tendsto_atBot_mono (fun n => neg_le_neg (hTm n).1) (tendsto_neg_atTop_atBot.comp hT0)
  have eR : (fun y : ℝ => F (((2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      fun t : ℝ => F ((2 : ℂ) + t * I) := by
    funext y; push_cast; rfl
  have eL : (fun y : ℝ => F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      fun t : ℝ => F ((-1 / 2 : ℂ) + t * I) := by
    funext y; push_cast; rfl
  have hrgt : Tendsto rgt atTop (𝓝 (∫ t : ℝ, F ((2 : ℂ) + t * I))) := by
    have hint : Integrable (fun y : ℝ => F (((2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [eR]; exact hright
    have e2 : (∫ y : ℝ, F (((2 : ℝ) : ℂ) + (y : ℂ) * I)) = ∫ t : ℝ, F ((2 : ℂ) + t * I) := by
      rw [eR]
    have := intervalIntegral_tendsto_integral hint hTmt hTpt
    rw [e2] at this
    exact this
  have hlft : Tendsto lft atTop (𝓝 (∫ t : ℝ, F ((-1 / 2 : ℂ) + t * I))) := by
    have hint : Integrable (fun y : ℝ => F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) := by
      rw [eL]; exact hleft
    have e2 : (∫ y : ℝ, F (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
        ∫ t : ℝ, F ((-1 / 2 : ℂ) + t * I) := by
      rw [eL]
    have := intervalIntegral_tendsto_integral hint hTmt hTpt
    rw [e2] at this
    exact this
  have hzs := tendsto_zeroSum hχ hZ (Tm := Tm) (Tp := Tp)
    (fun n => by linarith [(hTm n).1]) (fun n => by linarith [(hTp n).1])
  -- uniqueness of limits
  have hL1 := ((hbot.sub htop).add (hrgt.const_mul I)).sub (hlft.const_mul I)
  have hL2 := ((tendsto_const_nhds (x := c + R0 χ Y)).sub hzs).const_mul (2 * Real.pi * I)
  have heq : ∀ n, bot n - top n + I * rgt n - I * lft n = 2 * Real.pi * I * (c + R0 χ Y -
      ∑ ρ ∈ (zeroRect_finite hχ (Tm n) (Tp n)).toFinset, zeroTerm χ Y ρ) := fun n => by
    rw [← hdec, hR]
  have key := tendsto_nhds_unique (hL1.congr heq) hL2
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : (∫ t : ℝ, F ((2 : ℂ) + t * I)) - ∫ t : ℝ, F ((-1 / 2 : ℂ) + t * I) =
      2 * Real.pi * (c + R0 χ Y - Zs) := by
    apply mul_left_cancel₀ hI
    linear_combination key
  generalize (∫ t : ℝ, F ((2 : ℂ) + t * I)) = Rr at h2 ⊢
  generalize (∫ t : ℝ, F ((-1 / 2 : ℂ) + t * I)) = Ll at h2 ⊢
  field_simp
  linear_combination h2

end

end Goldbach.Analytic
