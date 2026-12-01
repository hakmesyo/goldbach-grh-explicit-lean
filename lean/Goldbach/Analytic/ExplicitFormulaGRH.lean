/-
Faz 5 M3. Paper Lemma 5.8 (`lem:P3c`), proof step "Zero sum" (notes `lemmas_4c_part1.md` P3c
step 7, with Lemma W in place of Lemma S + majorants for the qualitative summability), and the
assembled explicit formula:
* `summable_zeroTerm`: under GRH, (D1), (D2): `∑_ρ m_ρ Γ(ρ) Y^{-ρ}` converges absolutely
  (`|Γ(ρ)Y^{-ρ}| ≤ √(2π)(|Y|^{1/2}+|Y|^{-2}) e^{-ε_Y|γ|}` and Lemma W(W3) window counts);
* `norm_zeroTerm_eq`: P3c(1), `|Γ(ρ) Y^{-ρ}| = |Y|^{-1/2} w_θ(γ)` on `Re ρ = 1/2`;
* `explicit_formula`: P3c (eq:explicit) for every `Re Y > 0`, assuming GRH, (D1), (D2), and the
  integrability of `F` on `Re s = -1/2` (the left-edge input; it follows from Lemma L11 of the
  paper, which is not yet in Lean — M3b);
* `R0_one_eq`: P3c*(2), `R₀(χ,1) = f_χ(1) - 𝟙_{q=1} + ∑_ρ Γ(ρ) - J(χ,1)` (same inputs).
-/
import Goldbach.Analytic.ExplicitFormula
import Goldbach.Analytic.RightEdge
import Goldbach.Analytic.WindowCount
import Goldbach.Analytic.GammaParts

open Complex Set Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-- `‖Γ(1/2+iγ)‖ ≤ √(2π) e^{-π|γ|/2}` (Lemma G(3)). -/
lemma norm_Gamma_half_le (y : ℝ) :
    ‖Gamma (1 / 2 + y * I)‖ ≤ √(2 * Real.pi) * Real.exp (-(Real.pi * |y|) / 2) := by
  have h1 := norm_Gamma_half_sq y
  have h2 := inv_cosh_le y
  have hpi := Real.pi_pos
  have hc : 0 < Real.cosh (Real.pi * y) := Real.cosh_pos _
  have hsq : ‖Gamma (1 / 2 + y * I)‖ ^ 2 ≤
      (√(2 * Real.pi) * Real.exp (-(Real.pi * |y|) / 2)) ^ 2 := by
    rw [h1, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have e : ((2 : ℕ) : ℝ) * (-(Real.pi * |y|) / 2) = -(Real.pi * |y|) := by push_cast; ring
    rw [e, div_eq_mul_one_div Real.pi]
    calc Real.pi * (1 / Real.cosh (Real.pi * y)) ≤ Real.pi * (2 * Real.exp (-(Real.pi * |y|))) :=
          mul_le_mul_of_nonneg_left h2 hpi.le
      _ = 2 * Real.pi * Real.exp (-(Real.pi * |y|)) := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

variable {q : ℕ} [NeZero q]

/-- A zero in the strip lies on the critical line under GRH. -/
lemma re_eq_half_of_GRH (hGRH : Goldbach.GRHHyp) {χ : DirichletCharacter ℂ q} {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : LFunction χ ρ = 0) : ρ.re = 1 / 2 :=
  hGRH q χ ρ h0 h1 hz

/-- **P3c(1)**: on `Re ρ = 1/2`, `|Γ(ρ) Y^{-ρ}| = |Y|^{-1/2} w_θ(γ)`,
`w_θ(γ) = √π (cosh πγ)^{-1/2} e^{γθ}`, `θ = arg Y`. -/
theorem norm_zeroTerm_eq {Y : ℂ} (hY : Y ≠ 0) (γ : ℝ) :
    ‖Gamma (1 / 2 + γ * I) * Y ^ (-(1 / 2 + γ * I))‖ =
      ‖Y‖ ^ (-(1 / 2 : ℝ)) * (√Real.pi * (Real.cosh (Real.pi * γ)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (γ * arg Y)) := by
  rw [norm_mul, norm_cpow_of_ne_zero hY]
  have hre : (-(1 / 2 + (γ : ℂ) * I)).re = -(1 / 2) := by simp
  have him : (-(1 / 2 + (γ : ℂ) * I)).im = -γ := by simp
  rw [hre, him]
  have hG : ‖Gamma (1 / 2 + γ * I)‖ = √Real.pi * (Real.cosh (Real.pi * γ)) ^ (-(1 / 2 : ℝ)) := by
    have h1 := norm_Gamma_half_sq γ
    have hc : 0 < Real.cosh (Real.pi * γ) := Real.cosh_pos _
    rw [← Real.sqrt_sq (norm_nonneg _), h1, Real.sqrt_div' _ hc.le, Real.rpow_neg hc.le,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  rw [hG]
  simp only [div_eq_mul_inv, ← Real.exp_neg]
  ring_nf

/-- `‖Γ(1/2+iγ) Y^{-(1/2+iγ)}‖ ≤ √(2π)(‖Y‖^{1/2}+‖Y‖^{-2}) e^{-(π/2-|arg Y|)|γ|}`. -/
lemma norm_Gamma_cpow_half_le {Y : ℂ} (hY : Y ≠ 0) (γ : ℝ) :
    ‖Gamma (1 / 2 + γ * I) * Y ^ (-(1 / 2 + γ * I))‖ ≤
      √(2 * Real.pi) * (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
        Real.exp (-((Real.pi / 2 - |arg Y|) * |γ|)) := by
  rw [norm_mul]
  have hg := norm_Gamma_half_le γ
  have hc := norm_cpow_neg_le hY (σ := 1 / 2) (t := γ) (by norm_num) (by norm_num)
  push_cast at hc
  calc ‖Gamma (1 / 2 + γ * I)‖ * ‖Y ^ (-(1 / 2 + γ * I))‖
      ≤ (√(2 * Real.pi) * Real.exp (-(Real.pi * |γ|) / 2)) *
          ((‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) * Real.exp (|arg Y| * |γ|)) :=
        mul_le_mul hg hc (norm_nonneg _) (by positivity)
    _ = √(2 * Real.pi) * (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
          (Real.exp (-(Real.pi * |γ|) / 2) * Real.exp (|arg Y| * |γ|)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Pointwise bound for the zero term under GRH. -/
lemma norm_zeroTerm_le (hGRH : Goldbach.GRHHyp) {χ : DirichletCharacter ℂ q} {Y : ℂ}
    (hY : Y ≠ 0) (ρ : ℂ) :
    ‖zeroTerm χ Y ρ‖ ≤ √(2 * Real.pi) * (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
      ((if 0 < ρ.re ∧ ρ.re < 1 ∧ LFunction χ ρ = 0 then
        (analyticOrderNatAt (LFunction χ) ρ : ℝ) else 0) *
          Real.exp (-((Real.pi / 2 - |arg Y|) * |ρ.im|))) := by
  have hK : 0 ≤ √(2 * Real.pi) * (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) := by positivity
  by_cases hs : 0 < ρ.re ∧ ρ.re < 1
  · by_cases hz : LFunction χ ρ = 0
    · rw [ite_eq_left ⟨hs.1, hs.2, hz⟩]
      have hhalf := re_eq_half_of_GRH hGRH hs.1 hs.2 hz
      have hρ' : (1 / 2 : ℂ) + (ρ.im : ℂ) * I = ρ := by
        apply Complex.ext <;> simp [hhalf]
      simp only [zeroTerm, ite_eq_left hs]
      rw [mul_assoc, norm_mul, norm_natCast]
      have hb : ‖Gamma ρ * Y ^ (-ρ)‖ ≤ √(2 * Real.pi) * (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
          Real.exp (-((Real.pi / 2 - |arg Y|) * |ρ.im|)) := by
        have := norm_Gamma_cpow_half_le hY ρ.im
        rwa [hρ'] at this
      calc (analyticOrderNatAt (LFunction χ) ρ : ℝ) * ‖Gamma ρ * Y ^ (-ρ)‖
          ≤ (analyticOrderNatAt (LFunction χ) ρ : ℝ) * (√(2 * Real.pi) *
              (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) *
                Real.exp (-((Real.pi / 2 - |arg Y|) * |ρ.im|))) :=
            mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
        _ = _ := by ring
    · rw [zeroTerm_eq_zero_of_ne hz, norm_zero]
      exact mul_nonneg hK (by simp [hz])
  · simp only [zeroTerm, ite_eq_right hs, norm_zero]
    refine mul_nonneg hK ?_
    rw [ite_eq_right (fun h => hs ⟨h.1, h.2.1⟩), zero_mul]

/-- Sum of the multiplicities over a finite set of points with ordinates in `[a, b]` is at most
the window count `N_χ([a,b])`. -/
lemma sum_mult_le_windowCount {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {a b : ℝ}
    (s : Finset ℂ) (hs : ∀ ρ ∈ s, a ≤ ρ.im ∧ ρ.im ≤ b) :
    ∑ ρ ∈ s, (if 0 < ρ.re ∧ ρ.re < 1 ∧ LFunction χ ρ = 0 then
      (analyticOrderNatAt (LFunction χ) ρ : ℝ) else 0) ≤ (windowCount χ a b : ℝ) := by
  classical
  have hWf : (zeroWindow χ a b).Finite := by
    refine (bmorZeroSet_finite hχ (max |a| |b|)).subset ?_
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, abs_le.2 ⟨?_, ?_⟩, h5⟩
    · have := neg_abs_le a; have := le_max_left |a| |b|; linarith
    · have := le_abs_self b; have := le_max_right |a| |b|; linarith
  rw [windowCount, finsum_mem_eq_finite_toFinset_sum _ hWf, Nat.cast_sum, ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  rw [Set.Finite.mem_toFinset]
  obtain ⟨h1, h2, h3⟩ := hρ.2
  exact ⟨h1, h2, (hs ρ hρ.1).1, (hs ρ hρ.1).2, h3⟩

/-- **Zero sum, absolute convergence** (paper Lemma 5.8(1), proof "Zero sum"): under GRH, (D1),
(D2), for χ primitive and `Re Y > 0`, `∑_ρ m_ρ Γ(ρ) Y^{-ρ}` converges absolutely. -/
theorem summable_zeroTerm (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used)
    (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {Y : ℂ}
    (hYre : 0 < Y.re) : Summable fun ρ => ‖zeroTerm χ Y ρ‖ := by
  classical
  have hY : Y ≠ 0 := fun h => by rw [h] at hYre; simp at hYre
  have harg : |arg Y| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hYre)
  set ε := Real.pi / 2 - |arg Y| with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set K := √(2 * Real.pi) * (‖Y‖ ^ (1 / 2 : ℝ) + ‖Y‖ ^ (-2 : ℝ)) with hK
  have hK0 : 0 ≤ K := by positivity
  set m' : ℂ → ℝ := fun ρ => if 0 < ρ.re ∧ ρ.re < 1 ∧ LFunction χ ρ = 0 then
    (analyticOrderNatAt (LFunction χ) ρ : ℝ) else 0 with hm'
  have hm'0 : ∀ ρ, 0 ≤ m' ρ := fun ρ => by
    simp only [hm']; split_ifs <;> positivity
  set f : ℂ → ℝ := fun ρ => m' ρ * Real.exp (-(ε * |ρ.im|)) with hf
  have hf0 : ∀ ρ, 0 ≤ f ρ := fun ρ => mul_nonneg (hm'0 ρ) (Real.exp_pos _).le
  set b : ℕ → ℝ := fun k => 2 * cW q * Real.log ((k : ℝ) + 9) * Real.exp (-(ε * k)) with hb
  have hcW := cW_nonneg q
  have hb0 : ∀ k, 0 ≤ b k := fun k => by
    have : 0 ≤ Real.log ((k : ℝ) + 9) := Real.log_nonneg (by linarith [k.cast_nonneg (α := ℝ)])
    simp only [hb]; positivity
  have hbs : Summable b := by
    have h1 := (Real.summable_pow_mul_exp_neg_nat_mul 1 hε0).add
      ((Real.summable_pow_mul_exp_neg_nat_mul 0 hε0).mul_left 9)
    refine Summable.of_nonneg_of_le hb0 (fun k => ?_) (h1.mul_left (2 * cW q))
    have hl : Real.log ((k : ℝ) + 9) ≤ (k : ℝ) ^ 1 + 9 * (k : ℝ) ^ 0 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 9 by positivity)
      simp; linarith
    simp only [hb]
    have he : Real.exp (-(ε * k)) = Real.exp (-ε * k) := by ring_nf
    rw [he]
    have := mul_le_mul_of_nonneg_right hl (Real.exp_pos (-ε * k)).le
    nlinarith [Real.exp_pos (-ε * k)]
  -- finite sums of `f` are bounded by `∑ b`
  have hfin : ∀ u : Finset ℂ, ∑ ρ ∈ u, f ρ ≤ ∑' k, b k := by
    intro u
    set M : ℕ := u.sup fun ρ => ⌊|ρ.im|⌋₊
    have hmaps : ∀ ρ ∈ u, ⌊|ρ.im|⌋₊ ∈ Finset.range (M + 1) := fun ρ hρ =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := fun ρ => ⌊|ρ.im|⌋₊) hρ))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (hbs.sum_le_tsum _ (fun k _ => hb0 k))
    -- one fibre
    set uk := u.filter fun ρ => ⌊|ρ.im|⌋₊ = k
    have hk1 : ∀ ρ ∈ uk, (k : ℝ) ≤ |ρ.im| ∧ |ρ.im| < k + 1 := by
      intro ρ hρ
      have h := (Finset.mem_filter.1 hρ).2
      refine ⟨?_, ?_⟩
      · rw [← h]; exact Nat.floor_le (abs_nonneg _)
      · rw [← h]; exact Nat.lt_floor_add_one _
    have hle : ∑ ρ ∈ uk, f ρ ≤ (∑ ρ ∈ uk, m' ρ) * Real.exp (-(ε * k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hm'0 ρ)
      have := (hk1 ρ hρ).1
      nlinarith
    have hsplit : ∑ ρ ∈ uk, m' ρ = ∑ ρ ∈ uk.filter (fun ρ => 0 ≤ ρ.im), m' ρ +
        ∑ ρ ∈ uk.filter (fun ρ => ¬ 0 ≤ ρ.im), m' ρ :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpos : ∑ ρ ∈ uk.filter (fun ρ => 0 ≤ ρ.im), m' ρ ≤ cW q * Real.log ((k : ℝ) + 9) := by
      refine (sum_mult_le_windowCount hχ (a := k) (b := k + 1) _ fun ρ hρ => ?_).trans ?_
      · rw [Finset.mem_filter] at hρ
        have := hk1 ρ hρ.1
        rw [abs_of_nonneg hρ.2] at this
        exact ⟨this.1, this.2.le⟩
      · refine (lemmaW3 hD1 hD2 hχ (by linarith) (by linarith)).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (by
          linarith [distZero_nonneg (k : ℝ) (k + 1)]) ?_) hcW
        have := distZero_le_abs (a := (k : ℝ)) (b := k + 1) (t := k) le_rfl (by linarith)
        rw [abs_of_nonneg (k.cast_nonneg)] at this
        linarith
    have hneg : ∑ ρ ∈ uk.filter (fun ρ => ¬ 0 ≤ ρ.im), m' ρ ≤
        cW q * Real.log ((k : ℝ) + 9) := by
      refine (sum_mult_le_windowCount hχ (a := -(k + 1)) (b := -k) _ fun ρ hρ => ?_).trans ?_
      · rw [Finset.mem_filter] at hρ
        have := hk1 ρ hρ.1
        rw [abs_of_neg (not_le.1 hρ.2)] at this
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · refine (lemmaW3 hD1 hD2 hχ (by linarith) (by linarith)).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (by
          linarith [distZero_nonneg (-((k : ℝ) + 1)) (-k)]) ?_) hcW
        have := distZero_le_abs (a := -((k : ℝ) + 1)) (b := -k) (t := -k) (by linarith) le_rfl
        rw [abs_neg, abs_of_nonneg (k.cast_nonneg)] at this
        linarith
    calc ∑ ρ ∈ uk, f ρ ≤ (∑ ρ ∈ uk, m' ρ) * Real.exp (-(ε * k)) := hle
      _ ≤ (2 * cW q * Real.log ((k : ℝ) + 9)) * Real.exp (-(ε * k)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          rw [hsplit]; linarith
      _ = b k := by simp only [hb]
  have hfs : Summable f := summable_of_sum_le hf0 hfin
  refine Summable.of_nonneg_of_le (fun ρ => norm_nonneg _) (fun ρ => ?_) (hfs.mul_left K)
  have := norm_zeroTerm_le hGRH (χ := χ) hY ρ
  simp only [hf, hm']
  rw [← hε] at this
  refine this.trans (le_of_eq ?_)
  rw [hK]

/-- **Lemma 5.8 (P3c), eq:explicit** — assuming GRH, (D1), (D2) and the integrability of `F` on
`Re s = -1/2` (left-edge input; Lemma L11 of the paper, M3b): for χ primitive of conductor
`q ≥ 1` and `Re Y > 0`,
`f_χ(Y) = 𝟙_{q=1}/Y - ∑_ρ m_ρ Γ(ρ) Y^{-ρ} + R₀(χ,Y) + J(χ,Y)`, with
`J(χ,Y) = (1/2π) ∫_ℝ F(-1/2+it) dt = (1/2π) ∫ (-L'/L)(-1/2+it,χ) Γ(-1/2+it) Y^{1/2-it} dt`;
the zero series converges absolutely (`summable_zeroTerm`). -/
theorem explicit_formula (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used)
    (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {Y : ℂ}
    (hYre : 0 < Y.re)
    (hleft : Integrable (fun t : ℝ => explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I))) :
    fchi χ Y = (if q = 1 then Y⁻¹ else 0) - ∑' ρ, zeroTerm χ Y ρ + R0 χ Y +
      1 / (2 * Real.pi) * ∫ t : ℝ, explicitIntegrand χ Y ((-1 / 2 : ℂ) + t * I) := by
  have hs : Summable (zeroTerm χ Y) :=
    (summable_zeroTerm hGRH hD1 hD2 hχ hYre).of_norm
  obtain ⟨hint, hR⟩ := right_edge hχ hYre
  rw [hR, explicit_formula_of_inputs hD1 hD2 hχ hYre hint hleft hs.hasSum, cpow_neg_one]

/-- **Lemma 5.9(2) (P3c*(2))**: `R₀(χ,1) = f_χ(1) - 𝟙_{q=1} + ∑_ρ m_ρ Γ(ρ) - J(χ,1)` (same
hypotheses as `explicit_formula`, at `Y = 1`). -/
theorem R0_one_eq (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hleft : Integrable (fun t : ℝ => explicitIntegrand χ 1 ((-1 / 2 : ℂ) + t * I))) :
    R0 χ 1 = fchi χ 1 - (if q = 1 then 1 else 0) +
      ∑' ρ, (analyticOrderNatAt (LFunction χ) ρ : ℂ) * (if 0 < ρ.re ∧ ρ.re < 1 then Gamma ρ else 0) -
        1 / (2 * Real.pi) * ∫ t : ℝ, explicitIntegrand χ 1 ((-1 / 2 : ℂ) + t * I) := by
  have h := explicit_formula hGRH hD1 hD2 hχ (Y := 1) (by simp) hleft
  have hz : ∀ ρ : ℂ, zeroTerm χ 1 ρ = (analyticOrderNatAt (LFunction χ) ρ : ℂ) *
      (if 0 < ρ.re ∧ ρ.re < 1 then Gamma ρ else 0) := by
    intro ρ
    simp only [zeroTerm, one_cpow, mul_one]
    split_ifs <;> simp
  simp_rw [hz] at h
  rw [h, inv_one]
  split_ifs <;> ring

end

end Goldbach.Analytic
