/-
Faz 5 M2. Finiteness of the zero sets of `Goldbach.Hypotheses` and the window-count lemma's
parts (W1), (W2) — paper Lemma 5.6 (`lem:W`, "Window counts"), s5_explicit.tex; notes
`code/notes/lemmas_4c_part3.md` §11 (Lemma W).

* `bmorZeroSet χ T` (χ primitive, any modulus `q ≥ 1`) and `bwZeroSet T` are finite
  (`bmorZeroSet_finite`, `bwZeroSet_finite`): for `q > 1`, `L(·,χ)` is entire and `L(2,χ) ≠ 0`,
  so its zeros meet every closed ball in a finite set (identity theorem + compactness, the argument
  of `landau_L_general`); for `q = 1` and for `ζ`, Mathlib `IsCompact.inter_riemannZetaZeros_finite`.
* At every point of these sets the order of vanishing is finite and positive
  (`analyticOrderAt_ne_top_*`, `one_le_analyticOrderNatAt_*`), so `zeroCountL`, `zeroCountZeta`
  are genuine counts with multiplicity (finite sums of positive integers), not the junk value `0`
  of an infinite `finsum`.
* (W1) and (W2) of the paper. (W1) here does not use (D1)/(D2): finiteness follows from analytic
  continuation alone (the paper derives (W1) from (D1)/(D2); the statement is the same).
* (W2): `N(T, 𝟏) = 2 N_ζ(T)`: conjugation symmetry `ζ(s̄) = conj ζ(s)` (Mathlib
  `riemannZeta_conj`), multiplicity preserved (`analyticOrderAt_conj`), and no zero on `(0,1)`:
  `ζ(σ) = σ/(σ-1) - σ ∫_1^∞ {x} x^{-σ-1} dx < 0` (M1 `AS_b`, i.e. paper Lemma B.1(b)).
-/
import Goldbach.Hypotheses
import Goldbach.Analytic.ZerosStrip
import Goldbach.Analytic.AbelContinuation
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Calculus.Deriv.Star

open Complex Set Metric Filter Topology MeasureTheory

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-! ## Finiteness -/

/-- The zeros of an entire function that is not identically zero meet every closed ball in a
finite set. -/
lemma finite_closedBall_inter_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ}
    (hz₀ : f z₀ ≠ 0) (R : ℝ) : (closedBall (0 : ℂ) R ∩ {z | f z = 0}).Finite := by
  set R' : ℝ := max R ‖z₀‖ with hR'
  set K : Set ℂ := closedBall (0 : ℂ) R' with hK
  have hfa : AnalyticOnNhd ℂ f K :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hz₀K : z₀ ∈ K := mem_closedBall.2 (by rw [dist_zero_right]; exact le_max_right _ _)
  have hcod : {x | f x ≠ 0} ∈ codiscreteWithin K := by
    rcases hfa.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall (0 : ℂ) R').isPreconnected with h | h
    · exact absurd (h hz₀K) hz₀
    · exact h
  have hfin : (K \ {x | f x ≠ 0}).Finite :=
    IsCompact.finite_sdiff_of_mem_codiscreteWithin (isCompact_closedBall (0 : ℂ) R') hcod
  refine hfin.subset ?_
  rintro z ⟨hz, hz0⟩
  exact ⟨closedBall_subset_closedBall (le_max_left _ _) hz, by simpa using hz0⟩

lemma norm_le_of_strip {ρ : ℂ} {T : ℝ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hT : |ρ.im| ≤ T) :
    ‖ρ‖ ≤ 1 + |T| := by
  calc ‖ρ‖ ≤ |ρ.re| + |ρ.im| := Complex.norm_le_abs_re_add_abs_im ρ
    _ ≤ 1 + |T| := by rw [abs_of_pos h0]; linarith [le_abs_self T]

variable {q : ℕ} [NeZero q]

lemma bmorZeroSet_subset (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Goldbach.bmorZeroSet χ T ⊆ closedBall (0 : ℂ) (1 + |T|) ∩ {z | LFunction χ z = 0} := by
  rintro ρ ⟨h1, h2, h3, h4⟩
  exact ⟨mem_closedBall.2 (by rw [dist_zero_right]; exact norm_le_of_strip h1 h2 h3), h4⟩

/-- **(W1), finiteness** (paper Lemma 5.6 (W1)): for `χ` primitive (any modulus, including the
trivial character mod `1`, where `L = ζ`), the set of zeros `ρ` of `L(s,χ)` with `0 < β < 1`,
`|γ| ≤ T` is finite. -/
theorem bmorZeroSet_finite {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (T : ℝ) :
    (Goldbach.bmorZeroSet χ T).Finite := by
  by_cases hq : q = 1
  · subst hq
    refine ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset ?_
    intro ρ hρ
    obtain ⟨h1, h2⟩ := bmorZeroSet_subset χ T hρ
    refine ⟨h1, ?_⟩
    simpa [mem_riemannZetaZeros, LFunction_modOne_eq] using h2
  · have hχ1 := ne_one_of_isPrimitive hχ hq
    exact (finite_closedBall_inter_zeros (differentiable_LFunction hχ1) (z₀ := 2)
      (lemmaZ_1 χ (by norm_num) (Or.inl hχ1)) _).subset (bmorZeroSet_subset χ T)

/-- `bwZeroSet T` (zeros of `ζ` with `0 < β < 1`, `0 < γ ≤ T`) is finite. -/
theorem bwZeroSet_finite (T : ℝ) : (Goldbach.bwZeroSet T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset ?_
  rintro ρ ⟨h1, h2, h3, h4, h5⟩
  refine ⟨mem_closedBall.2 ?_, h5⟩
  rw [dist_zero_right]
  exact norm_le_of_strip h1 h2 (by rw [abs_of_pos h3]; exact h4)

/-! ## Multiplicities are finite and positive -/

lemma analyticOrderAt_ne_top_of_preconnected {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    (hU : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hne : f z₀ ≠ 0) {ρ : ℂ} (hρ : ρ ∈ U) :
    analyticOrderAt f ρ ≠ ⊤ := by
  intro htop
  rw [analyticOrderAt_eq_top] at htop
  exact hne (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU hρ
    (htop.mono fun z hz => by simp [hz]) hz₀)

lemma analyticOnNhd_riemannZeta : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := by
  have h : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  exact h.analyticOnNhd isOpen_compl_singleton

lemma analyticOrderAt_riemannZeta_ne_top {ρ : ℂ} (hρ : ρ ≠ 1) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ :=
  analyticOrderAt_ne_top_of_preconnected analyticOnNhd_riemannZeta
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected
    (z₀ := 2) (by norm_num) (riemannZeta_ne_zero_of_one_le_re (by norm_num)) hρ

/-- Order of vanishing of a primitive `L(·,χ)` at a point of the open critical strip is finite. -/
theorem analyticOrderAt_LFunction_ne_top {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {ρ : ℂ} (hρ : ρ.re < 1) : analyticOrderAt (LFunction χ) ρ ≠ ⊤ := by
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at hρ; simp at hρ
  by_cases hq : q = 1
  · subst hq
    rw [LFunction_modOne_eq]
    exact analyticOrderAt_riemannZeta_ne_top hρ1
  · have hχ1 := ne_one_of_isPrimitive hχ hq
    exact analyticOrderAt_ne_top_of_preconnected
      ((differentiable_LFunction hχ1).differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (z₀ := 2) (mem_univ _) (lemmaZ_1 χ (by norm_num) (Or.inl hχ1))
      (mem_univ _)

lemma one_le_analyticOrderNatAt {f : ℂ → ℂ} {ρ : ℂ} (ha : AnalyticAt ℂ f ρ) (h0 : f ρ = 0)
    (htop : analyticOrderAt f ρ ≠ ⊤) : 1 ≤ analyticOrderNatAt f ρ := by
  rw [Nat.one_le_iff_ne_zero]
  intro h
  have h1 := Nat.cast_analyticOrderNatAt htop
  rw [h, Nat.cast_zero] at h1
  exact (analyticOrderAt_ne_zero.2 ⟨ha, h0⟩) h1.symm

lemma analyticAt_LFunction {χ : DirichletCharacter ℂ q} {ρ : ℂ} (h : χ ≠ 1 ∨ ρ ≠ 1) :
    AnalyticAt ℂ (LFunction χ) ρ := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  rcases h with h | h
  · exact Eventually.of_forall fun z => differentiableAt_LFunction χ z (Or.inr h)
  · filter_upwards [isOpen_compl_singleton.mem_nhds h] with z hz
    exact differentiableAt_LFunction χ z (Or.inl hz)

/-- Every point of `bmorZeroSet χ T` (χ primitive) is a zero of finite positive order: the
summands of `zeroCountL` are the multiplicities. -/
theorem mem_bmorZeroSet_order {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ Goldbach.bmorZeroSet χ T) :
    analyticOrderAt (LFunction χ) ρ ≠ ⊤ ∧ 1 ≤ analyticOrderNatAt (LFunction χ) ρ := by
  obtain ⟨h1, h2, -, h4⟩ := hρ
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at h2; simp at h2
  have ht := analyticOrderAt_LFunction_ne_top hχ h2
  exact ⟨ht, one_le_analyticOrderNatAt (analyticAt_LFunction (Or.inr hρ1)) h4 ht⟩

/-- Same for `bwZeroSet T` and `ζ`. -/
theorem mem_bwZeroSet_order {T : ℝ} {ρ : ℂ} (hρ : ρ ∈ Goldbach.bwZeroSet T) :
    analyticOrderAt riemannZeta ρ ≠ ⊤ ∧ 1 ≤ analyticOrderNatAt riemannZeta ρ := by
  obtain ⟨h1, h2, -, -, h5⟩ := hρ
  have hρ1 : ρ ≠ 1 := fun h => by rw [h] at h2; simp at h2
  have ht := analyticOrderAt_riemannZeta_ne_top hρ1
  exact ⟨ht, one_le_analyticOrderNatAt (analyticOnNhd_riemannZeta ρ hρ1) h5 ht⟩

/-- `zeroCountL` is the finite sum of the multiplicities over the finite zero set. -/
theorem zeroCountL_eq_sum {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (T : ℝ) :
    Goldbach.zeroCountL χ T =
      ∑ ρ ∈ (bmorZeroSet_finite hχ T).toFinset, analyticOrderNatAt (LFunction χ) ρ :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- `zeroCountZeta` is the finite sum of the multiplicities over the finite zero set. -/
theorem zeroCountZeta_eq_sum (T : ℝ) :
    Goldbach.zeroCountZeta T =
      ∑ ρ ∈ (bwZeroSet_finite T).toFinset, analyticOrderNatAt riemannZeta ρ :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-! ## Conjugation symmetry of multiplicities -/

lemma tendsto_conj_nhds (z : ℂ) : Tendsto (starRingEnd ℂ) (𝓝 (starRingEnd ℂ z)) (𝓝 z) := by
  have := (Complex.continuous_conj.tendsto (starRingEnd ℂ z))
  simpa using this

lemma analyticAt_conj_conj {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) :
    AnalyticAt ℂ (starRingEnd ℂ ∘ g ∘ starRingEnd ℂ) (starRingEnd ℂ z) := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt] at hg ⊢
  filter_upwards [(tendsto_conj_nhds z).eventually hg] with w hw
  simpa using hw.conj_conj

lemma analyticOrderAt_conj_of_eq {f : ℂ → ℂ}
    (hconj : ∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    {n : ℕ} (hn : analyticOrderAt f ρ = n) : analyticOrderAt f (starRingEnd ℂ ρ) = n := by
  have hfeq : (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) = f := by
    funext z; simp [Function.comp, hconj]
  have hfc : AnalyticAt ℂ f (starRingEnd ℂ ρ) := hfeq ▸ analyticAt_conj_conj hf
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_eq_natCast.1 hn
  rw [hfc.analyticOrderAt_eq_natCast]
  refine ⟨starRingEnd ℂ ∘ g ∘ starRingEnd ℂ, by simpa using analyticAt_conj_conj hg,
    by simpa using hg0, ?_⟩
  filter_upwards [(tendsto_conj_nhds ρ).eventually hfg] with z hz
  have hz' : f (starRingEnd ℂ z) = (starRingEnd ℂ z - ρ) ^ n * g (starRingEnd ℂ z) := by
    simpa using hz
  calc f z = starRingEnd ℂ (f (starRingEnd ℂ z)) := by rw [hconj]; simp
    _ = (z - starRingEnd ℂ ρ) ^ n • (starRingEnd ℂ ∘ g ∘ starRingEnd ℂ) z := by
      rw [hz']; simp [map_pow, map_sub]

/-- **Conjugation preserves multiplicities**: if `f(s̄) = conj f(s)` and `f` is analytic at `ρ`,
then the order of `f` at `ρ̄` equals the order at `ρ`. -/
theorem analyticOrderAt_conj {f : ℂ → ℂ}
    (hconj : ∀ z, f (starRingEnd ℂ z) = starRingEnd ℂ (f z)) {ρ : ℂ} (hf : AnalyticAt ℂ f ρ) :
    analyticOrderAt f (starRingEnd ℂ ρ) = analyticOrderAt f ρ := by
  have hfeq : (starRingEnd ℂ ∘ f ∘ starRingEnd ℂ) = f := by
    funext z; simp [Function.comp, hconj]
  have hfc : AnalyticAt ℂ f (starRingEnd ℂ ρ) := hfeq ▸ analyticAt_conj_conj hf
  rcases h : analyticOrderAt f ρ with _ | n
  · by_contra hne
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
    have := analyticOrderAt_conj_of_eq hconj hfc hm.symm
    rw [Complex.conj_conj] at this
    rw [h] at this
    exact ENat.top_ne_natCast m this
  · exact analyticOrderAt_conj_of_eq hconj hf h

theorem analyticOrderNatAt_riemannZeta_conj (ρ : ℂ) (hρ : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ ρ) = analyticOrderNatAt riemannZeta ρ := by
  unfold analyticOrderNatAt
  rw [analyticOrderAt_conj riemannZeta_conj (analyticOnNhd_riemannZeta ρ hρ)]

/-! ## No zero of `ζ` on `(0, 1)` -/

/-- For real `0 < σ < 1`, `ζ(σ) ≠ 0`; indeed `ζ(σ) = σ/(σ-1) - σ ∫_1^∞ {x} x^{-σ-1} dx < 0`
(paper proof of (W2); M1 `AS_b` = paper Lemma B.1(b)). -/
theorem riemannZeta_ofReal_ne_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    riemannZeta (σ : ℂ) ≠ 0 := by
  have hs1 : (σ : ℂ) ≠ 1 := fun h => by
    have := congrArg re h; simp at this; linarith
  have hAS := (AS_b (s := (σ : ℂ)) (by simpa using h0) hs1).1
  set I : ℝ := ∫ t in Ioi (1 : ℝ), Int.fract t * t ^ (-(σ + 1)) with hI
  have hIeq : abelInt fractC (σ : ℂ) = (I : ℂ) := by
    rw [abelInt, hI, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (0 : ℝ) ≤ t := le_of_lt (lt_trans zero_lt_one ht)
    simp only [fractC]
    rw [ofReal_mul, ofReal_cpow ht0]
    push_cast
    ring_nf
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi
    (fun t ht => mul_nonneg (Int.fract_nonneg t) (Real.rpow_nonneg (by
      exact le_of_lt (lt_trans zero_lt_one ht)) _))
  have hval : riemannZeta (σ : ℂ) = ((σ / (σ - 1) - σ * I : ℝ) : ℂ) := by
    rw [hAS, hIeq]; push_cast; ring
  have hneg : σ / (σ - 1) - σ * I < 0 := by
    have : σ / (σ - 1) < 0 := div_neg_of_pos_of_neg h0 (by linarith)
    nlinarith
  rw [hval]
  exact_mod_cast hneg.ne

/-! ## (W2) -/

/-- **Lemma W (W2)** (paper Lemma 5.6 (W2)): for the (unique, primitive) character mod `1`,
`N(T, 𝟏) = 2 N_ζ(T)`, every `T` (the paper states `T ≥ 0`; for `T < 0` both sides are `0`). -/
theorem lemmaW2 (χ : DirichletCharacter ℂ 1) (T : ℝ) :
    Goldbach.zeroCountL χ T = 2 * Goldbach.zeroCountZeta T := by
  have hS : Goldbach.bmorZeroSet χ T =
      Goldbach.bwZeroSet T ∪ (starRingEnd ℂ) '' Goldbach.bwZeroSet T := by
    ext ρ
    simp only [Goldbach.bmorZeroSet, Goldbach.bwZeroSet, LFunction_modOne_eq, mem_union,
      mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_trichotomy ρ.im 0 with hn | hz | hp
      · right
        refine ⟨starRingEnd ℂ ρ, ⟨by simpa using h1, by simpa using h2, by simpa using hn,
          ?_, ?_⟩, by simp⟩
        · simp only [conj_im]; rw [abs_of_neg hn] at h3; linarith
        · rw [riemannZeta_conj, h4, map_zero]
      · exfalso
        have hρ : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [hz])
        exact riemannZeta_ofReal_ne_zero h1 h2 (hρ ▸ h4)
      · left
        exact ⟨h1, h2, hp, by rw [abs_of_pos hp] at h3; exact h3, h4⟩
    · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨σ, ⟨h1, h2, h3, h4, h5⟩, rfl⟩)
      · exact ⟨h1, h2, by rw [abs_of_pos h3]; exact h4, h5⟩
      · refine ⟨by simpa using h1, by simpa using h2, ?_, ?_⟩
        · simp only [conj_im, abs_neg]; rw [abs_of_pos h3]; exact h4
        · rw [riemannZeta_conj, h5, map_zero]
  have hdisj : Disjoint (Goldbach.bwZeroSet T) ((starRingEnd ℂ) '' Goldbach.bwZeroSet T) := by
    rw [Set.disjoint_left]
    rintro ρ ⟨-, -, hp, -, -⟩ ⟨σ, ⟨-, -, hσ, -, -⟩, rfl⟩
    simp only [conj_im] at hp
    linarith
  have hfin := bwZeroSet_finite T
  have hinj : InjOn (starRingEnd ℂ) (Goldbach.bwZeroSet T) := fun a _ b _ h => by
    simpa using congrArg (starRingEnd ℂ) h
  unfold Goldbach.zeroCountL Goldbach.zeroCountZeta
  rw [LFunction_modOne_eq, hS, finsum_mem_union hdisj hfin (hfin.image _),
    finsum_mem_image hinj, two_mul]
  congr 1
  refine finsum_mem_congr rfl fun ρ hρ => ?_
  have hρ1 : ρ ≠ 1 := fun h => by
    obtain ⟨-, h2, -⟩ := hρ; rw [h] at h2; simp at h2
  exact analyticOrderNatAt_riemannZeta_conj ρ hρ1

/-- **Lemma W (W1)** (paper Lemma 5.6 (W1)): `N(T,χ) < ∞` — the zero set counted by `zeroCountL`
is finite (`bmorZeroSet_finite`), and `N(T,χ)` is the finite sum of the (finite, positive)
multiplicities (`zeroCountL_eq_sum`, `mem_bmorZeroSet_order`). Stated here as finiteness of the
set; uses neither (D1) nor (D2). -/
theorem lemmaW1 {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (T : ℝ) :
    (Goldbach.bmorZeroSet χ T).Finite ∧
      ∀ ρ ∈ Goldbach.bmorZeroSet χ T, 1 ≤ analyticOrderNatAt (LFunction χ) ρ ∧
        analyticOrderAt (LFunction χ) ρ ≠ ⊤ :=
  ⟨bmorZeroSet_finite hχ T, fun _ hρ =>
    ⟨(mem_bmorZeroSet_order hχ hρ).2, (mem_bmorZeroSet_order hχ hρ).1⟩⟩

end

end Goldbach.Analytic
