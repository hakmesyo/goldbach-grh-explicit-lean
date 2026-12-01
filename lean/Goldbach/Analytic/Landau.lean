/-
Faz 5 M1 (library module; migrated from `Goldbach/Pilot/Landau.lean`, results/faz5_pilot/20261127-142242).
Lemma L of `code/notes/lemmas_4c_part3.md` §11.1 and its inputs:
  (BC′) Borel–Carathéodory, derivative form: `norm_deriv_le_of_re_le_sphere` (constant
        `2AR/(R-|z|)²` of the notes, via Mathlib's Herglotz–Riesz kernel derivative and Poisson
        formula); `norm_deriv_le_of_re_le` is a first, weaker variant (`2M(R+|z|)/(R-|z|)²`,
        from Mathlib's value form by recentring), kept but no longer used;
  (LOG′) holomorphic logarithm of a zero-free holomorphic function on a disc;
  (MM′) via Mathlib's `Complex.norm_le_of_forall_mem_frontier_norm_le`;
  dividing out the zeros (`exists_quotient_zeroPoly`), Lemma L (`landau_L`, centre 0;
  `landau_L_general`, arbitrary centre, zero set constructed), constant `16 M / r`.
  M1 (2026-11-27): `landau_L`, `landau_L_general` hold for `M ≥ 0` as in the notes and the paper
  (Lemma B.4); the pilot version assumed `M > 0`.
-/
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.MeanValue


open Complex Set Metric Filter Topology

namespace Goldbach.Analytic

noncomputable section

/-- **(BC′), variant.** If `h` is holomorphic on `|z| < R`, `h 0 = 0` and `Re h ≤ M` there, then
`‖h'(z)‖ ≤ 2M(R+|z|)/(R-|z|)²` for `|z| < R`. -/
theorem norm_deriv_le_of_re_le {h : ℂ → ℂ} {R M : ℝ} (hM : 0 < M)
    (hd : DifferentiableOn ℂ h (ball 0 R)) (hre : ∀ z ∈ ball (0 : ℂ) R, (h z).re ≤ M)
    (h0 : h 0 = 0) {z : ℂ} (hz : ‖z‖ < R) :
    ‖deriv h z‖ ≤ 2 * M * (R + ‖z‖) / (R - ‖z‖) ^ 2 := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg z) hz
  set ρ : ℝ := R - ‖z‖ with hρ
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hzball : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 hz
  -- value bound at `z`
  have hhz : ‖h z‖ ≤ 2 * M * ‖z‖ / ρ :=
    Complex.borelCaratheodory_zero hM hd (fun w hw => hre w hw) hR hzball h0
  -- recentred function
  set M' : ℝ := M + ‖h z‖ with hM'
  have hM'pos : 0 < M' := by rw [hM']; positivity
  set k : ℂ → ℂ := fun u => h (z + u) - h z with hk
  have hsub : ∀ u ∈ ball (0 : ℂ) ρ, z + u ∈ ball (0 : ℂ) R := by
    intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    calc ‖z + u‖ ≤ ‖z‖ + ‖u‖ := norm_add_le _ _
      _ < ‖z‖ + ρ := by linarith
      _ = R := by rw [hρ]; ring
  have hkd : DifferentiableOn ℂ k (ball 0 ρ) := by
    refine DifferentiableOn.sub ?_ (differentiableOn_const _)
    exact hd.comp (by fun_prop) hsub
  have hkre : MapsTo k (ball 0 ρ) {w | w.re ≤ M'} := by
    intro u hu
    simp only [mem_ofPred_eq, hk, sub_re, hM']
    have h1 := hre _ (hsub u hu)
    have h2 : -(h z).re ≤ ‖h z‖ := by
      have := abs_re_le_norm (h z); have := neg_abs_le (h z).re; linarith
    linarith
  have hk0 : k 0 = 0 := by simp [hk]
  have hkbound : ∀ u ∈ ball (0 : ℂ) ρ, ‖k u‖ ≤ 2 * M' * ‖u‖ / (ρ - ‖u‖) := fun u hu =>
    Complex.borelCaratheodory_zero hM'pos hkd hkre hρpos hu hk0
  -- derivative as limit of slopes
  have hda : HasDerivAt h (deriv h z) z :=
    (hd.differentiableAt (isOpen_ball.mem_nhds hzball)).hasDerivAt
  have hslope := hda.tendsto_slope_zero
  have hlim1 : Tendsto (fun u : ℂ => ‖u⁻¹ • (h (z + u) - h z)‖) (𝓝[≠] 0) (𝓝 ‖deriv h z‖) :=
    hslope.norm
  have hlim2 : Tendsto (fun u : ℂ => 2 * M' / (ρ - ‖u‖)) (𝓝[≠] 0) (𝓝 (2 * M' / ρ)) := by
    have hc : ContinuousAt (fun u : ℂ => 2 * M' / (ρ - ‖u‖)) 0 :=
      continuousAt_const.div (continuousAt_const.sub continuous_norm.continuousAt)
        (by simp; exact hρpos.ne')
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℂ), ‖u⁻¹ • (h (z + u) - h z)‖ ≤ 2 * M' / (ρ - ‖u‖) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hρpos), self_mem_nhdsWithin]
      with u hu hu0
    have hu0' : u ≠ 0 := hu0
    have hupos : 0 < ‖u‖ := norm_pos_iff.2 hu0'
    have hlt : ‖u‖ < ρ := mem_ball_zero_iff.1 hu
    rw [norm_smul, norm_inv]
    calc ‖u‖⁻¹ * ‖h (z + u) - h z‖ ≤ ‖u‖⁻¹ * (2 * M' * ‖u‖ / (ρ - ‖u‖)) :=
          mul_le_mul_of_nonneg_left (hkbound u hu) (by positivity)
      _ = 2 * M' / (ρ - ‖u‖) := by field_simp
  have hmain : ‖deriv h z‖ ≤ 2 * M' / ρ := le_of_tendsto_of_tendsto hlim1 hlim2 hev
  calc ‖deriv h z‖ ≤ 2 * M' / ρ := hmain
    _ ≤ 2 * (M + 2 * M * ‖z‖ / ρ) / ρ := by
        rw [hM']; gcongr
    _ = 2 * M * (R + ‖z‖) / (R - ‖z‖) ^ 2 := by
        rw [hρ]; field_simp; ring

/-- **(LOG′)** — paper Lemma B.3(a) (`lem:LOGMM`), notes §11.1 (LOG′). A zero-free holomorphic function on a disc has a holomorphic logarithm `h` with
`h 0 = 0`, `exp h = g / g 0` and `h' = g'/g`. -/
theorem exists_log_of_ne_zero {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ g (ball 0 R)) (hne : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ h : ℂ → ℂ, h 0 = 0 ∧ (∀ z ∈ ball (0 : ℂ) R, exp (h z) = g z / g 0) ∧
      (∀ z ∈ ball (0 : ℂ) R, HasDerivAt h (deriv g z / g z) z) := by
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hg' : DifferentiableOn ℂ (deriv g) (ball 0 R) :=
    ((hd.analyticOnNhd isOpen_ball).deriv).differentiableOn
  have hq : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball 0 R) :=
    hg'.div hd hne
  obtain ⟨F, hF0, hF⟩ := hq.isExactOn_ball.with_val_at 0 0
  refine ⟨F, hF0, ?_, hF⟩
  -- `φ := g · exp(-F)` is constant on the disc
  set φ : ℂ → ℂ := fun z => g z * exp (-F z) with hφ
  have hφd : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt φ 0 z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z :=
      (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h1 := hgz.mul (hF z hz).neg.cexp
    convert h1 using 1
    field_simp [hne z hz]
    ring
  have hconst : ∀ z ∈ ball (0 : ℂ) R, φ z = φ 0 := fun z hz =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (fun w hw => (hφd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hφd w hw).deriv) hz h0mem
  intro z hz
  have := hconst z hz
  simp only [hφ, hF0, neg_zero, exp_zero, mul_one] at this
  have hg0 : g 0 ≠ 0 := hne 0 h0mem
  rw [eq_div_iff hg0]
  have hexp : exp (-F z) * exp (F z) = 1 := by rw [← exp_add]; simp
  calc exp (F z) * g 0 = exp (F z) * (g z * exp (-F z)) := by rw [this]
    _ = g z * (exp (-F z) * exp (F z)) := by ring
    _ = g z := by rw [hexp, mul_one]

/-! ### (BC′) with the constant of the notes, via the Herglotz–Riesz representation -/

/-- For `h` holomorphic on the open disc and continuous on its closure,
`h'(z) = avg_{|ζ|=R} 2ζ/(ζ-z)² · Re h(ζ)` for `|z| < R`. -/
lemma deriv_eq_circleAverage_re {h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hd : DiffContOnCl ℂ h (ball 0 R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    deriv h z = Real.circleAverage (fun ζ => (2 * ζ / (ζ - z) ^ 2) • (((h ζ).re : ℝ) : ℂ)) 0 R := by
  have hRabs : |R| = R := abs_of_pos hR
  have hcont : ContinuousOn h (sphere 0 |R|) := by
    rw [hRabs]
    refine hd.continuousOn.mono ?_
    rw [closure_ball (0 : ℂ) hR.ne']; exact sphere_subset_closedBall
  set u : ℂ → ℂ := fun ζ => (((h ζ).re : ℝ) : ℂ) with hu_def
  have hu : CircleIntegrable u 0 R :=
    (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn hcont)).circleIntegrable'
  set H : ℂ → ℂ := fun w => Real.circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • u ζ) 0 R
    with hH
  have hnot : ∀ w ∈ ball (0 : ℂ) R, w ∉ sphere (0 : ℂ) |R| := by
    intro w hw hs
    rw [hRabs, mem_sphere_zero_iff_norm] at hs; rw [mem_ball_zero_iff] at hw; linarith
  have hHd : ∀ w ∈ ball (0 : ℂ) R,
      HasDerivAt H (Real.circleAverage (fun ζ => (2 * ζ / (ζ - w) ^ 2) • u ζ) 0 R) w :=
    fun w hw => hasDerivAt_circleAverage_herglotzRieszKernel_smul hu (hnot w hw)
  -- the real parts of `H` and `h` agree on the disc
  have hre : ∀ w ∈ ball (0 : ℂ) R, (H w).re = (h w).re := by
    intro w hw
    have h1 : (H w).re = Real.circleAverage
        ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun ζ => (h ζ).re)) 0 R :=
      re_circleAverage_herglotzRieszKernel_smul (g := fun ζ => (h ζ).re)
        (continuous_re.comp_continuousOn hcont).circleIntegrable' (hnot w hw)
    have h2 := hd.circleAverage_re_herglotzRieszKernel_smul (c := 0) hw
    have hint : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 w) • h) 0 R :=
      ContinuousOn.circleIntegrable' ((continuous_re.comp_continuousOn
        (continuousOn_herglotzRieszKernel_sphere (hnot w hw))).smul hcont)
    have h3 := Complex.reCLM.circleAverage_comp_comm hint
    have h4 : Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun ζ => (h ζ).re)) 0 R
        = Real.circleAverage (⇑Complex.reCLM ∘ ((Complex.re ∘ herglotzRieszKernel 0 w) • h)) 0 R := by
      congr 1
      ext ζ
      simp [Function.comp_def]
    rw [h1, h4, h3, h2]
    simp
  -- hence `H - h` has zero derivative at `z`
  set F : ℂ → ℂ := fun w => H w - h w with hF
  have hhd : ∀ w ∈ ball (0 : ℂ) R, DifferentiableAt ℂ h w := fun w hw =>
    hd.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw)
  have hFd : DifferentiableOn ℂ F (ball 0 R) := fun w hw =>
    ((hHd w hw).differentiableAt.sub (hhd w hw)).differentiableWithinAt
  set E : ℂ → ℂ := fun w => exp (F w) with hE
  have hEnorm : ∀ w ∈ ball (0 : ℂ) R, ‖E w‖ = 1 := by
    intro w hw
    simp only [hE, hF, Complex.norm_exp, sub_re, hre w hw, sub_self, Real.exp_zero]
  have hEconst : EqOn E (Function.const ℂ (E z)) (ball 0 R) :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) R).isPreconnected
      isOpen_ball (fun w hw => ((hFd w hw).cexp)) hz
      (fun w hw => by show ‖E w‖ ≤ ‖E z‖; rw [hEnorm w hw, hEnorm z hz])
  have hEderiv0 : deriv E z = 0 := by
    have : E =ᶠ[𝓝 z] Function.const ℂ (E z) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hEconst
    rw [this.deriv_eq]; exact deriv_const z (E z)
  have hFz : HasDerivAt F (Real.circleAverage (fun ζ => (2 * ζ / (ζ - z) ^ 2) • u ζ) 0 R -
      deriv h z) z := (hHd z hz).sub (hhd z hz).hasDerivAt
  have hEz := hFz.cexp
  rw [hEz.deriv] at hEderiv0
  have hexp : exp (F z) ≠ 0 := exp_ne_zero _
  have := (mul_eq_zero.1 hEderiv0).resolve_left hexp
  rw [sub_eq_zero] at this
  exact this.symm

/-- **(BC′)** (Borel–Carathéodory, derivative form, constant of the notes) — paper Lemma B.2 (`lem:BC`),
notes §11.1 (BC′); here `h` is only required continuous on the closed disc and `A` may be any real. Let `h` be holomorphic
on `|z| < R` and continuous on `|z| ≤ R`, `h 0 = 0`, and `Re h ≤ A` on `|z| = R`. Then
`‖h'(z)‖ ≤ 2AR/(R-|z|)²` for `|z| < R`. -/
theorem norm_deriv_le_of_re_le_sphere {h : ℂ → ℂ} {R A : ℝ} (hR : 0 < R)
    (hd : DiffContOnCl ℂ h (ball 0 R)) (hre : ∀ ζ ∈ sphere (0 : ℂ) R, (h ζ).re ≤ A)
    (h0 : h 0 = 0) {z : ℂ} (hz : ‖z‖ < R) :
    ‖deriv h z‖ ≤ 2 * A * R / (R - ‖z‖) ^ 2 := by
  have hRabs : |R| = R := abs_of_pos hR
  have hzb : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.2 hz
  have hρ : 0 < R - ‖z‖ := by linarith
  have hcont : ContinuousOn h (sphere 0 |R|) := by
    rw [hRabs]
    refine hd.continuousOn.mono ?_
    rw [closure_ball (0 : ℂ) hR.ne']; exact sphere_subset_closedBall
  set k : ℂ → ℂ := fun ζ => 2 * ζ / (ζ - z) ^ 2 with hk
  have hkne : ∀ ζ ∈ sphere (0 : ℂ) |R|, ζ - z ≠ 0 := by
    intro ζ hζ h; rw [sub_eq_zero] at h; rw [h, hRabs, mem_sphere_zero_iff_norm] at hζ; linarith
  have hkc : ContinuousOn k (sphere 0 |R|) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ => pow_ne_zero _ (hkne ζ hζ)
  have hrec : ContinuousOn (fun ζ => (((h ζ).re : ℝ) : ℂ)) (sphere 0 |R|) :=
    continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn hcont)
  have D1 := deriv_eq_circleAverage_re hR hd hzb
  have D0 := deriv_eq_circleAverage_re (h := fun _ => (A : ℂ)) hR
    (differentiableOn_const _).diffContOnCl hzb
  simp only [deriv_const, ofReal_re] at D0
  have D1' : deriv h z = Real.circleAverage (fun ζ => k ζ • (((h ζ).re : ℝ) : ℂ)) 0 R := D1
  have D0' : 0 = Real.circleAverage (fun ζ => k ζ • (A : ℂ)) 0 R := D0
  have hdiff : deriv h z = Real.circleAverage (fun ζ => k ζ • ((((h ζ).re : ℝ) : ℂ) - A)) 0 R := by
    rw [D1']
    have e : (fun ζ => k ζ • ((((h ζ).re : ℝ) : ℂ) - A)) =
        fun ζ => k ζ • (((h ζ).re : ℝ) : ℂ) - k ζ • (A : ℂ) := by
      ext ζ; simp [smul_eq_mul, mul_sub]
    rw [e, Real.circleAverage_fun_sub (f₁ := fun ζ => k ζ • (((h ζ).re : ℝ) : ℂ))
      (f₂ := fun ζ => k ζ • (A : ℂ)) ((hkc.smul hrec).circleIntegrable')
      ((hkc.smul continuousOn_const).circleIntegrable'), ← D0', sub_zero]
  set C : ℝ := 2 * R / (R - ‖z‖) ^ 2 with hC
  have hpt : ∀ ζ ∈ sphere (0 : ℂ) |R|,
      ‖k ζ • ((((h ζ).re : ℝ) : ℂ) - A)‖ ≤ C * (A - (h ζ).re) := by
    intro ζ hζ
    have hζR : ‖ζ‖ = R := by rw [hRabs, mem_sphere_zero_iff_norm] at hζ; exact hζ
    have hAre : (h ζ).re ≤ A := hre ζ (by rw [mem_sphere_zero_iff_norm]; exact hζR)
    have hdist : R - ‖z‖ ≤ ‖ζ - z‖ := by
      have := norm_sub_norm_le ζ z; linarith
    rw [norm_smul]
    have e1 : ‖(((h ζ).re : ℝ) : ℂ) - A‖ = A - (h ζ).re := by
      rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
    have e2 : ‖k ζ‖ ≤ C := by
      rw [hk, hC, norm_div, norm_mul, norm_pow, hζR]
      simp only [Complex.norm_ofNat]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hρ.le hdist 2
    rw [e1]
    exact mul_le_mul_of_nonneg_right e2 (by linarith)
  have hreI : CircleIntegrable (fun ζ => (h ζ).re) 0 R :=
    (continuous_re.comp_continuousOn hcont).circleIntegrable'
  have hmean : Real.circleAverage (fun ζ => (h ζ).re) 0 R = 0 := by
    have hm := (show DiffContOnCl ℂ h (ball 0 |R|) by rw [hRabs]; exact hd).circleAverage
    have := Complex.reCLM.circleAverage_comp_comm (hcont.circleIntegrable')
    rw [hm, h0] at this
    simpa [Function.comp_def] using this
  calc ‖deriv h z‖ = ‖Real.circleAverage (fun ζ => k ζ • ((((h ζ).re : ℝ) : ℂ) - A)) 0 R‖ := by
        rw [hdiff]
    _ ≤ Real.circleAverage (fun ζ => ‖k ζ • ((((h ζ).re : ℝ) : ℂ) - A)‖) 0 R :=
        Real.norm_circleAverage_le_circleAverage_norm
    _ ≤ Real.circleAverage (fun ζ => C * (A - (h ζ).re)) 0 R := by
        refine Real.circleAverage_mono ?_ ?_ hpt
        · exact ((hkc.smul (hrec.sub continuousOn_const)).norm).circleIntegrable'
        · exact (continuousOn_const.mul (continuousOn_const.sub
            (continuous_re.comp_continuousOn hcont))).circleIntegrable'
    _ = C * (A - Real.circleAverage (fun ζ => (h ζ).re) 0 R) := by
        have e : (fun ζ => C * (A - (h ζ).re)) = fun ζ => C • ((fun _ => A) ζ - (h ζ).re) := by
          ext ζ; simp [smul_eq_mul]
        rw [e, Real.circleAverage_fun_smul, Real.circleAverage_fun_sub
          (circleIntegrable_const A 0 R) hreI, Real.circleAverage_const, smul_eq_mul]
    _ = 2 * A * R / (R - ‖z‖) ^ 2 := by
        rw [hmean, hC]; ring

/-! ### Dividing out the zeros in a disc -/

/-- `P(z) = ∏_{ρ ∈ Z} ((z - ρ)/ρ)^{m ρ}`. -/
def zeroPoly (Z : Finset ℂ) (m : ℂ → ℕ) (z : ℂ) : ℂ := ∏ ρ ∈ Z, ((z - ρ) / ρ) ^ m ρ

lemma differentiable_zeroPoly (Z : Finset ℂ) (m : ℂ → ℕ) : Differentiable ℂ (zeroPoly Z m) := by
  unfold zeroPoly; fun_prop

lemma zeroPoly_ne_zero {Z : Finset ℂ} (m : ℂ → ℕ) (h0 : (0 : ℂ) ∉ Z) {z : ℂ} (hz : z ∉ Z) :
    zeroPoly Z m z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ρ hρ => pow_ne_zero _ (div_ne_zero
    (sub_ne_zero.2 fun h => hz (h ▸ hρ)) fun h => h0 (h ▸ hρ))

lemma zeroPoly_split {Z : Finset ℂ} (m : ℂ → ℕ) {ρ : ℂ} (hρ : ρ ∈ Z) (z : ℂ) :
    zeroPoly Z m z = (z - ρ) ^ m ρ * ((ρ ^ m ρ)⁻¹ * zeroPoly (Z.erase ρ) m z) := by
  rw [zeroPoly, ← Finset.mul_prod_erase Z _ hρ, div_pow, zeroPoly, div_eq_mul_inv]
  ring

lemma eventually_nmem_finset_nhds' {S : Finset ℂ} {u : ℂ} (hu : u ∉ S) :
    ∀ᶠ v in 𝓝 u, v ∉ S :=
  (S.finite_toSet.isClosed.isOpen_compl).mem_nhds hu

lemma eventually_nmem_finset_punctured' {S : Finset ℂ} (q : ℂ) :
    ∀ᶠ v in 𝓝[≠] q, v ∉ S := by
  have h1 : ∀ᶠ v in 𝓝 q, v ∉ ((S.erase q : Finset ℂ) : Set ℂ) :=
    ((S.erase q).finite_toSet.isClosed.isOpen_compl).mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with v hv hne
  intro hvS
  exact hv (by simp [Finset.mem_erase, hvS, show v ≠ q from hne])

/-- Dividing an analytic function by the polynomial of its zeros `Z` (with multiplicity) gives an
analytic function that does not vanish on `Z`. -/
theorem exists_quotient_zeroPoly {f : ℂ → ℂ} {R' : ℝ} (hf : AnalyticOnNhd ℂ f (ball 0 R'))
    (Z : Finset ℂ) (hZ : ∀ ρ ∈ Z, ρ ∈ ball (0 : ℂ) R') (h0 : (0 : ℂ) ∉ Z)
    (hfin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 R') ∧
      (∀ z, z ∉ Z → G z = f z / zeroPoly Z (fun ρ => analyticOrderNatAt f ρ) z) ∧
      (∀ ρ ∈ Z, G ρ ≠ 0) := by
  classical
  set m : ℂ → ℕ := fun ρ => analyticOrderNatAt f ρ with hm
  set q : ℂ → ℂ := fun z => f z / zeroPoly Z m z with hq
  set G : ℂ → ℂ := fun z => if z ∈ Z then limUnder (𝓝[≠] z) q else q z with hG
  have hGq : ∀ z, z ∉ Z → G =ᶠ[𝓝 z] q := fun z hz => by
    filter_upwards [eventually_nmem_finset_nhds' hz] with v hv
    simp [hG, hv]
  -- local structure at a point of `Z`
  have hloc : ∀ ρ ∈ Z, AnalyticAt ℂ G ρ ∧ G ρ ≠ 0 := by
    intro ρ hρ
    have hfρ : AnalyticAt ℂ f ρ := hf ρ (hZ ρ hρ)
    obtain ⟨F, hFa, hF0, hfF⟩ := (hfρ.analyticOrderNatAt_eq_iff (hfin ρ hρ)).1 rfl
    set Q : ℂ → ℂ := fun z => (ρ ^ m ρ)⁻¹ * zeroPoly (Z.erase ρ) m z with hQ
    have hρ0 : ρ ≠ 0 := fun h => h0 (h ▸ hρ)
    have hQa : AnalyticAt ℂ Q ρ :=
      ((differentiable_const _).mul (differentiable_zeroPoly _ m)).analyticAt ρ
    have hQ0 : Q ρ ≠ 0 :=
      mul_ne_zero (inv_ne_zero (pow_ne_zero _ hρ0))
        (zeroPoly_ne_zero m (fun h => h0 (Finset.mem_of_mem_erase h)) (by simp))
    have hqFQ : q =ᶠ[𝓝[≠] ρ] fun z => F z / Q z := by
      filter_upwards [nhdsWithin_le_nhds hfF, self_mem_nhdsWithin] with z hz hzρ
      have hne : (z - ρ) ^ m ρ ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hzρ)
      simp only [hq, hz, smul_eq_mul, zeroPoly_split m hρ z, hQ]
      rw [mul_div_mul_left _ _ hne]
    have hT : Tendsto q (𝓝[≠] ρ) (𝓝 (F ρ / Q ρ)) :=
      ((hFa.div hQa hQ0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        hqFQ.symm
    have hGρ : G ρ = F ρ / Q ρ := by simp [hG, hρ, hT.limUnder_eq]
    have hGFQ : G =ᶠ[𝓝 ρ] fun z => F z / Q z := by
      refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ hGρ
      filter_upwards [eventually_nmem_finset_punctured' (S := Z) ρ, hqFQ] with z hz hz'
      simp only [hG, hz, ite_false]; exact hz'
    exact ⟨(hFa.div hQa hQ0).congr hGFQ.symm, by rw [hGρ]; exact div_ne_zero hF0 hQ0⟩
  refine ⟨G, fun z hz => ?_, fun z hz => by simp [hG, hz, hq], fun ρ hρ => (hloc ρ hρ).2⟩
  by_cases hzZ : z ∈ Z
  · exact (hloc z hzZ).1
  · have hP : zeroPoly Z m z ≠ 0 := zeroPoly_ne_zero m h0 hzZ
    have hqa : AnalyticAt ℂ q z :=
      (hf z hz).div ((differentiable_zeroPoly Z m).analyticAt z) hP
    exact hqa.congr (hGq z hzZ).symm

/-- Logarithmic derivative of `f / P` away from `Z`. -/
lemma logDeriv_div_zeroPoly {f : ℂ → ℂ} {Z : Finset ℂ} (m : ℂ → ℕ) (h0 : (0 : ℂ) ∉ Z) {s : ℂ}
    (hsZ : s ∉ Z) (hfs : f s ≠ 0) (hfd : DifferentiableAt ℂ f s) :
    logDeriv (fun z => f z / zeroPoly Z m z) s =
      deriv f s / f s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) := by
  have hP : zeroPoly Z m s ≠ 0 := zeroPoly_ne_zero m h0 hsZ
  rw [logDeriv_fun_div s hfs hP hfd ((differentiable_zeroPoly Z m) s), logDeriv_apply]
  congr 1
  have hfac : ∀ ρ ∈ Z, ((s - ρ) / ρ) ≠ 0 := fun ρ hρ =>
    div_ne_zero (sub_ne_zero.2 fun h => hsZ (h ▸ hρ)) fun h => h0 (h ▸ hρ)
  have e : zeroPoly Z m = ∏ ρ ∈ Z, fun z => ((z - ρ) / ρ) ^ m ρ := by
    ext z; simp [zeroPoly, Finset.prod_apply]
  rw [e, logDeriv_prod (f := fun ρ z => ((z - ρ) / ρ) ^ m ρ) (x := s)
    (fun ρ hρ => pow_ne_zero _ (hfac ρ hρ)) (fun ρ _ => by fun_prop)]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  have hρ0 : ρ ≠ 0 := fun h => h0 (h ▸ hρ)
  rw [logDeriv_fun_pow (f := fun z : ℂ => (z - ρ) / ρ) (x := s) (by fun_prop) (m ρ),
    logDeriv_apply]
  have hd : deriv (fun z : ℂ => (z - ρ) / ρ) s = 1 / ρ := by
    have := ((hasDerivAt_id s).sub_const ρ).div_const ρ
    simp [this.deriv]
  rw [hd]
  have hsρ : s - ρ ≠ 0 := sub_ne_zero.2 fun h => hsZ (h ▸ hρ)
  field_simp

/-- **Lemma L (Landau type), centre 0** — paper Lemma B.4 (`lem:Landau`), notes
`lemmas_4c_part3.md` §11.1 Lemma L; constant 16 as in the notes (via the exact (BC′)), `M ≥ 0`.
Let `0 < r < R'`, `f` holomorphic on `|z| < R'`, `f 0 ≠ 0`, `‖f‖ ≤ e^M ‖f 0‖` on `|z| = r`,
and let `Z` be the set of zeros of `f` in `|z| ≤ r/2`. Then for `|s| ≤ r/4` with `f s ≠ 0`:
`‖f'(s)/f(s) - ∑_{ρ ∈ Z} ord_ρ f / (s - ρ)‖ ≤ 16 M / r`. -/
theorem landau_L {f : ℂ → ℂ} {r R' M : ℝ} (hr : 0 < r) (hrR : r < R') (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (ball 0 R')) (hf0 : f 0 ≠ 0)
    (hbound : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ Real.exp M * ‖f 0‖)
    (Z : Finset ℂ) (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall (0 : ℂ) (r / 2) ∧ f ρ = 0)
    {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) (r / 4)) (hfs : f s ≠ 0) :
    ‖deriv f s / f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ 16 * M / r := by
  classical
  have hfa : AnalyticOnNhd ℂ f (ball 0 R') := hf.analyticOnNhd isOpen_ball
  have hZball : ∀ ρ ∈ Z, ρ ∈ ball (0 : ℂ) R' := fun ρ hρ => by
    have := ((hZ ρ).1 hρ).1
    rw [mem_closedBall_zero_iff] at this; rw [mem_ball_zero_iff]; linarith
  have h0Z : (0 : ℂ) ∉ Z := fun h => hf0 ((hZ 0).1 h).2
  have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) R' := mem_ball_self (by linarith)
  have hfin : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤ := by
    intro ρ hρ htop
    rw [analyticOrderAt_eq_top] at htop
    have := hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R').isPreconnected (hZball ρ hρ) htop h0ball
    exact hf0 this
  set m : ℂ → ℕ := fun ρ => analyticOrderNatAt f ρ with hm
  obtain ⟨G, hGa, hGq, hGZ⟩ := exists_quotient_zeroPoly hfa Z hZball h0Z hfin
  have hP0 : ‖zeroPoly Z m 0‖ = 1 := by
    simp only [zeroPoly, norm_prod, norm_pow, norm_div, zero_sub, norm_neg]
    refine Finset.prod_eq_one fun ρ hρ => ?_
    have : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.2 fun h => h0Z (h ▸ hρ)
    rw [div_self this, one_pow]
  have hG0 : ‖G 0‖ = ‖f 0‖ := by
    rw [hGq 0 h0Z, norm_div, hP0, div_one]
  -- maximum modulus for `G` on the closed disc of radius `r`
  have hrsub : closedBall (0 : ℂ) r ⊆ ball 0 R' := closedBall_subset_ball hrR
  have hGd : DifferentiableOn ℂ G (ball 0 R') := hGa.differentiableOn
  have hMM : ∀ z ∈ closedBall (0 : ℂ) r, ‖G z‖ ≤ Real.exp M * ‖G 0‖ := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hGd.diffContOnCl_ball hrsub) ?_ ?_
    · intro w hw
      rw [frontier_ball (0 : ℂ) hr.ne'] at hw
      have hwr : ‖w‖ = r := mem_sphere_zero_iff_norm.1 hw
      have hwZ : w ∉ Z := fun h => by
        have := ((hZ w).1 h).1; rw [mem_closedBall_zero_iff] at this; linarith
      rw [hGq w hwZ, hG0, norm_div]
      have hP : 1 ≤ ‖zeroPoly Z m w‖ := by
        simp only [zeroPoly, norm_prod, norm_pow]
        calc (1 : ℝ) = ∏ ρ ∈ Z, (1 : ℝ) ^ m ρ := by simp
          _ ≤ ∏ ρ ∈ Z, ‖(w - ρ) / ρ‖ ^ m ρ := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun ρ hρ => ?_
            refine pow_le_pow_left₀ zero_le_one ?_ _
            have hρr : ‖ρ‖ ≤ r / 2 := mem_closedBall_zero_iff.1 ((hZ ρ).1 hρ).1
            have hρpos : 0 < ‖ρ‖ := norm_pos_iff.2 fun h => h0Z (h ▸ hρ)
            rw [norm_div, le_div_iff₀ hρpos, one_mul]
            have := norm_sub_norm_le w ρ
            linarith
      calc ‖f w‖ / ‖zeroPoly Z m w‖ ≤ ‖f w‖ := div_le_self (norm_nonneg _) hP
        _ ≤ Real.exp M * ‖f 0‖ := hbound w hw
    · rwa [closure_ball (0 : ℂ) hr.ne']
  -- `G` has no zeros in the closed disc of radius `r/2`
  have hGne : ∀ z ∈ closedBall (0 : ℂ) (r / 2), G z ≠ 0 := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · exact hGZ z hzZ
    · rw [hGq z hzZ]
      have hfz : f z ≠ 0 := fun h => hzZ ((hZ z).2 ⟨hz, h⟩)
      exact div_ne_zero hfz (zeroPoly_ne_zero m h0Z hzZ)
  -- ... hence on an open disc of radius `r/2 + δ`
  set V : Set ℂ := ball (0 : ℂ) R' ∩ G ⁻¹' {0}ᶜ with hV
  have hVo : IsOpen V := hGd.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hKV : closedBall (0 : ℂ) (r / 2) ⊆ V := by
    intro z hz
    refine ⟨?_, hGne z hz⟩
    rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]; linarith
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_closedBall (0 : ℂ) (r / 2)).exists_cthickening_subset_open
    hVo hKV
  rw [cthickening_closedBall hδ.le (by positivity)] at hδsub
  set R₁ : ℝ := δ + r / 2 with hR₁
  have hR₁pos : 0 < R₁ := by positivity
  have hball₁ : ball (0 : ℂ) R₁ ⊆ V := ball_subset_closedBall.trans hδsub
  -- holomorphic logarithm of `G / G 0`
  obtain ⟨h, h0', hexp, hderiv⟩ := exists_log_of_ne_zero hR₁pos
    (hGd.mono fun z hz => (hball₁ hz).1) (fun z hz => (hball₁ hz).2)
  have hhalf : ball (0 : ℂ) (r / 2) ⊆ ball 0 R₁ := ball_subset_ball (by linarith)
  have hhalf' : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 R₁ := closedBall_subset_ball (by linarith)
  have hre : ∀ z ∈ closedBall (0 : ℂ) (r / 2), (h z).re ≤ M := by
    intro z hz
    have hz1 := hexp z (hhalf' hz)
    have hzr : z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff] at hz; rw [mem_closedBall_zero_iff]; linarith
    have hG0pos : 0 < ‖G 0‖ := by rw [hG0]; exact norm_pos_iff.2 hf0
    have h2 : Real.exp (h z).re ≤ Real.exp M := by
      rw [← Complex.norm_exp, hz1, norm_div, div_le_iff₀ hG0pos]
      exact hMM z hzr
    exact Real.exp_le_exp.1 h2
  have hsnorm : ‖s‖ ≤ r / 4 := mem_closedBall_zero_iff.1 hs
  have hslt : ‖s‖ < r / 2 := by linarith
  have hhd₁ : DifferentiableOn ℂ h (ball 0 R₁) := fun z hz =>
    (hderiv z hz).differentiableAt.differentiableWithinAt
  have hBC := norm_deriv_le_of_re_le_sphere (R := r / 2) (A := M) (by positivity)
    (hhd₁.diffContOnCl_ball hhalf') (fun ζ hζ => hre ζ (sphere_subset_closedBall hζ)) h0' hslt
  -- identify `h'(s)`
  have hsZ : s ∉ Z := fun h => hfs ((hZ s).1 h).2
  have hsball₁ : s ∈ ball (0 : ℂ) R₁ := hhalf (mem_ball_zero_iff.2 hslt)
  have hhs : deriv h s = deriv G s / G s := (hderiv s hsball₁).deriv
  have hGs : deriv G s / G s = deriv f s / f s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) := by
    have hcongr : G =ᶠ[𝓝 s] fun z => f z / zeroPoly Z m z := by
      filter_upwards [eventually_nmem_finset_nhds' hsZ] with z hz
      exact hGq z hz
    have hsR' : s ∈ ball (0 : ℂ) R' := hrsub (by
      rw [mem_closedBall_zero_iff]; linarith)
    rw [← logDeriv_apply, (logDeriv_congr_nhds hcongr).eq_of_nhds]
    exact logDeriv_div_zeroPoly m h0Z hsZ hfs
      ((hf.differentiableAt (isOpen_ball.mem_nhds hsR')))
  rw [← hGs, ← hhs]
  refine hBC.trans ?_
  have hden : 0 < (r / 2 - ‖s‖) ^ 2 := by
    have : 0 < r / 2 - ‖s‖ := by linarith
    positivity
  rw [div_le_div_iff₀ hden hr]
  have hq : r / 4 ≤ r / 2 - ‖s‖ := by linarith
  have hq2 : (r / 4) ^ 2 ≤ (r / 2 - ‖s‖) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
  nlinarith [mul_le_mul_of_nonneg_left hq2 hM]

/-! ### Lemma L with arbitrary centre; the zero set is constructed (finite by isolated zeros) -/

lemma analyticOrderNatAt_comp_add (f : ℂ → ℂ) (a z : ℂ) :
    analyticOrderNatAt (fun x => f (x + a)) z = analyticOrderNatAt f (z + a) := by
  have hg : AnalyticAt ℂ (fun x : ℂ => x + a) z := by fun_prop
  have hd : deriv (fun x : ℂ => x + a) z ≠ 0 := by simp
  have := analyticOrderAt_comp_of_deriv_ne_zero (f := f) hg hd
  simp only [analyticOrderNatAt]
  rw [show (fun x => f (x + a)) = f ∘ (fun x : ℂ => x + a) from rfl, this]

/-- **Lemma L (Landau type), constant 16** — paper Lemma B.4 (`lem:Landau`), notes
`lemmas_4c_part3.md` §11.1 Lemma L, `M ≥ 0`. The paper assumes `|f| ≤ e^M|f(s₀)|` on the closed disc; here
only on the circle `|s - s₀| = r` is needed (weaker hypothesis, same conclusion). Let `0 < r < R'`, `f` holomorphic on
`|s - s₀| < R'`, `f s₀ ≠ 0`, `‖f‖ ≤ e^M ‖f s₀‖` on `|s - s₀| = r`. Then the zeros of `f` in
`|s - s₀| ≤ r/2` form a finite set `Z`, and for `|s - s₀| ≤ r/4` with `f s ≠ 0`:
`‖f'(s)/f(s) - ∑_{ρ ∈ Z} ord_ρ f / (s - ρ)‖ ≤ 16 M / r`. -/
theorem landau_L_general {f : ℂ → ℂ} {s₀ : ℂ} {r R' M : ℝ} (hr : 0 < r) (hrR : r < R')
    (hM : 0 ≤ M) (hf : DifferentiableOn ℂ f (ball s₀ R')) (hf0 : f s₀ ≠ 0)
    (hbound : ∀ z ∈ sphere s₀ r, ‖f z‖ ≤ Real.exp M * ‖f s₀‖) :
    ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall s₀ (r / 2) ∧ f ρ = 0) ∧
      ∀ s ∈ closedBall s₀ (r / 4), f s ≠ 0 →
        ‖deriv f s / f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ 16 * M / r := by
  classical
  -- finiteness of the zero set in the closed half disc
  set K : Set ℂ := closedBall s₀ (r / 2) with hK
  have hKsub : K ⊆ ball s₀ R' := closedBall_subset_ball (by linarith)
  have hfa : AnalyticOnNhd ℂ f K := (hf.analyticOnNhd isOpen_ball).mono hKsub
  have hs₀K : s₀ ∈ K := mem_closedBall_self (by positivity)
  have hcod : {x | f x ≠ 0} ∈ codiscreteWithin K := by
    rcases hfa.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_closedBall s₀ (r / 2)).isPreconnected with h | h
    · exact absurd (h hs₀K) hf0
    · exact h
  have hfinite : (K \ {x | f x ≠ 0}).Finite :=
    IsCompact.finite_sdiff_of_mem_codiscreteWithin (isCompact_closedBall s₀ (r / 2)) hcod
  set Z : Finset ℂ := hfinite.toFinset with hZdef
  have hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall s₀ (r / 2) ∧ f ρ = 0 := by
    intro ρ; simp [hZdef, hK]
  refine ⟨Z, hZ, fun s hs hfs => ?_⟩
  -- translate to centre 0
  set g : ℂ → ℂ := fun x => f (x + s₀) with hg
  have hgd : DifferentiableOn ℂ g (ball 0 R') := by
    refine hf.comp (by fun_prop) fun x hx => ?_
    rw [mem_ball_zero_iff] at hx; rw [mem_ball, dist_eq_norm]; simpa using hx
  have hg0 : g 0 ≠ 0 := by simpa [hg] using hf0
  have hgbound : ∀ z ∈ sphere (0 : ℂ) r, ‖g z‖ ≤ Real.exp M * ‖g 0‖ := by
    intro z hz
    have : z + s₀ ∈ sphere s₀ r := by
      rw [mem_sphere_zero_iff_norm] at hz; rw [mem_sphere, dist_eq_norm]; simpa using hz
    simpa [hg] using hbound _ this
  set Zg : Finset ℂ := Z.image (fun ρ => ρ - s₀) with hZg
  have hZg' : ∀ ρ', ρ' ∈ Zg ↔ ρ' ∈ closedBall (0 : ℂ) (r / 2) ∧ g ρ' = 0 := by
    intro ρ'
    constructor
    · intro h
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨h1, h2⟩ := (hZ ρ).1 hρ
      refine ⟨?_, by simpa [hg] using h2⟩
      rw [mem_closedBall_zero_iff]; rw [mem_closedBall, dist_eq_norm] at h1; exact h1
    · rintro ⟨h1, h2⟩
      refine Finset.mem_image.2 ⟨ρ' + s₀, (hZ _).2 ⟨?_, by simpa [hg] using h2⟩, by ring⟩
      rw [mem_closedBall, dist_eq_norm]; simpa [mem_closedBall_zero_iff] using h1
  have hs' : s - s₀ ∈ closedBall (0 : ℂ) (r / 4) := by
    rw [mem_closedBall_zero_iff]; rw [mem_closedBall, dist_eq_norm] at hs; exact hs
  have hgs : g (s - s₀) ≠ 0 := by simpa [hg] using hfs
  have key := landau_L hr hrR hM hgd hg0 hgbound Zg hZg' hs' hgs
  have hderiv : deriv g (s - s₀) = deriv f s := by
    rw [hg, deriv_comp_add_const]; simp
  have hval : g (s - s₀) = f s := by simp [hg]
  have hsum : ∑ ρ' ∈ Zg, (analyticOrderNatAt g ρ' : ℂ) / (s - s₀ - ρ') =
      ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ) := by
    rw [hZg, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hg, analyticOrderNatAt_comp_add]
    simp
  rw [hderiv, hval, hsum] at key
  exact key

end

end Goldbach.Analytic

