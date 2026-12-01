import Mathlib
import Goldbach.Cert.BoxLemmaU

/-!
# Lemma E and Lemma K of the sharp zero-sum majorant A6♮ (Sürüm 1.3)

Paper source: `code/notes/lemmas_4c_part4.md` §1 (Lemma E) and §3 (Lemma K). These are the two new
one-variable ingredients of A6♮ / Lemma U♮ (§2, §4); the remaining analytic part of A6♮ (zero sums,
integration by parts) belongs to milestone M5. The constant certificate (`Cert/BoxLemmaU.lean`,
`Cert/Compose.lean`) evaluates `a₀♮` of Lemma U♮; Lemma K is the fact that makes its curve entry valid.

* **Lemma E** (`lemmaE`): for `σ > 0`,
  `∫₀^∞ e^{−σt}/(t+e) dt ≤ log(1 + 1/(σe))`, and the integrand is integrable on `(0, ∞)`.
  Proof as in the note (Tonelli for nonnegative functions, steps 1–4): `1/(t+e) = ∫_t^∞ (y+e)^{−2} dy`
  (`inv_eq_lintegral`), the order of integration over the triangle `0 < t < y` is exchanged
  (`triangle_swap`, `MeasureTheory.lintegral_lintegral_swap`), `∫₀^y e^{−σt} dt ≤ |(0,y) ∩ (−∞,1/σ]|`
  (`exp_part_le`), and the exchange is undone with the weight `𝟙_{t ≤ 1/σ}`;
  `∫₀^{1/σ} dt/(t+e) = log(1 + 1/(σe))`.
* **Lemma K** (`lemmaK`): for `c̄ > 0`, `m(t) = k(t) · log(1 + (1 + c̄/t)/e)` with `k(t) = t (t² + c̄²)^{−1/4}`
  is strictly increasing on `(0, ∞)`; consequently (`lemmaK_curve`) `k(t) 𝔡_n(c̄/t) ≤ k(1) 𝔡_n(c̄)` for
  `n ≥ 0`, `0 < t ≤ 1`, with `𝔡_n = Goldbach.Cert.Box.dN n` of the certificate. The numerical inputs:
  `H(w) = w log w − 2w + 2(1 + 1/e) ≥ 0` for `w > 0` (`H_nonneg`; minimum `H(e) = 2 + 2/e − e > 0`) and
  `e < 1 + √3` (`e_lt_one_add_sqrt_three`).
-/

namespace Goldbach.Analytic.LemmaEK

open Real MeasureTheory Set Filter Topology

/-! ## Lemma K -/

/-- `e < 1 + √3` (`e < 2.7183 < 2.732 < 1 + √3`, `1.732² = 2.999824 < 3`). -/
theorem e_lt_one_add_sqrt_three : exp 1 < 1 + Real.sqrt 3 := by
  have he := Real.exp_one_lt_d9
  have hs : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- `2 + 2/e − e > 0` (equivalent to `e < 1 + √3` for `e > 0`). -/
theorem two_add_two_div_e_sub_e_pos : 0 < 2 + 2 / exp 1 - exp 1 := by
  have he := Real.exp_one_lt_d9
  have he' := Real.exp_one_gt_d9
  have h0 : 0 < exp 1 := exp_pos 1
  have h2 : (2 : ℝ) / 2.7182818286 ≤ 2 / exp 1 := div_le_div_of_nonneg_left (by norm_num) h0 he.le
  have : (2 : ℝ) + 2 / 2.7182818286 - 2.7182818286 > 0 := by norm_num
  linarith

/-- `2 + 2/e − e > 0` is equivalent to `e² − 2e − 2 < 0`, i.e. to `e < 1 + √3` (for `e > 0`). -/
theorem two_add_two_div_e_sub_e_pos_iff : 0 < 2 + 2 / exp 1 - exp 1 ↔ exp 1 < 1 + Real.sqrt 3 := by
  have h0 : 0 < exp 1 := exp_pos 1
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have key : 0 < 2 + 2 / exp 1 - exp 1 ↔ exp 1 ^ 2 - 2 * exp 1 - 2 < 0 := by
    have e1 : 2 + 2 / exp 1 - exp 1 = -(exp 1 ^ 2 - 2 * exp 1 - 2) / exp 1 := by
      field_simp; ring
    rw [e1, div_pos_iff_of_pos_right h0]; constructor <;> intro h <;> linarith
  rw [key]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    -- e ≥ 1 + √3 > 0 gives e² − 2e − 2 = (e − 1)² − 3 ≥ 0
    have h1 : Real.sqrt 3 ≤ exp 1 - 1 := by linarith
    have h2 : Real.sqrt 3 ^ 2 ≤ (exp 1 - 1) ^ 2 := pow_le_pow_left₀ hs0 h1 2
    nlinarith
  · intro h
    have h1 : exp 1 - 1 < Real.sqrt 3 := by linarith
    have h3 : 1 < exp 1 := by have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith
    have h2 : (exp 1 - 1) ^ 2 < Real.sqrt 3 ^ 2 := by
      apply pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
    nlinarith

/-- **Lemma K, step 4.** `H(w) = w log w − 2w + 2(1 + 1/e) ≥ 0` for every `w > 0` (its minimum on `(0,∞)` is
`H(e) = 2 + 2/e − e > 0`). Proof: with `x = w/e`, `w log w − 2w + e = e(x log x − x + 1) ≥ 0`
(`log x ≥ 1 − 1/x`), and `2(1 + 1/e) − e > 0`. -/
theorem H_nonneg {w : ℝ} (hw : 0 < w) : 0 ≤ w * log w - 2 * w + 2 * (1 + 1 / exp 1) := by
  have he : 0 < exp 1 := exp_pos 1
  set x := w / exp 1 with hx
  have hx0 : 0 < x := div_pos hw he
  have hwx : w = exp 1 * x := by rw [hx]; field_simp
  have hlog : log w = log x + 1 := by
    rw [hwx, log_mul he.ne' hx0.ne', log_exp]; ring
  have h1 : 1 - x⁻¹ ≤ log x := Real.one_sub_inv_le_log_of_pos hx0
  have h2 : 0 ≤ x * log x - x + 1 := by
    have : x * (1 - x⁻¹) ≤ x * log x := mul_le_mul_of_nonneg_left h1 hx0.le
    have e : x * (1 - x⁻¹) = x - 1 := by field_simp
    linarith
  have h3 : w * log w - 2 * w + exp 1 = exp 1 * (x * log x - x + 1) := by
    rw [hlog, hwx]; ring
  have h4 : 0 ≤ exp 1 * (x * log x - x + 1) := mul_nonneg he.le h2
  have h5 := two_add_two_div_e_sub_e_pos
  have h6 : 2 * (1 + 1 / exp 1) = 2 + 2 / exp 1 := by ring
  linarith

/-- `k(t) = t (t² + c̄²)^{−1/4}` (`lemmas_4c_part4.md` notation; `(κλ)^{1/2} k(t)` is the curve weight). -/
noncomputable def kfun (c t : ℝ) : ℝ := t * (t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ))

/-- `ℓ(t) = log(1 + (1 + c̄/t)/e)`. -/
noncomputable def ellfun (c t : ℝ) : ℝ := log (1 + (1 + c / t) / exp 1)

/-- `m(t) = k(t) ℓ(t)`. -/
noncomputable def mfun (c t : ℝ) : ℝ := kfun c t * ellfun c t

theorem hasDerivAt_kfun {c t : ℝ} (hc : 0 < c) :
    HasDerivAt (kfun c)
      ((t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2 / (2 * (t ^ 2 + c ^ 2)))) t := by
  have hg : 0 < t ^ 2 + c ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c ^ 2) (2 * t) t := by
    have := (hasDerivAt_pow 2 t).add_const (c ^ 2)
    simpa using this
  have h2 := h1.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hg.ne')
  have h3 := (hasDerivAt_id t).mul h2
  have hfun : kfun c = fun x => id x * (x ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) := by
    funext x; simp [kfun]
  rw [hfun]
  convert h3 using 1
  rw [Real.rpow_sub hg, Real.rpow_one]
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_ellfun {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (ellfun c)
      (((c * (-(t ^ 2)⁻¹)) / exp 1) / (1 + (1 + c / t) / exp 1)) t := by
  have he : 0 < exp 1 := exp_pos 1
  have hinv : HasDerivAt (fun x : ℝ => c * x⁻¹) (c * (-(t ^ 2)⁻¹)) t :=
    (hasDerivAt_inv ht.ne').const_mul c
  have hw : HasDerivAt (fun x : ℝ => 1 + (1 + c * x⁻¹) / exp 1) ((c * (-(t ^ 2)⁻¹)) / exp 1) t := by
    have := ((hinv.const_add 1).div_const (exp 1)).const_add 1
    simpa using this
  have hpos : 0 < 1 + (1 + c / t) / exp 1 := by positivity
  have hl := hw.log (by rw [← div_eq_mul_inv]; exact hpos.ne')
  have hfun : ellfun c = fun x => log (1 + (1 + c * x⁻¹) / exp 1) := by
    funext x; simp [ellfun, div_eq_mul_inv]
  rw [hfun]
  convert hl using 1
  rw [div_eq_mul_inv c t]

/-- The algebraic core of Lemma K, step 5. -/
theorem key_pos {G A L w a : ℝ} (hG : 0 < G) (hA : 1 / 2 < A) (hL : 0 < L) (hw : 0 < w)
    (hH : 0 ≤ w * L - 2 * w + 2 * a) : 0 < G * (A * L - (w - a) / w) := by
  apply mul_pos hG
  have h1 : (w - a) / w ≤ L / 2 := by
    rw [div_le_iff₀ hw]; nlinarith
  have h2 : L / 2 < A * L := by nlinarith
  linarith

theorem deriv_mfun_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    0 < (t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2 / (2 * (t ^ 2 + c ^ 2))) * ellfun c t +
      kfun c t * (((c * (-(t ^ 2)⁻¹)) / exp 1) / (1 + (1 + c / t) / exp 1)) := by
  have he : 0 < exp 1 := exp_pos 1
  have hg : 0 < t ^ 2 + c ^ 2 := by positivity
  set G := (t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) with hGdef
  have hG : 0 < G := Real.rpow_pos_of_pos hg _
  set w := 1 + (1 + c / t) / exp 1 with hwdef
  set a := 1 + 1 / exp 1 with hadef
  have hct : 0 < c / t := div_pos hc ht
  have hw1 : 1 < w := by
    have : 0 < (1 + c / t) / exp 1 := by positivity
    linarith
  have hw : 0 < w := by linarith
  have hL : 0 < log w := Real.log_pos hw1
  have hA : 1 / 2 < 1 - t ^ 2 / (2 * (t ^ 2 + c ^ 2)) := by
    have h1 : t ^ 2 / (2 * (t ^ 2 + c ^ 2)) < 1 / 2 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hc]
    linarith
  have hH := H_nonneg hw
  have hk := key_pos (a := a) hG hA hL hw (by rw [hadef]; linarith)
  have hwa : w - a = c / (t * exp 1) := by
    rw [hwdef, hadef]; field_simp; ring
  have heq : G * (1 - t ^ 2 / (2 * (t ^ 2 + c ^ 2))) * log w +
      kfun c t * (((c * (-(t ^ 2)⁻¹)) / exp 1) / w) =
      G * ((1 - t ^ 2 / (2 * (t ^ 2 + c ^ 2))) * log w - (w - a) / w) := by
    rw [hwa]
    unfold kfun
    rw [← hGdef]
    field_simp
    ring
  have hell : ellfun c t = log w := rfl
  rw [hell, heq]
  exact hk

theorem hasDerivAt_mfun {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    HasDerivAt (mfun c)
      ((t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) * (1 - t ^ 2 / (2 * (t ^ 2 + c ^ 2))) * ellfun c t +
        kfun c t * (((c * (-(t ^ 2)⁻¹)) / exp 1) / (1 + (1 + c / t) / exp 1))) t := by
  have h := (hasDerivAt_kfun (t := t) hc).mul (hasDerivAt_ellfun hc ht)
  have hfun : mfun c = fun x => kfun c x * ellfun c x := rfl
  rw [hfun]
  exact h

/-- **Lemma K.** For `c̄ > 0`, `m(t) = k(t) log(1 + (1 + c̄/t)/e)` is strictly increasing on `(0, ∞)`. -/
theorem lemmaK {c : ℝ} (hc : 0 < c) : StrictMonoOn (mfun c) (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro x hx
    exact (hasDerivAt_mfun hc hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_mfun hc hx).deriv]
    exact deriv_mfun_pos hc hx

/-- `m(t) > 0` for `t > 0` (Lemma K, step 1). -/
theorem mfun_pos {c t : ℝ} (hc : 0 < c) (ht : 0 < t) : 0 < mfun c t := by
  have he : 0 < exp 1 := exp_pos 1
  have hg : 0 < t ^ 2 + c ^ 2 := by positivity
  have hct : 0 < c / t := div_pos hc ht
  unfold mfun kfun ellfun
  apply mul_pos (mul_pos ht (Real.rpow_pos_of_pos hg _))
  apply Real.log_pos
  have : 0 < (1 + c / t) / exp 1 := by positivity
  linarith

/-- **Lemma K, second statement.** For `n ≥ 0` and `0 < t ≤ 1`:
`k(t) 𝔡_n(c̄/t) ≤ k(1) 𝔡_n(c̄)`, with `𝔡_n(u) = √(π/2) n log(1 + (1+u)/e)` = `Goldbach.Cert.Box.dN n u`. -/
theorem lemmaK_curve {c n t : ℝ} (hc : 0 < c) (hn : 0 ≤ n) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    kfun c t * Goldbach.Cert.Box.dN n (c / t) ≤ kfun c 1 * Goldbach.Cert.Box.dN n c := by
  have hm : mfun c t ≤ mfun c 1 := (lemmaK hc).le_iff_le ht0 (by norm_num : (0 : ℝ) < 1) |>.2 ht1
  have hs : 0 ≤ Real.sqrt (π / 2) * n := mul_nonneg (Real.sqrt_nonneg _) hn
  have e1 : kfun c t * Goldbach.Cert.Box.dN n (c / t) = Real.sqrt (π / 2) * n * mfun c t := by
    unfold Goldbach.Cert.Box.dN mfun ellfun; ring
  have e2 : kfun c 1 * Goldbach.Cert.Box.dN n c = Real.sqrt (π / 2) * n * mfun c 1 := by
    unfold Goldbach.Cert.Box.dN mfun ellfun; rw [div_one]; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hm hs

/-! ## Lemma E -/

/-- Step 1 of Lemma E: for `t > −e`, `∫_t^∞ (y+e)^{−2} dy = 1/(t+e)` (as a lower integral). -/
theorem inv_eq_lintegral {t : ℝ} (ht : 0 < t + exp 1) :
    ENNReal.ofReal (1 / (t + exp 1)) = ∫⁻ y in Ioi t, ENNReal.ofReal (((y + exp 1) ^ 2)⁻¹) := by
  have hderiv : ∀ x ∈ Ici t, HasDerivAt (fun y => -(y + exp 1)⁻¹) (((x + exp 1) ^ 2)⁻¹) x := by
    intro x hx
    have hx' : x + exp 1 ≠ 0 := by have : t ≤ x := hx; linarith
    have h2 : HasDerivAt (fun y => (y + exp 1)⁻¹) (-1 / (x + exp 1) ^ 2) x := by
      have := ((hasDerivAt_id' x).add_const (exp 1)).inv hx'
      convert this using 1
    have h3 := h2.neg
    have e : -(-1 / (x + exp 1) ^ 2) = ((x + exp 1) ^ 2)⁻¹ := by field_simp
    rw [e] at h3
    exact h3
  have hpos : ∀ x ∈ Ioi t, 0 ≤ ((x + exp 1) ^ 2)⁻¹ := fun x _ => by positivity
  have hlim : Tendsto (fun y => -(y + exp 1)⁻¹) atTop (𝓝 0) := by
    have : Tendsto (fun y => (y + exp 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    simpa using this.neg
  have hint : IntegrableOn (fun y => ((y + exp 1) ^ 2)⁻¹) (Ioi t) :=
    integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hval : ∫ y in Ioi t, ((y + exp 1) ^ 2)⁻¹ = 0 - -(t + exp 1)⁻¹ :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi hpos),
    hval]
  congr 1
  ring

/-- Tonelli on the triangle `0 < t < y`: for measurable `φ, g ≥ 0`,
`∫_{t>0} φ(t) ∫_{y>t} g(y) dy dt = ∫_y g(y) ∫_{0<t<y} φ(t) dt dy`. -/
theorem triangle_swap {φ g : ℝ → ENNReal} (hφ : Measurable φ) (hg : Measurable g) :
    ∫⁻ t in Ioi 0, φ t * ∫⁻ y in Ioi t, g y = ∫⁻ y, g y * ∫⁻ t in Ioo 0 y, φ t := by
  set S : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2} with hS
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  set F : ℝ × ℝ → ENNReal := S.indicator (fun p => φ p.1 * g p.2) with hF
  have hFm : Measurable F := (((hφ.comp measurable_fst).mul (hg.comp measurable_snd))).indicator hSm
  have h1 : ∀ t, ∫⁻ y, F (t, y) = (Ioi 0).indicator (fun t => φ t * ∫⁻ y in Ioi t, g y) t := by
    intro t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht), ← lintegral_const_mul _ hg,
        ← lintegral_indicator measurableSet_Ioi]
      congr 1
      funext y
      simp only [hF, hS, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioi]
      by_cases hy : t < y <;> simp [ht, hy]
    · rw [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
      have : ∀ y, F (t, y) = 0 := by
        intro y
        simp only [hF, hS, Set.indicator_apply, Set.mem_ofPred_eq]
        simp [ht]
      simp [this]
  have h2 : ∀ y, ∫⁻ t, F (t, y) = g y * ∫⁻ t in Ioo 0 y, φ t := by
    intro y
    rw [← lintegral_const_mul _ hφ, ← lintegral_indicator measurableSet_Ioo]
    congr 1
    funext t
    simp only [hF, hS, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ioo]
    split_ifs <;> ring
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (f := fun t y => F (t, y)) hFm.aemeasurable
  calc ∫⁻ t in Ioi 0, φ t * ∫⁻ y in Ioi t, g y
      = ∫⁻ t, (Ioi 0).indicator (fun t => φ t * ∫⁻ y in Ioi t, g y) t :=
        (lintegral_indicator measurableSet_Ioi _).symm
    _ = ∫⁻ t, ∫⁻ y, F (t, y) := by simp only [h1]
    _ = ∫⁻ y, ∫⁻ t, F (t, y) := hswap
    _ = ∫⁻ y, g y * ∫⁻ t in Ioo 0 y, φ t := by simp only [h2]

/-- Step 3 of Lemma E: `∫_{(0,y)} e^{−σt} dt ≤ |(0,y) ∩ (−∞, 1/σ]|` (i.e. `M_σ(y) ≤ min(y, 1/σ)`). -/
theorem exp_part_le {σ y : ℝ} (hσ : 0 < σ) :
    ∫⁻ t in Ioo 0 y, ENNReal.ofReal (exp (-(σ * t))) ≤
      ∫⁻ t in Ioo 0 y, (Iic (1 / σ)).indicator 1 t := by
  rcases le_or_gt y 0 with hy | hy
  · rw [Ioo_eq_empty (not_lt.2 hy)]; simp
  rw [lintegral_indicator_one measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  -- the left side is `ofReal ((1 − e^{−σy})/σ)`
  have hcont : Continuous fun t : ℝ => exp (-(σ * t)) := by fun_prop
  have hint : IntegrableOn (fun t : ℝ => exp (-(σ * t))) (Ioo 0 y) :=
    (hcont.integrableOn_Icc (a := 0) (b := y)).mono_set Ioo_subset_Icc_self
  have hnn : ∀ t ∈ Ioo (0 : ℝ) y, 0 ≤ exp (-(σ * t)) := fun t _ => (exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioo hnn)]
  have hval : ∫ t in Ioo 0 y, exp (-(σ * t)) = (1 - exp (-(σ * y))) / σ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) y, HasDerivAt (fun t => -exp (-(σ * t)) / σ) (exp (-(σ * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t => -(σ * t)) (-σ) x := by
        have h := ((hasDerivAt_id' x).const_mul σ).neg
        rw [mul_one] at h
        exact h
      have h2 := (h1.exp.neg).div_const σ
      have e : -(exp (-(σ * x)) * -σ) / σ = exp (-(σ * x)) := by field_simp
      rw [e] at h2
      exact h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 y)]
    simp only [mul_zero, neg_zero, exp_zero]
    ring
  rw [hval]
  rcases le_or_gt y (1 / σ) with hym | hym
  · -- `(0, y) ⊆ (−∞, 1/σ]`: bound by `y`, using `1 − e^{−z} ≤ z`
    have hset : Iic (1 / σ) ∩ Ioo 0 y = Ioo 0 y := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨h.2.le.trans hym, h⟩
    rw [hset, Real.volume_Ioo, sub_zero]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ hσ]
    have := Real.add_one_le_exp (-(σ * y))
    linarith
  · -- `(0, y) ∩ (−∞, 1/σ] = (0, 1/σ]`: bound by `1/σ`, using `e^{−σy} ≥ 0`
    have hset : Iic (1 / σ) ∩ Ioo 0 y = Ioc 0 (1 / σ) := by
      ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, lt_of_le_of_lt h.2 hym⟩
    rw [hset, Real.volume_Ioc, sub_zero]
    apply ENNReal.ofReal_le_ofReal
    have := exp_pos (-(σ * y))
    rw [div_le_div_iff_of_pos_right hσ]
    linarith

/-- `∫₀^{1/σ} dt/(t+e) = log(1 + 1/(σe))`. -/
theorem integral_inv_shift {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Ioc 0 (1 / σ), 1 / (t + exp 1) = log (1 + 1 / (σ * exp 1)) := by
  have he : 0 < exp 1 := exp_pos 1
  rw [← intervalIntegral.integral_of_le (by positivity)]
  have h1 : ∫ t in (0 : ℝ)..(1 / σ), 1 / (t + exp 1) = ∫ t in (0 : ℝ)..(1 / σ), (t + exp 1)⁻¹ := by
    simp only [one_div]
  rw [h1, intervalIntegral.integral_comp_add_right (fun x => x⁻¹) (exp 1), zero_add,
    integral_inv_of_pos he (by positivity)]
  congr 1
  field_simp
  ring

/-- **Lemma E** (`lemmas_4c_part4.md` §1). For `σ > 0` the function `t ↦ e^{−σt}/(t+e)` is integrable on
`(0, ∞)` and `∫₀^∞ e^{−σt}/(t+e) dt ≤ log(1 + 1/(σe))`. -/
theorem lemmaE {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t => exp (-(σ * t)) / (t + exp 1)) (Ioi 0) ∧
      ∫ t in Ioi 0, exp (-(σ * t)) / (t + exp 1) ≤ log (1 + 1 / (σ * exp 1)) := by
  have he : 0 < exp 1 := exp_pos 1
  have hgm : Measurable fun y : ℝ => ENNReal.ofReal (((y + exp 1) ^ 2)⁻¹) := by
    apply ENNReal.measurable_ofReal.comp; fun_prop
  have hφm : Measurable fun t : ℝ => ENNReal.ofReal (exp (-(σ * t))) := by
    apply ENNReal.measurable_ofReal.comp; fun_prop
  have hψm : Measurable ((Iic (1 / σ)).indicator (1 : ℝ → ENNReal)) :=
    measurable_one.indicator measurableSet_Iic
  -- step 1: the lower integral of the integrand, with `1/(t+e) = ∫_t^∞ (y+e)^{−2} dy`
  have hL : ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(σ * t)) / (t + exp 1)) =
      ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(σ * t))) *
        ∫⁻ y in Ioi t, ENNReal.ofReal (((y + exp 1) ^ 2)⁻¹) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t + exp 1 := by have : (0 : ℝ) < t := ht; linarith
    dsimp only
    rw [← inv_eq_lintegral ht', ← ENNReal.ofReal_mul (exp_pos _).le, div_eq_mul_one_div]
  -- step 4 (read backwards): the weight `𝟙_{t ≤ 1/σ}` gives `∫₀^{1/σ} dt/(t+e)`
  have hR : ∫⁻ t in Ioi 0, (Iic (1 / σ)).indicator (1 : ℝ → ENNReal) t *
        ∫⁻ y in Ioi t, ENNReal.ofReal (((y + exp 1) ^ 2)⁻¹) =
      ∫⁻ t in Ioc 0 (1 / σ), ENNReal.ofReal (1 / (t + exp 1)) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
    congr 1
    funext t
    by_cases h0 : 0 < t
    · have ht' : 0 < t + exp 1 := by linarith
      by_cases h1 : t ≤ 1 / σ
      · simp only [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from h0),
          indicator_of_mem (show t ∈ Ioc 0 (1 / σ) from ⟨h0, h1⟩),
          indicator_of_mem (show t ∈ Iic (1 / σ) from h1), Pi.one_apply, one_mul]
        exact (inv_eq_lintegral ht').symm
      · simp only [indicator_of_mem (show t ∈ Ioi (0 : ℝ) from h0),
          indicator_of_notMem (show t ∉ Ioc 0 (1 / σ) from fun h => h1 h.2),
          indicator_of_notMem (show t ∉ Iic (1 / σ) from h1), zero_mul]
    · simp only [indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from h0),
        indicator_of_notMem (show t ∉ Ioc 0 (1 / σ) from fun h => h0 h.1)]
  -- steps 2–4: Tonelli, `M_σ(y) ≤ min(y, 1/σ)`, Tonelli backwards
  have hmain : ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(σ * t)) / (t + exp 1)) ≤
      ENNReal.ofReal (log (1 + 1 / (σ * exp 1))) := by
    rw [hL, triangle_swap hφm hgm]
    calc ∫⁻ y, ENNReal.ofReal (((y + exp 1) ^ 2)⁻¹) * ∫⁻ t in Ioo 0 y, ENNReal.ofReal (exp (-(σ * t)))
        ≤ ∫⁻ y, ENNReal.ofReal (((y + exp 1) ^ 2)⁻¹) *
            ∫⁻ t in Ioo 0 y, (Iic (1 / σ)).indicator (1 : ℝ → ENNReal) t :=
          lintegral_mono fun y => mul_le_mul_of_nonneg_left (exp_part_le hσ) zero_le
      _ = ∫⁻ t in Ioi 0, (Iic (1 / σ)).indicator (1 : ℝ → ENNReal) t *
            ∫⁻ y in Ioi t, ENNReal.ofReal (((y + exp 1) ^ 2)⁻¹) := (triangle_swap hψm hgm).symm
      _ = ∫⁻ t in Ioc 0 (1 / σ), ENNReal.ofReal (1 / (t + exp 1)) := hR
      _ = ENNReal.ofReal (log (1 + 1 / (σ * exp 1))) := by
          have hcont : ContinuousOn (fun t : ℝ => 1 / (t + exp 1)) (Icc 0 (1 / σ)) := by
            apply ContinuousOn.div continuousOn_const (by fun_prop)
            intro x hx; have : (0 : ℝ) ≤ x := hx.1; linarith
          have hint : IntegrableOn (fun t : ℝ => 1 / (t + exp 1)) (Ioc 0 (1 / σ)) :=
            (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
          have hnn : ∀ t ∈ Ioc (0 : ℝ) (1 / σ), 0 ≤ 1 / (t + exp 1) := by
            intro t ht; have : (0 : ℝ) < t := ht.1; positivity
          rw [← ofReal_integral_eq_lintegral_ofReal hint
            (ae_restrict_of_forall_mem measurableSet_Ioc hnn), integral_inv_shift hσ]
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ exp (-(σ * t)) / (t + exp 1) := by
    intro t ht; have : (0 : ℝ) < t := ht; positivity
  have hmeas : AEStronglyMeasurable (fun t => exp (-(σ * t)) / (t + exp 1)) (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable; fun_prop
  have hfin : ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(σ * t)) / (t + exp 1)) < ⊤ :=
    lt_of_le_of_lt hmain ENNReal.ofReal_lt_top
  refine ⟨?_, ?_⟩
  · refine ⟨hmeas, ?_⟩
    rw [HasFiniteIntegral]
    calc ∫⁻ t in Ioi 0, ‖exp (-(σ * t)) / (t + exp 1)‖ₑ
        = ∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(σ * t)) / (t + exp 1)) := by
          apply setLIntegral_congr_fun measurableSet_Ioi
          intro t ht
          exact Real.enorm_of_nonneg (hnn t ht)
      _ < ⊤ := hfin
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi hnn) hmeas]
    have hlog : 0 ≤ log (1 + 1 / (σ * exp 1)) := by
      apply Real.log_nonneg; have : 0 ≤ 1 / (σ * exp 1) := by positivity
      linarith
    calc (∫⁻ t in Ioi 0, ENNReal.ofReal (exp (-(σ * t)) / (t + exp 1))).toReal
        ≤ (ENNReal.ofReal (log (1 + 1 / (σ * exp 1)))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hmain
      _ = log (1 + 1 / (σ * exp 1)) := ENNReal.toReal_ofReal hlog

end Goldbach.Analytic.LemmaEK
