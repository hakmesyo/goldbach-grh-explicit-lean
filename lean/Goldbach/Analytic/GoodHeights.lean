/-
Faz 5 M2. **Lemma H′ (good heights, Hadamard-free)** — paper Lemma 5.7 (`lem:Hprime`),
s5_explicit.tex; notes `code/notes/lemmas_4c_part3.md` §11 (Lemma H′). GRH is not assumed.

Structure (as in the paper):
* **Growth** (`norm_LFunction_growth`): for `|t| ≥ 2`, `σ ≥ -8`,
  `|L(s,χ)| ≤ C_χ e^{π|t|/2} (1 + |s| + |1-s|)`. For `σ ≥ 1/2` this is (AS)(c) (M1 `AS_c`); for
  `σ ≤ 1/2` it is the functional-equation quotient (eq:FEquot), proved here from Mathlib's
  `IsPrimitive.completedLFunction_one_sub`, `LFunction = Λ / gammaFactor`, and Γ bounds
  (`|Γ(w)| ≤ Γ(Re w) ≤ M′_Γ` on `1/4 ≤ Re w ≤ 5`, `M′_Γ = max(Γ(1/4), Γ(5))` by convexity;
  reflection `Γ(w)Γ(1-w) = π / sin πw` with `|sin z| ≤ e^{|Im z|}` for the lower bound).
  **Difference from the paper's constant (not from the statement):** the paper writes
  `|ε(χ)^{-1}| = 1` and pairs the parities to get `(2/π) q^{10} M′²`; Mathlib has no
  `|τ(χ)| = √q`, so the Lean constant keeps `‖rootNumber χ‖` as a factor (the FE is used in the
  direction `Λ(s,χ) = q^{1/2-s} ε(χ) Λ(1-s, χ̄)`, so no division by `ε`), and bounds the two Gamma
  factors separately: `C_χ = max(1, 2q, 2 q^{10} ‖ε(χ)‖ M′²)`. `C_χ` only enters `A′_χ`, which
  the paper leaves non-explicit (Remark `rem:qualitative`).
* **Landau step**: M1 `landau_L_general` (paper Lemma B.4) with `r = 10`, `s₀ = 2 ± iT`, `R' = 11`.
* **Choice of height**: Lemma W (W3) on four intervals of length `11/4`, then a measure argument.
* **Lower edge**: the paper uses `L(σ - iT, χ) = conj L(σ + iT, χ̄)`; here the same argument is run
  directly with `s₀ = 2 - iT` (all inputs — (AS)(c), the growth bound, Lemma Z(3), (W3) — are
  symmetric in the sign of `t`). The statement is the paper's.
-/
import Goldbach.Analytic.WindowCount
import Goldbach.Analytic.GammaDecay
import Goldbach.Analytic.Landau
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Complex Set Metric Filter Topology

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-! ## Gamma bounds -/

/-- `M′_Γ := max(Γ(1/4), Γ(5)) = max_{[1/4,5]} Γ` (convexity of `Γ` on `(0,∞)`). -/
def MGam : ℝ := max (Real.Gamma (1 / 4)) (Real.Gamma 5)

lemma Gamma_le_MGam {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ MGam := by
  have hseg : x ∈ segment ℝ (1 / 4 : ℝ) 5 := by
    rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩
  exact Real.convexOn_Gamma.le_on_segment (by norm_num : (1 / 4 : ℝ) ∈ Ioi 0)
    (by norm_num : (5 : ℝ) ∈ Ioi 0) hseg

lemma MGam_pos : 0 < MGam :=
  lt_of_lt_of_le (Real.Gamma_pos_of_pos (by norm_num)) (le_max_left _ _)

/-- `|Γ(w)| ≤ Γ(Re w)` for `Re w > 0` (G2 with `φ = 0`). -/
lemma norm_Gamma_le_Gamma_re {w : ℂ} (hw : 0 < w.re) : ‖Gamma w‖ ≤ Real.Gamma w.re := by
  have h := norm_Gamma_le w.re w.im 0 hw (by simp [Real.pi_pos])
  simp only [Real.cos_zero, div_one, Real.one_rpow, mul_one, zero_mul, neg_zero,
    Real.exp_zero] at h
  rwa [re_add_im] at h

lemma norm_Gamma_le_MGam {w : ℂ} (h1 : 1 / 4 ≤ w.re) (h2 : w.re ≤ 5) : ‖Gamma w‖ ≤ MGam :=
  le_trans (norm_Gamma_le_Gamma_re (by linarith)) (Gamma_le_MGam h1 h2)

lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * I)‖ = Real.exp (z.im) := by
    rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp]; simp
  rw [norm_div, norm_mul, norm_I, mul_one]
  have h3 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h3]
  have := norm_sub_le (Complex.exp (-z * I)) (Complex.exp (z * I))
  rw [h1, h2] at this
  have e1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.2 (le_abs_self _)
  have e2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.2 (neg_le_abs _)
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- Lower bound via reflection: if `Im w ≠ 0` and `1/4 ≤ Re(1-w) ≤ 5`, then
`|Γ(w)| ≥ π e^{-π|Im w|} / M′_Γ`. -/
lemma norm_Gamma_ge {w : ℂ} (him : w.im ≠ 0) (h1 : 1 / 4 ≤ (1 - w).re) (h2 : (1 - w).re ≤ 5) :
    Real.pi * Real.exp (-(Real.pi * |w.im|)) / MGam ≤ ‖Gamma w‖ := by
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (Real.pi * w) ≠ 0 := by
    rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk
    have hp := Real.pi_ne_zero
    simp at this
    tauto
  have hs := norm_sin_le_exp (Real.pi * w)
  have him' : (↑Real.pi * w).im = Real.pi * w.im := by simp
  rw [him', abs_mul, abs_of_pos Real.pi_pos] at hs
  have hspos : 0 < ‖Complex.sin (Real.pi * w)‖ := norm_pos_iff.2 hsin
  have hG1 := norm_Gamma_le_MGam h1 h2
  have hnorm : ‖Gamma w‖ * ‖Gamma (1 - w)‖ = Real.pi / ‖Complex.sin (Real.pi * w)‖ := by
    rw [← norm_mul, hrefl, norm_div]; simp [abs_of_pos Real.pi_pos]
  have hrhs : Real.pi * Real.exp (-(Real.pi * |w.im|)) ≤ Real.pi / ‖Complex.sin (Real.pi * w)‖ := by
    rw [Real.exp_neg, le_div_iff₀ hspos]
    calc Real.pi * (Real.exp (Real.pi * |w.im|))⁻¹ * ‖Complex.sin (↑Real.pi * w)‖
        ≤ Real.pi * (Real.exp (Real.pi * |w.im|))⁻¹ * Real.exp (Real.pi * |w.im|) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = Real.pi := by field_simp
  have hM := MGam_pos
  rw [div_le_iff₀ hM]
  calc Real.pi * Real.exp (-(Real.pi * |w.im|)) ≤ ‖Gamma w‖ * ‖Gamma (1 - w)‖ := by
        rw [hnorm]; exact hrhs
    _ ≤ ‖Gamma w‖ * MGam := mul_le_mul_of_nonneg_left hG1 (norm_nonneg _)

/-- Upper bound for `Gammaℝ z = π^{-z/2} Γ(z/2)` with `1/2 ≤ Re z ≤ 10`. -/
lemma norm_Gammaℝ_le {z : ℂ} (h1 : 1 / 2 ≤ z.re) (h2 : z.re ≤ 10) : ‖Gammaℝ z‖ ≤ MGam := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hp : Real.pi ^ (-z / 2).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
      (by simp; linarith)
  have hG : ‖Gamma (z / 2)‖ ≤ MGam := norm_Gamma_le_MGam (by simp; linarith) (by simp; linarith)
  calc Real.pi ^ (-z / 2).re * ‖Gamma (z / 2)‖ ≤ 1 * MGam :=
        mul_le_mul hp hG (norm_nonneg _) zero_le_one
    _ = MGam := one_mul _

/-- Lower bound for `Gammaℝ z` with `-8 ≤ Re z ≤ 3/2`, `Im z ≠ 0`:
`|Gammaℝ z| ≥ e^{-π|Im z|/2} / M′_Γ`. -/
lemma norm_Gammaℝ_ge {z : ℂ} (h1 : -8 ≤ z.re) (h2 : z.re ≤ 3 / 2) (him : z.im ≠ 0) :
    Real.exp (-(Real.pi / 2 * |z.im|)) / MGam ≤ ‖Gammaℝ z‖ := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hp : Real.pi ^ (-1 : ℝ) ≤ Real.pi ^ (-z / 2).re :=
    Real.rpow_le_rpow_of_exponent_le hpi1 (by simp; linarith)
  have hp' : 1 ≤ Real.pi ^ (-z / 2).re * Real.pi := by
    have : Real.pi ^ (-1 : ℝ) * Real.pi = 1 := by
      rw [Real.rpow_neg_one]; field_simp
    nlinarith [Real.pi_pos]
  have hG := norm_Gamma_ge (w := z / 2) (by simpa using him) (by simp; linarith)
    (by simp; linarith)
  have him2 : |(z / 2).im| = |z.im| / 2 := by simp [abs_div]
  rw [him2] at hG
  have hM := MGam_pos
  have hE : 0 ≤ Real.exp (-(Real.pi / 2 * |z.im|)) / MGam := by positivity
  have heq : Real.pi * Real.exp (-(Real.pi * (|z.im| / 2))) / MGam =
      Real.pi * (Real.exp (-(Real.pi / 2 * |z.im|)) / MGam) := by ring_nf
  rw [heq] at hG
  calc Real.exp (-(Real.pi / 2 * |z.im|)) / MGam
      ≤ (Real.pi ^ (-z / 2).re * Real.pi) * (Real.exp (-(Real.pi / 2 * |z.im|)) / MGam) :=
        le_mul_of_one_le_left hE hp'
    _ = Real.pi ^ (-z / 2).re * (Real.pi * (Real.exp (-(Real.pi / 2 * |z.im|)) / MGam)) := by
        ring
    _ ≤ Real.pi ^ (-z / 2).re * ‖Gamma (z / 2)‖ :=
        mul_le_mul_of_nonneg_left hG (by positivity)

/-! ## Growth of `L(s,χ)` for `|t| ≥ 2`, `σ ≥ -8` -/

variable {N : ℕ} [NeZero N]

/-- The constant of the growth bound (see the module docstring for the difference from the
paper's `(2/π) q^{10} M′²`). -/
def Cchi (χ : DirichletCharacter ℂ N) : ℝ :=
  max 1 (max (2 * N) (2 * (N : ℝ) ^ 10 * ‖rootNumber χ‖ * MGam ^ 2))

lemma one_le_Cchi (χ : DirichletCharacter ℂ N) : 1 ≤ Cchi χ := le_max_left _ _

omit [NeZero N] in
lemma norm_gammaFactor_le (χ : DirichletCharacter ℂ N) {z : ℂ} (h1 : 1 / 2 ≤ z.re)
    (h2 : z.re ≤ 9) : ‖gammaFactor χ z‖ ≤ MGam := by
  unfold gammaFactor
  split_ifs
  · exact norm_Gammaℝ_le h1 (by linarith)
  · exact norm_Gammaℝ_le (by simp; linarith) (by simp; linarith)

omit [NeZero N] in
lemma norm_gammaFactor_ge (χ : DirichletCharacter ℂ N) {z : ℂ} (h1 : -8 ≤ z.re)
    (h2 : z.re ≤ 1 / 2) (him : z.im ≠ 0) :
    Real.exp (-(Real.pi / 2 * |z.im|)) / MGam ≤ ‖gammaFactor χ z‖ := by
  unfold gammaFactor
  split_ifs
  · exact norm_Gammaℝ_ge h1 (by linarith) him
  · have := norm_Gammaℝ_ge (z := z + 1) (by simp; linarith) (by simp; linarith)
      (by simpa using him)
    simpa using this

/-- **Growth bound** (paper proof of Lemma 5.7, "Growth", incl. eq:FEquot): for `χ` primitive,
`|Im s| ≥ 2`, `Re s ≥ -8`: `|L(s,χ)| ≤ C_χ e^{π|t|/2} (1 + |s| + |1-s|)`. -/
theorem norm_LFunction_growth {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {s : ℂ}
    (ht : 2 ≤ |s.im|) (hσ : -8 ≤ s.re) :
    ‖LFunction χ s‖ ≤ Cchi χ * Real.exp (Real.pi / 2 * |s.im|) * (1 + ‖s‖ + ‖1 - s‖) := by
  set E := Real.exp (Real.pi / 2 * |s.im|) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hC1 := one_le_Cchi χ
  have hX : 0 ≤ 1 + ‖s‖ + ‖1 - s‖ := by positivity
  rcases le_or_gt (1 / 2) s.re with h | h
  · have hAS := AS_c hχ h ht
    have a1 : (2 * N : ℝ) ≤ Cchi χ := le_max_of_le_right (le_max_left _ _)
    have a2 : 1 + ‖s‖ ≤ 1 + ‖s‖ + ‖1 - s‖ := by linarith [norm_nonneg (1 - s)]
    have hCX : 0 ≤ Cchi χ * (1 + ‖s‖ + ‖1 - s‖) := by positivity
    calc ‖LFunction χ s‖ ≤ 2 * N * (1 + ‖s‖) := hAS
      _ ≤ Cchi χ * (1 + ‖s‖ + ‖1 - s‖) := mul_le_mul a1 a2 (by positivity) (by positivity)
      _ ≤ Cchi χ * E * (1 + ‖s‖ + ‖1 - s‖) := by
          nlinarith [mul_nonneg (sub_nonneg.2 hE1) hCX]
  · have him : s.im ≠ 0 := fun h0 => by rw [h0, abs_zero] at ht; norm_num at ht
    have hs0 : s ≠ 0 := fun h0 => him (by rw [h0]; simp)
    have hL := LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
    have hFE := hχ.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hFE
    have hχi := isPrimitive_inv hχ
    have hre1 : 0 < (1 - s).re := by simp; linarith
    have h1s : (1 : ℂ) - s ≠ 0 := fun h0 => by rw [h0] at hre1; simp at hre1
    have hΛ := completed_eq_LFunction_mul χ⁻¹ (Or.inl h1s)
      (gammaFactor_ne_zero_of_re_pos χ⁻¹ hre1)
    have hAS := AS_c hχi (s := 1 - s) (by simp; linarith) (by simpa using ht)
    have hGup := norm_gammaFactor_le χ⁻¹ (z := 1 - s) (by simp; linarith) (by simp; linarith)
    have hGlow := norm_gammaFactor_ge χ (z := s) hσ h.le him
    have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    have hNpow : ‖(N : ℂ) ^ (1 - s - 1 / 2)‖ ≤ (N : ℝ) ^ 9 := by
      rw [norm_natCast_cpow_of_pos (NeZero.pos N)]
      calc (N : ℝ) ^ (1 - s - 1 / 2).re ≤ (N : ℝ) ^ (9 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
        _ = (N : ℝ) ^ 9 := by norm_cast
    have hM := MGam_pos
    have hGpos : 0 < ‖gammaFactor χ s‖ := lt_of_lt_of_le (by positivity) hGlow
    have hg : Real.exp (-(Real.pi / 2 * |s.im|)) / MGam = (E * MGam)⁻¹ := by
      rw [Real.exp_neg, hE, mul_inv, div_eq_mul_inv]
    have hLs : ‖LFunction χ s‖ ≤ ‖completedLFunction χ s‖ * (E * MGam) := by
      rw [hL, norm_div, div_le_iff₀ hGpos]
      have h1 : 1 ≤ E * MGam * ‖gammaFactor χ s‖ := by
        have hgl := hGlow; rw [hg] at hgl
        have hEM : 0 < E * MGam := by positivity
        calc (1 : ℝ) = E * MGam * (E * MGam)⁻¹ := by field_simp
          _ ≤ E * MGam * ‖gammaFactor χ s‖ := mul_le_mul_of_nonneg_left hgl hEM.le
      calc ‖completedLFunction χ s‖ = ‖completedLFunction χ s‖ * 1 := (mul_one _).symm
        _ ≤ ‖completedLFunction χ s‖ * (E * MGam * ‖gammaFactor χ s‖) :=
            mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖completedLFunction χ s‖ * (E * MGam) * ‖gammaFactor χ s‖ := by ring
    have hΛb : ‖completedLFunction χ s‖ ≤
        (N : ℝ) ^ 9 * ‖rootNumber χ‖ * (2 * N * (1 + ‖1 - s‖) * MGam) := by
      rw [hFE, hΛ, norm_mul, norm_mul, norm_mul]
      gcongr
    have hc : 2 * (N : ℝ) ^ 10 * ‖rootNumber χ‖ * MGam ^ 2 ≤ Cchi χ :=
      le_max_of_le_right (le_max_right _ _)
    calc ‖LFunction χ s‖
        ≤ (N : ℝ) ^ 9 * ‖rootNumber χ‖ * (2 * N * (1 + ‖1 - s‖) * MGam) * (E * MGam) :=
          le_trans hLs (mul_le_mul_of_nonneg_right hΛb (by positivity))
      _ = (2 * (N : ℝ) ^ 10 * ‖rootNumber χ‖ * MGam ^ 2) * E * (1 + ‖1 - s‖) := by ring
      _ ≤ Cchi χ * E * (1 + ‖s‖ + ‖1 - s‖) := by
          gcongr
          linarith [norm_nonneg s]

/-! ## Landau step -/

/-- `M^♮(T) = log C_χ + (π/2)(T+10) + log(2T+24) + log(π²/6)`. -/
def Mnat (χ : DirichletCharacter ℂ N) (T : ℝ) : ℝ :=
  Real.log (Cchi χ) + Real.pi / 2 * (T + 10) + Real.log (2 * T + 24) +
    Real.log (Real.pi ^ 2 / 6)

lemma Mnat_nonneg (χ : DirichletCharacter ℂ N) {T : ℝ} (hT : 0 ≤ T) : 0 ≤ Mnat χ T := by
  unfold Mnat
  have h1 := Real.log_nonneg (one_le_Cchi χ)
  have h2 : 0 ≤ Real.log (2 * T + 24) := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log (Real.pi ^ 2 / 6) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; nlinarith [Real.pi_gt_three])
  have h4 : 0 ≤ Real.pi / 2 * (T + 10) := by positivity
  linarith

lemma Mnat_mono (χ : DirichletCharacter ℂ N) {T T' : ℝ} (hT : 0 ≤ T) (h : T ≤ T') :
    Mnat χ T ≤ Mnat χ T' := by
  unfold Mnat
  have := Real.log_le_log (by linarith) (show 2 * T + 24 ≤ 2 * T' + 24 by linarith)
  have : Real.pi / 2 * (T + 10) ≤ Real.pi / 2 * (T' + 10) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

lemma exp_Mnat (χ : DirichletCharacter ℂ N) {T : ℝ} (hT : 0 ≤ T) :
    Real.exp (Mnat χ T) =
      Cchi χ * Real.exp (Real.pi / 2 * (T + 10)) * (2 * T + 24) * (Real.pi ^ 2 / 6) := by
  unfold Mnat
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by linarith [one_le_Cchi χ]),
    Real.exp_log (by linarith), Real.exp_log (by positivity)]

/-- **Landau step** (paper proof of Lemma 5.7, eq:landau) with `r = 10`, `s₀ = 2 + iεT`,
`ε = ±1`, `T ≥ 12`. -/
theorem landau_step {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) {T ε : ℝ} (hT : 12 ≤ T)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ Z : Finset ℂ,
      (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall ((2 : ℂ) + ((ε * T : ℝ) : ℂ) * I) (10 / 2) ∧
        LFunction χ ρ = 0) ∧
      ∀ s ∈ closedBall ((2 : ℂ) + ((ε * T : ℝ) : ℂ) * I) (10 / 4), LFunction χ s ≠ 0 →
        ‖deriv (LFunction χ) s / LFunction χ s -
            ∑ ρ ∈ Z, (analyticOrderNatAt (LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
          16 * Mnat χ T / 10 := by
  set s₀ : ℂ := (2 : ℂ) + ((ε * T : ℝ) : ℂ) * I with hs₀
  have habsε : |ε| = 1 := by rcases hε with h | h <;> simp [h]
  have hs₀re : s₀.re = 2 := by simp [hs₀]
  have hs₀im : s₀.im = ε * T := by simp [hs₀]
  have himbound : ∀ (r : ℝ) (z : ℂ), ‖z - s₀‖ ≤ r → T - r ≤ |z.im| ∧ |z.im| ≤ T + r ∧
      |z.re - 2| ≤ r := by
    intro r z hz
    have h1 : |(z - s₀).im| ≤ ‖z - s₀‖ := abs_im_le_norm _
    have h2 : |(z - s₀).re| ≤ ‖z - s₀‖ := abs_re_le_norm _
    simp only [sub_im, sub_re, hs₀im, hs₀re] at h1 h2
    have h3 : |ε * T| = T := by rw [abs_mul, habsε, one_mul, abs_of_pos (by linarith)]
    refine ⟨?_, ?_, by linarith⟩
    · have := abs_sub_abs_le_abs_sub (ε * T) z.im
      rw [h3, abs_sub_comm] at this; linarith
    · have := abs_sub_abs_le_abs_sub z.im (ε * T)
      rw [h3] at this; linarith
  have hdiff : DifferentiableOn ℂ (LFunction χ) (ball s₀ 11) := by
    intro z hz
    have hz' : ‖z - s₀‖ ≤ 11 := by rw [mem_ball, dist_eq_norm] at hz; linarith
    have hz1 : z ≠ 1 := by
      rintro rfl
      have := (himbound 11 1 hz').1; simp at this; linarith
    exact (differentiableAt_LFunction χ z (Or.inl hz1)).differentiableWithinAt
  have hs₀1 : s₀ ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hs₀re] at this; simp at this
  have hf0 : LFunction χ s₀ ≠ 0 := lemmaZ_1 χ (by rw [hs₀re]; norm_num) (Or.inr hs₀1)
  have hM0 := Mnat_nonneg χ (T := T) (by linarith)
  have hbound : ∀ z ∈ sphere s₀ 10, ‖LFunction χ z‖ ≤ Real.exp (Mnat χ T) * ‖LFunction χ s₀‖ := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    obtain ⟨hi1, hi2, hr⟩ := himbound 10 z (by linarith)
    have hgr := norm_LFunction_growth hχ (s := z) (by linarith) (by
      have := (abs_le.1 hr).1; linarith)
    have hs₀n : ‖s₀‖ ≤ 2 + T := by
      have := Complex.norm_le_abs_re_add_abs_im s₀
      rw [hs₀re, hs₀im, abs_mul, habsε, one_mul, abs_of_pos (show 0 < T by linarith)] at this
      norm_num at this; linarith
    have hzn : ‖z‖ ≤ T + 12 := by
      have := norm_le_norm_add_norm_sub' z s₀
      linarith
    have h1z : ‖1 - z‖ ≤ T + 11 := by
      have e : (1 : ℂ) - z = (1 - s₀) - (z - s₀) := by ring
      have h1s₀ : ‖1 - s₀‖ ≤ 1 + T := by
        have := Complex.norm_le_abs_re_add_abs_im (1 - s₀)
        simp only [sub_re, one_re, sub_im, one_im, hs₀re, hs₀im] at this
        rw [show |(1 : ℝ) - 2| = 1 by norm_num, zero_sub, abs_neg, abs_mul, habsε, one_mul,
          abs_of_pos (show 0 < T by linarith)] at this
        exact this
      rw [e]
      linarith [norm_sub_le (1 - s₀) (z - s₀)]
    have hexp : Real.exp (Real.pi / 2 * |z.im|) ≤ Real.exp (Real.pi / 2 * (T + 10)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hL0 := AS_d χ (s := s₀) (by rw [hs₀re])
    have hpi2 : 0 < Real.pi ^ 2 / 6 := by positivity
    rw [exp_Mnat χ (by linarith)]
    have hC := one_le_Cchi χ
    have hfac : 1 ≤ Real.pi ^ 2 / 6 * ‖LFunction χ s₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left hL0 (sq_nonneg Real.pi)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith
    have hP : 0 ≤ Cchi χ * Real.exp (Real.pi / 2 * (T + 10)) * (2 * T + 24) := by positivity
    calc ‖LFunction χ z‖ ≤ Cchi χ * Real.exp (Real.pi / 2 * |z.im|) * (1 + ‖z‖ + ‖1 - z‖) := hgr
      _ ≤ Cchi χ * Real.exp (Real.pi / 2 * (T + 10)) * (2 * T + 24) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by linarith)) (by linarith)
            (by positivity) (by positivity)
      _ ≤ Cchi χ * Real.exp (Real.pi / 2 * (T + 10)) * (2 * T + 24) *
            (Real.pi ^ 2 / 6 * ‖LFunction χ s₀‖) := le_mul_of_one_le_right hP hfac
      _ = _ := by ring
  exact landau_L_general (r := 10) (R' := 11) (by norm_num) (by norm_num) hM0 hdiff hf0 hbound

/-! ## Choice of height -/

/-- A point of `[T₀, T₀+1]` at distance `≥ 1/(2(m+1))` from every point of a finite set of at most
`m` reals (the measure argument of the paper: the `δ`-neighbourhoods have total length `< 1`). -/
lemma exists_far_point {Γs : Finset ℝ} {m : ℕ} (hcard : Γs.card ≤ m) (T₀ : ℝ) :
    ∃ T ∈ Icc T₀ (T₀ + 1), ∀ γ ∈ Γs, 1 / (2 * ((m : ℝ) + 1)) ≤ |T - γ| := by
  set δ : ℝ := 1 / (2 * ((m : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  by_contra hcon
  push Not at hcon
  have hsub : Icc T₀ (T₀ + 1) ⊆ ⋃ γ ∈ Γs, ball γ δ := by
    intro T hT
    obtain ⟨γ, hγ, h⟩ := hcon T hT
    exact mem_biUnion hγ (by rw [mem_ball, Real.dist_eq]; exact h)
  have h1 := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
  have h2 := MeasureTheory.measure_biUnion_finset_le (μ := MeasureTheory.volume) Γs
    (fun γ => ball γ δ)
  simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul] at h2
  rw [Real.volume_Icc] at h1
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  have hc : (Γs.card : ℝ) ≤ m := by exact_mod_cast hcard
  have hm : (Γs.card : ℝ) * (2 * δ) ≤ m / ((m : ℝ) + 1) := by
    rw [hδ]
    calc (Γs.card : ℝ) * (2 * (1 / (2 * ((m : ℝ) + 1)))) = Γs.card / ((m : ℝ) + 1) := by
          field_simp
      _ ≤ m / ((m : ℝ) + 1) := div_le_div_of_nonneg_right hc (by positivity)
  have hlt : (m : ℝ) / ((m : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  linarith

lemma finsum_mem_union_le {α : Type*} {f : α → ℕ} {s t : Set α} (hs : s.Finite)
    (ht : t.Finite) : ∑ᶠ i ∈ s ∪ t, f i ≤ ∑ᶠ i ∈ s, f i + ∑ᶠ i ∈ t, f i := by
  rw [← finsum_mem_union_inter hs ht]; exact Nat.le_add_right _ _

variable {q : ℕ} [NeZero q]

/-- The zeros of `L(·,χ)` in `0 < Re < 1` with `ε·γ ∈ [u, v]`. -/
def signedWindow (χ : DirichletCharacter ℂ q) (ε u v : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ u ≤ ε * ρ.im ∧ ε * ρ.im ≤ v ∧ LFunction χ ρ = 0}

lemma signedWindow_finite {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (u v : ℝ) : (signedWindow χ ε u v).Finite := by
  refine (bmorZeroSet_finite hχ (max |u| |v|)).subset ?_
  rintro ρ ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, h2, ?_, h5⟩
  have : |ρ.im| = |ε * ρ.im| := by rcases hε with h | h <;> simp [h]
  rw [this, abs_le]
  constructor
  · linarith [neg_abs_le u, le_max_left |u| |v|, le_abs_self u, neg_le_abs u,
      le_max_right |u| |v|, neg_abs_le v]
  · linarith [le_abs_self v, le_max_right |u| |v|]

/-- (W3) for a signed window `ε·γ ∈ [u, v]`, `0 < u`, `v - u ≤ 3`. -/
lemma signedWindow_count_le (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (hlen : v - u ≤ 3) :
    ((∑ᶠ ρ ∈ signedWindow χ ε u v, analyticOrderNatAt (LFunction χ) ρ : ℕ) : ℝ) ≤
      cW q * Real.log (u + 8) := by
  rcases hε with rfl | rfl
  · have hS : signedWindow χ 1 u v = zeroWindow χ u v := by
      ext ρ; simp [signedWindow, zeroWindow]
    have hd : distZero u v = u := by
      unfold distZero; rw [max_eq_left (show -v ≤ u by linarith), max_eq_right hu.le]
    have := lemmaW3 hD1 hD2 hχ huv hlen
    rw [hd] at this
    rw [hS]; exact this
  · have hS : signedWindow χ (-1) u v = zeroWindow χ (-v) (-u) := by
      ext ρ
      simp only [signedWindow, zeroWindow, mem_ofPred_eq, neg_one_mul]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, by linarith, by linarith, h5⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, by linarith, by linarith, h5⟩
    have hd : distZero (-v) (-u) = u := by
      rw [distZero_neg]; unfold distZero
      rw [max_eq_left (show -v ≤ u by linarith), max_eq_right hu.le]
    have := lemmaW3 hD1 hD2 hχ (a := -v) (b := -u) (by linarith) (by linarith)
    rw [hd] at this
    rw [hS]; exact this

/-- `m ≤ 4 c_χ log(T₀+14)` for the zeros with `ε·γ ∈ [T₀-5, T₀+6]` (paper: (W3) on four intervals
of length `11/4`). -/
lemma bigWindow_count_le (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {T₀ : ℝ}
    (hT₀ : 12 ≤ T₀) :
    ((∑ᶠ ρ ∈ signedWindow χ ε (T₀ - 5) (T₀ + 6), analyticOrderNatAt (LFunction χ) ρ : ℕ) : ℝ) ≤
      4 * cW q * Real.log (T₀ + 14) := by
  set f : ℂ → ℕ := analyticOrderNatAt (LFunction χ) with hf
  set S0 := signedWindow χ ε (T₀ - 5) (T₀ - 5 + 11 / 4) with hS0
  set S1 := signedWindow χ ε (T₀ - 5 + 11 / 4) (T₀ - 5 + 11 / 2) with hS1
  set S2 := signedWindow χ ε (T₀ - 5 + 11 / 2) (T₀ - 5 + 33 / 4) with hS2
  set S3 := signedWindow χ ε (T₀ - 5 + 33 / 4) (T₀ + 6) with hS3
  have f0 := signedWindow_finite hχ hε (T₀ - 5) (T₀ - 5 + 11 / 4)
  have f1 := signedWindow_finite hχ hε (T₀ - 5 + 11 / 4) (T₀ - 5 + 11 / 2)
  have f2 := signedWindow_finite hχ hε (T₀ - 5 + 11 / 2) (T₀ - 5 + 33 / 4)
  have f3 := signedWindow_finite hχ hε (T₀ - 5 + 33 / 4) (T₀ + 6)
  have hsub : signedWindow χ ε (T₀ - 5) (T₀ + 6) ⊆ ((S0 ∪ S1) ∪ S2) ∪ S3 := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    by_cases a1 : ε * ρ.im ≤ T₀ - 5 + 11 / 4
    · left; left; left; exact ⟨h1, h2, h3, a1, h5⟩
    by_cases a2 : ε * ρ.im ≤ T₀ - 5 + 11 / 2
    · left; left; right; exact ⟨h1, h2, by linarith, a2, h5⟩
    by_cases a3 : ε * ρ.im ≤ T₀ - 5 + 33 / 4
    · left; right; exact ⟨h1, h2, by linarith, a3, h5⟩
    · right; exact ⟨h1, h2, by linarith, h4, h5⟩
  have hU := ((f0.union f1).union f2).union f3
  have hle1 := finsum_mem_le_of_subset (f := f) hsub hU
  have hle2 : ∑ᶠ ρ ∈ ((S0 ∪ S1) ∪ S2) ∪ S3, f ρ ≤
      ∑ᶠ ρ ∈ S0, f ρ + ∑ᶠ ρ ∈ S1, f ρ + ∑ᶠ ρ ∈ S2, f ρ + ∑ᶠ ρ ∈ S3, f ρ := by
    have e1 := finsum_mem_union_le (f := f) ((f0.union f1).union f2) f3
    have e2 := finsum_mem_union_le (f := f) (f0.union f1) f2
    have e3 := finsum_mem_union_le (f := f) f0 f1
    exact le_trans e1 (Nat.add_le_add_right (le_trans e2 (Nat.add_le_add_right e3 _)) _)
  have hc := cW_nonneg q
  have hlog : ∀ u : ℝ, 0 < u → u ≤ T₀ + 6 → cW q * Real.log (u + 8) ≤ cW q * Real.log (T₀ + 14) :=
    fun u hu hu' => mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hc
  have h0 := le_trans (signedWindow_count_le hD1 hD2 hχ hε (u := T₀ - 5) (v := T₀ - 5 + 11 / 4)
    (by linarith) (by linarith) (by linarith)) (hlog _ (by linarith) (by linarith))
  have h1 := le_trans (signedWindow_count_le hD1 hD2 hχ hε (u := T₀ - 5 + 11 / 4)
    (v := T₀ - 5 + 11 / 2) (by linarith) (by linarith) (by linarith))
    (hlog _ (by linarith) (by linarith))
  have h2 := le_trans (signedWindow_count_le hD1 hD2 hχ hε (u := T₀ - 5 + 11 / 2)
    (v := T₀ - 5 + 33 / 4) (by linarith) (by linarith) (by linarith))
    (hlog _ (by linarith) (by linarith))
  have h3 := le_trans (signedWindow_count_le hD1 hD2 hχ hε (u := T₀ - 5 + 33 / 4)
    (v := T₀ + 6) (by linarith) (by linarith) (by linarith))
    (hlog _ (by linarith) (by linarith))
  have htot : ((∑ᶠ ρ ∈ signedWindow χ ε (T₀ - 5) (T₀ + 6), f ρ : ℕ) : ℝ) ≤
      (∑ᶠ ρ ∈ S0, f ρ : ℕ) + (∑ᶠ ρ ∈ S1, f ρ : ℕ) + (∑ᶠ ρ ∈ S2, f ρ : ℕ) +
        (∑ᶠ ρ ∈ S3, f ρ : ℕ) := by
    exact_mod_cast hle1.trans hle2
  linarith

/-! ## Lemma H′ -/

/-- `log² x ≤ 4x` for `x ≥ 1`. -/
lemma log_sq_le {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have hx0 : 0 ≤ x := by linarith
  have h := Real.log_le_rpow_div hx0 (show (0 : ℝ) < 1 / 2 by norm_num)
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hsq : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have h' : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have : x ^ (1 / 2 : ℝ) / (1 / 2) = 2 * x ^ (1 / 2 : ℝ) := by ring
    linarith
  calc Real.log x ^ 2 ≤ (2 * x ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left₀ hl h' 2
    _ = 4 * x := by rw [mul_pow, hsq]; ring

/-- **The constant `A′_χ` of Lemma H′** (finite; not computed numerically, as in the paper:
Remark `rem:qualitative`). -/
def Aprime (χ : DirichletCharacter ℂ q) : ℝ :=
  16 / 10 * (Real.log (Cchi χ) + Real.pi + 6) + 256 * cW q ^ 2 + 16 * cW q

/-- Lemma H′ for one sign `ε = ±1` of the ordinate. -/
theorem lemmaHprime_sign (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {T₀ : ℝ}
    (hT₀ : 12 ≤ T₀) :
    ∃ T ∈ Icc T₀ (T₀ + 1), ∀ σ ∈ Icc (-1 / 2 : ℝ) 2,
      LFunction χ ((σ : ℂ) + ((ε * T : ℝ) : ℂ) * I) ≠ 0 ∧
      ‖deriv (LFunction χ) ((σ : ℂ) + ((ε * T : ℝ) : ℂ) * I) /
          LFunction χ ((σ : ℂ) + ((ε * T : ℝ) : ℂ) * I)‖ ≤ Aprime χ * (T₀ + 1) := by
  classical
  have habsε : |ε| = 1 := by rcases hε with h | h <;> simp [h]
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
  set W := signedWindow χ ε (T₀ - 5) (T₀ + 6) with hW
  have hWfin := signedWindow_finite hχ hε (T₀ - 5) (T₀ + 6)
  set f : ℂ → ℕ := analyticOrderNatAt (LFunction χ) with hf
  set m : ℕ := ∑ᶠ ρ ∈ W, f ρ with hm
  have hmsum : m = ∑ ρ ∈ hWfin.toFinset, f ρ := finsum_mem_eq_finite_toFinset_sum _ _
  have hord : ∀ ρ ∈ W, 1 ≤ f ρ := by
    rintro ρ ⟨h1, h2, h3, h4, h5⟩
    have hb : ρ ∈ Goldbach.bmorZeroSet χ (T₀ + 6) := by
      refine ⟨h1, h2, ?_, h5⟩
      have : |ρ.im| = |ε * ρ.im| := by rw [abs_mul, habsε, one_mul]
      rw [this, abs_le]; constructor <;> linarith
    exact (mem_bmorZeroSet_order hχ hb).2
  set Γs : Finset ℝ := hWfin.toFinset.image (fun ρ => ε * ρ.im) with hΓs
  have hcard : Γs.card ≤ m := by
    refine le_trans Finset.card_image_le ?_
    rw [hmsum]
    have := Finset.card_nsmul_le_sum hWfin.toFinset f 1 (fun ρ hρ =>
      hord ρ (by simpa using hρ))
    simpa using this
  obtain ⟨T, hT, hfar⟩ := exists_far_point hcard T₀
  set δ : ℝ := 1 / (2 * ((m : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hT12 : 12 ≤ T := le_trans hT₀ hT.1
  obtain ⟨Z, hZ, hland⟩ := landau_step hχ hT12 hε
  set s₀ : ℂ := (2 : ℂ) + ((ε * T : ℝ) : ℂ) * I with hs₀
  -- every zero in the Landau disc lies in `W`, at ordinate distance `≥ δ` from `ε T`
  have hZW : ∀ ρ ∈ Z, ρ ∈ W := by
    intro ρ hρ
    obtain ⟨hρb, hρ0⟩ := (hZ ρ).1 hρ
    rw [mem_closedBall, dist_eq_norm] at hρb
    have him : |ρ.im - ε * T| ≤ 5 := by
      have h := abs_im_le_norm (ρ - s₀)
      have e : (ρ - s₀).im = ρ.im - ε * T := by simp [hs₀]
      rw [e] at h; linarith
    have hεim : |ε * ρ.im - T| ≤ 5 := by
      have e : ε * ρ.im - T = ε * (ρ.im - ε * T) := by rw [mul_sub, ← mul_assoc, hεε, one_mul]
      rw [e, abs_mul, habsε, one_mul]; exact him
    have hne : ρ.im ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_sub, abs_neg, abs_of_pos (by linarith)] at hεim; linarith
    obtain ⟨hr1, hr2⟩ := lemmaZ_3_critical hχ hne hρ0
    exact ⟨hr1, hr2, by linarith [(abs_le.1 hεim).1, hT.1], by
      linarith [(abs_le.1 hεim).2, hT.2], hρ0⟩
  have hfarW : ∀ ρ ∈ W, δ ≤ |T - ε * ρ.im| := fun ρ hρ =>
    hfar _ (Finset.mem_image.2 ⟨ρ, by simpa using hρ, rfl⟩)
  refine ⟨T, hT, fun σ hσ => ?_⟩
  set s : ℂ := (σ : ℂ) + ((ε * T : ℝ) : ℂ) * I with hs
  have hsim : s.im = ε * T := by simp [hs]
  have hsre : s.re = σ := by simp [hs]
  have hsball : s ∈ closedBall s₀ (10 / 4) := by
    rw [mem_closedBall, dist_eq_norm]
    have : s - s₀ = ((σ - 2 : ℝ) : ℂ) := by simp [hs, hs₀]
    rw [this, norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have hsne : LFunction χ s ≠ 0 := by
    intro hz
    have hne : s.im ≠ 0 := by
      rw [hsim]; intro h0
      rcases mul_eq_zero.1 h0 with h | h
      · rw [h] at habsε; simp at habsε
      · linarith
    obtain ⟨hr1, hr2⟩ := lemmaZ_3_critical hχ hne hz
    have hsW : s ∈ W := ⟨hr1, hr2, by rw [hsim, ← mul_assoc, hεε, one_mul]; linarith [hT.1],
      by rw [hsim, ← mul_assoc, hεε, one_mul]; linarith [hT.2], hz⟩
    have := hfarW s hsW
    rw [hsim, ← mul_assoc, hεε, one_mul, sub_self, abs_zero] at this
    linarith
  refine ⟨hsne, ?_⟩
  have hL := hland s hsball hsne
  -- the sum over the zeros
  have hsum : ‖∑ ρ ∈ Z, (f ρ : ℂ) / (s - ρ)‖ ≤ (m : ℝ) / δ := by
    calc ‖∑ ρ ∈ Z, (f ρ : ℂ) / (s - ρ)‖ ≤ ∑ ρ ∈ Z, ‖(f ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (f ρ : ℝ) / δ := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          rw [norm_div, Complex.norm_natCast]
          have hd : δ ≤ ‖s - ρ‖ := by
            have h1 := hfarW ρ (hZW ρ hρ)
            have h2 : |T - ε * ρ.im| = |(s - ρ).im| := by
              rw [sub_im, hsim]
              have e : T - ε * ρ.im = ε * (ε * T - ρ.im) := by
                rw [mul_sub, ← mul_assoc, hεε, one_mul]
              rw [e, abs_mul, habsε, one_mul]
            exact le_trans h1 (h2 ▸ abs_im_le_norm _)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ0 hd
      _ = (∑ ρ ∈ Z, (f ρ : ℝ)) / δ := by rw [Finset.sum_div]
      _ ≤ (m : ℝ) / δ := by
          refine div_le_div_of_nonneg_right ?_ hδ0.le
          have hsub : Z ⊆ hWfin.toFinset := fun ρ hρ => by simpa using hZW ρ hρ
          have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun ρ => (f ρ : ℝ)) hsub
            (fun _ _ _ => Nat.cast_nonneg _)
          rw [hmsum]; push_cast; exact this
  have hmδ : (m : ℝ) / δ = 2 * m * (m + 1) := by rw [hδ]; field_simp
  have hderiv : ‖deriv (LFunction χ) s / LFunction χ s‖ ≤
      16 * Mnat χ (T₀ + 1) / 10 + 2 * m * (m + 1) := by
    have hMm := Mnat_mono χ (T := T) (T' := T₀ + 1) (by linarith) hT.2
    calc ‖deriv (LFunction χ) s / LFunction χ s‖
        ≤ ‖deriv (LFunction χ) s / LFunction χ s - ∑ ρ ∈ Z, (f ρ : ℂ) / (s - ρ)‖ +
            ‖∑ ρ ∈ Z, (f ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
      _ ≤ 16 * Mnat χ T / 10 + (m : ℝ) / δ := add_le_add hL hsum
      _ ≤ 16 * Mnat χ (T₀ + 1) / 10 + 2 * m * (m + 1) := by rw [hmδ]; linarith
  -- final constant
  have hmb := bigWindow_count_le hD1 hD2 hχ hε hT₀
  rw [← hW] at hmb
  have hmb' : (m : ℝ) ≤ 4 * cW q * Real.log (T₀ + 14) := hmb
  have hc := cW_nonneg q
  set x := T₀ + 1 with hx
  have hx13 : 13 ≤ x := by linarith
  have hlog14 : 0 ≤ Real.log (T₀ + 14) := Real.log_nonneg (by linarith)
  have hl1 : Real.log (T₀ + 14) ≤ 2 * x := by
    have := Real.log_le_sub_one_of_pos (show 0 < T₀ + 14 by linarith); linarith
  have hl2 : Real.log (T₀ + 14) ^ 2 ≤ 8 * x := by
    have := log_sq_le (show (1 : ℝ) ≤ T₀ + 14 by linarith); linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmsq : (m : ℝ) ^ 2 ≤ 16 * cW q ^ 2 * (8 * x) := by
    calc (m : ℝ) ^ 2 ≤ (4 * cW q * Real.log (T₀ + 14)) ^ 2 := pow_le_pow_left₀ hm0 hmb' 2
      _ = 16 * cW q ^ 2 * Real.log (T₀ + 14) ^ 2 := by ring
      _ ≤ 16 * cW q ^ 2 * (8 * x) := mul_le_mul_of_nonneg_left hl2 (by positivity)
  have hmlin : (m : ℝ) ≤ 4 * cW q * (2 * x) :=
    le_trans hmb' (mul_le_mul_of_nonneg_left hl1 (by positivity))
  have hMx : Mnat χ (T₀ + 1) ≤ (Real.log (Cchi χ) + Real.pi + 6) * x := by
    unfold Mnat
    have hC := Real.log_nonneg (one_le_Cchi χ)
    have a1 : Real.log (Cchi χ) ≤ Real.log (Cchi χ) * x := le_mul_of_one_le_right hC (by linarith)
    have a2 : Real.pi / 2 * (T₀ + 1 + 10) ≤ Real.pi * x := by
      rw [hx]; nlinarith [Real.pi_pos]
    have a3 : Real.log (2 * (T₀ + 1) + 24) ≤ 4 * x := by
      have := Real.log_le_sub_one_of_pos (show 0 < 2 * (T₀ + 1) + 24 by linarith); linarith
    have a4 : Real.log (Real.pi ^ 2 / 6) ≤ 2 * x := by
      have := Real.log_le_sub_one_of_pos (show 0 < Real.pi ^ 2 / 6 by positivity)
      have hp : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2]
      linarith
    nlinarith
  have hfinal : 16 * Mnat χ (T₀ + 1) / 10 + 2 * m * (m + 1) ≤ Aprime χ * x := by
    unfold Aprime
    have e : 2 * (m : ℝ) * (m + 1) = 2 * (m : ℝ) ^ 2 + 2 * m := by ring
    rw [e]
    nlinarith
  exact le_trans hderiv hfinal

/-- **Lemma H′ (good heights)** — paper Lemma 5.7 (`lem:Hprime`): assume (D1) and (D2) (through
Lemma W); GRH is not assumed. Let `χ` be primitive of conductor `q ≥ 1`. There is
`A′_χ < ∞` (`Aprime χ`) such that for every `T₀ ≥ 12` there are `T₊, T₋ ∈ [T₀, T₀+1]` with
`L(s,χ) ≠ 0` and `|L′/L(s,χ)| ≤ A′_χ (T₀+1)` on the segments `{σ ± iT_± : -1/2 ≤ σ ≤ 2}`. -/
theorem lemmaHprime (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ∃ A : ℝ, ∀ T₀ : ℝ, 12 ≤ T₀ →
      ∃ Tp ∈ Icc T₀ (T₀ + 1), ∃ Tm ∈ Icc T₀ (T₀ + 1),
        (∀ σ ∈ Icc (-1 / 2 : ℝ) 2, LFunction χ ((σ : ℂ) + (Tp : ℂ) * I) ≠ 0 ∧
          ‖deriv (LFunction χ) ((σ : ℂ) + (Tp : ℂ) * I) / LFunction χ ((σ : ℂ) + (Tp : ℂ) * I)‖
            ≤ A * (T₀ + 1)) ∧
        (∀ σ ∈ Icc (-1 / 2 : ℝ) 2, LFunction χ ((σ : ℂ) - (Tm : ℂ) * I) ≠ 0 ∧
          ‖deriv (LFunction χ) ((σ : ℂ) - (Tm : ℂ) * I) / LFunction χ ((σ : ℂ) - (Tm : ℂ) * I)‖
            ≤ A * (T₀ + 1)) := by
  refine ⟨Aprime χ, fun T₀ hT₀ => ?_⟩
  obtain ⟨Tp, hTp, hp⟩ := lemmaHprime_sign hD1 hD2 hχ (ε := 1) (Or.inl rfl) hT₀
  obtain ⟨Tm, hTm, hm⟩ := lemmaHprime_sign hD1 hD2 hχ (ε := -1) (Or.inr rfl) hT₀
  refine ⟨Tp, hTp, Tm, hTm, fun σ hσ => ?_, fun σ hσ => ?_⟩
  · have := hp σ hσ
    simpa using this
  · have := hm σ hσ
    have e : (σ : ℂ) + ((-1 * Tm : ℝ) : ℂ) * I = (σ : ℂ) - (Tm : ℂ) * I := by push_cast; ring
    rw [e] at this
    exact this

end

end Goldbach.Analytic
