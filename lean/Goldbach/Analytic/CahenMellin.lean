/-
Faz 5 M1. Lemma G, part 4 (Cahen–Mellin) of the paper (Lemma 5.3(4), `lem:G`); notes
`code/notes/lemmas_4c_part1.md`, Lemma G.4:
  for `c > 0`, `Re W > 0`: `e^{-W} = (1/2πi) ∫_{(c)} Γ(s) W^{-s} ds`, absolutely convergent.
With `s = c + it`, `ds = i dt`, the right side is `(1/2π) ∫_ℝ Γ(c+it) W^{-c-it} dt`.

Proof route: Mathlib's Mellin inversion theorem (`mellinInv_mellin_eq`, which is the Fourier
inversion step (FI) of the notes in Mellin variables) applied to `f(x) = e^{-Wx}`; the Mellin
transform of `f` is `Γ(s) W^{-s}` by G1 (`rotInt_eq`), and its integrability on the line
`Re s = c` follows from G2 (`norm_Gamma_le`) with `φ = ±(π/2 + |arg W|)/2`, exactly as in the
notes (`δ = (π/2 - |arg W|)/2`).
-/
import Goldbach.Analytic.GammaDecay
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Group.Integral

open Complex Set MeasureTheory Filter Topology

namespace Goldbach.Analytic

noncomputable section

/-- `y ↦ e^{-δ|y|}` is integrable on `ℝ` for `δ > 0`. -/
lemma integrable_exp_neg_mul_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun y : ℝ => Real.exp (-(δ * |y|))) := by
  set g : ℝ → ℝ := (Ici (0 : ℝ)).indicator (fun y => Real.exp (-δ * y)) with hg
  have hgi : Integrable g := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Ici
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (exp_neg_integrableOn_Ioi 0 hδ)
  have hg' : Integrable (fun y => g y + g (-y)) := hgi.add hgi.comp_neg
  have hgnn : ∀ y, 0 ≤ g y := fun y => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y
  refine hg'.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 y with h | h
  · have e : g y = Real.exp (-(δ * |y|)) := by
      rw [hg, indicator_of_mem (mem_Ici.2 h), abs_of_nonneg h, neg_mul]
    have := hgnn (-y)
    linarith
  · have e : g (-y) = Real.exp (-(δ * |y|)) := by
      rw [hg, indicator_of_mem (mem_Ici.2 (neg_nonneg.2 h)), abs_of_nonpos h, neg_mul, mul_neg]
    have := hgnn y
    linarith

/-- Bound on the Cahen–Mellin integrand (notes Lemma G, proof of part 4):
`‖Γ(c+iy) W^{-c-iy}‖ ≤ Γ(c) (1/cos φ₀)^c ‖W‖^{-c} e^{-δ|y|}`, `φ₀ = (π/2+|arg W|)/2`,
`δ = (π/2-|arg W|)/2 > 0`. -/
lemma norm_Gamma_mul_cpow_le {c : ℝ} (hc : 0 < c) {W : ℂ} (hW : 0 < W.re) (y : ℝ) :
    ‖Gamma (c + y * I) * W ^ (-(c + y * I))‖ ≤
      Real.Gamma c * (1 / Real.cos ((Real.pi / 2 + |arg W|) / 2)) ^ c * ‖W‖ ^ (-c) *
        Real.exp (-((Real.pi / 2 - |arg W|) / 2 * |y|)) := by
  have ha : |arg W| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hW)
  have ha0 : 0 ≤ |arg W| := abs_nonneg _
  have hpi := Real.pi_pos
  set φ0 : ℝ := (Real.pi / 2 + |arg W|) / 2 with hφ0
  have hφ0abs : |φ0| < Real.pi / 2 := by rw [abs_lt]; constructor <;> linarith
  have hcos : 0 < Real.cos φ0 := Real.cos_pos_of_mem_Ioo (abs_lt.1 hφ0abs)
  have hW0 : W ≠ 0 := fun h => by rw [h] at hW; simp at hW
  have hcpow : ‖W ^ (-(c + y * I))‖ ≤ ‖W‖ ^ (-c) * Real.exp (|arg W| * |y|) := by
    rw [norm_cpow_of_ne_zero hW0]
    have hre : (-((c : ℂ) + y * I)).re = -c := by simp
    have him : (-((c : ℂ) + y * I)).im = -y := by simp
    rw [hre, him, div_eq_mul_inv, ← Real.exp_neg]
    gcongr
    rw [mul_neg, neg_neg, ← abs_mul]
    exact le_abs_self _
  have hΓ : ‖Gamma (c + y * I)‖ ≤
      Real.Gamma c * (1 / Real.cos φ0) ^ c * Real.exp (-(φ0 * |y|)) := by
    rcases le_total 0 y with h | h
    · have := norm_Gamma_le c y φ0 hc hφ0abs
      rwa [abs_of_nonneg h]
    · have := norm_Gamma_le c y (-φ0) hc (by rwa [abs_neg])
      rw [Real.cos_neg] at this
      rw [abs_of_nonpos h]
      convert this using 3; ring
  have hB : 0 ≤ Real.Gamma c * (1 / Real.cos φ0) ^ c * Real.exp (-(φ0 * |y|)) :=
    mul_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hc).le
      (Real.rpow_nonneg (one_div_nonneg.2 hcos.le) _)) (Real.exp_pos _).le
  rw [norm_mul]
  calc ‖Gamma (c + y * I)‖ * ‖W ^ (-(c + y * I))‖
      ≤ (Real.Gamma c * (1 / Real.cos φ0) ^ c * Real.exp (-(φ0 * |y|))) *
          (‖W‖ ^ (-c) * Real.exp (|arg W| * |y|)) :=
        mul_le_mul hΓ hcpow (norm_nonneg _) hB
    _ = Real.Gamma c * (1 / Real.cos φ0) ^ c * ‖W‖ ^ (-c) *
          (Real.exp (-(φ0 * |y|)) * Real.exp (|arg W| * |y|)) := by ring
    _ = _ := by
        rw [← Real.exp_add]
        congr 2
        rw [hφ0]; ring

/-- **Lemma G(4) (Cahen–Mellin)** — paper Lemma 5.3(4) (`lem:G`), notes `lemmas_4c_part1.md`
Lemma G.4: for `c > 0` and `Re W > 0`, the function `t ↦ Γ(c+it) W^{-(c+it)}` is integrable on
`ℝ` (absolute convergence) and
`e^{-W} = (1/2π) ∫_ℝ Γ(c+it) W^{-(c+it)} dt = (1/2πi) ∫_{(c)} Γ(s) W^{-s} ds`. -/
theorem cahen_mellin {c : ℝ} (hc : 0 < c) {W : ℂ} (hW : 0 < W.re) :
    Integrable (fun t : ℝ => Gamma (c + t * I) * W ^ (-(c + t * I))) ∧
      exp (-W) = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Gamma (c + t * I) * W ^ (-(c + t * I)) := by
  have hW0 : W ≠ 0 := fun h => by rw [h] at hW; simp at hW
  set f : ℝ → ℂ := fun x => exp (-(W * x)) with hf
  have hmellin : ∀ s : ℂ, 0 < s.re → mellin f s = Gamma s * W ^ (-s) := by
    intro s hs
    rw [← rotInt_eq hs hW]
    simp only [mellin, rotInt, hf, smul_eq_mul]
  have hpt : ∀ t : ℝ, mellin f (c + t * I) = Gamma (c + t * I) * W ^ (-(c + t * I)) :=
    fun t => hmellin _ (by simpa using hc)
  have hint : Integrable (fun t : ℝ => Gamma (c + t * I) * W ^ (-(c + t * I))) := by
    have hδ : 0 < (Real.pi / 2 - |arg W|) / 2 := by
      have := abs_arg_lt_pi_div_two_iff.2 (Or.inl hW); linarith
    refine ((integrable_exp_neg_mul_abs hδ).const_mul
      (Real.Gamma c * (1 / Real.cos ((Real.pi / 2 + |arg W|) / 2)) ^ c * ‖W‖ ^ (-c))).mono'
      ?_ (Eventually.of_forall fun y => norm_Gamma_mul_cpow_le hc hW y)
    refine Continuous.aestronglyMeasurable (Continuous.mul ?_ ?_)
    · refine continuous_iff_continuousAt.2 fun t => ?_
      refine ContinuousAt.comp (g := Gamma) ?_ (by fun_prop)
      refine (differentiableAt_Gamma _ fun m hm => ?_).continuousAt
      have h1 := congrArg re hm
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, neg_re, natCast_re] at h1
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    · exact Continuous.const_cpow (by fun_prop) (Or.inl hW0)
  refine ⟨hint, ?_⟩
  have hconv : MellinConvergent f c := by
    unfold MellinConvergent
    simpa only [hf, smul_eq_mul] using
      integrableOn_rotIntegrand (s := (c : ℂ)) (W := W) (by simpa using hc) hW
  have hV : VerticalIntegrable (mellin f) c := by
    unfold VerticalIntegrable
    simp_rw [hpt]
    exact hint
  have hcont : ContinuousAt f 1 := by fun_prop
  have key := mellinInv_mellin_eq c f one_pos hconv hV hcont
  rw [mellinInv] at key
  simp_rw [hpt, ofReal_one, one_cpow, one_smul] at key
  rw [hf] at key
  simp only [ofReal_one, mul_one] at key
  rw [← key, Complex.real_smul]
  push_cast
  ring

end

end Goldbach.Analytic
