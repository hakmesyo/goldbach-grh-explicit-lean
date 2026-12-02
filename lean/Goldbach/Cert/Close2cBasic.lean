import Goldbach.Cert.Compose
import Goldbach.Hypotheses

/-!
# Phase 5, step 2c (closing) — small links

`reviews/2026-11-27_critic_faz5_step2b.md` items Ö-2, K-1 (first half), K-2:

* `W₀(t) = √π · cosh(πt)^{−1/2}` (part 1 P3d) and `HasDerivAt W₀ (−mW0p t) t`, i.e. the integrand
  `Box.mW0p` of `𝗓₀` is exactly `−W₀′`; hence `𝗓₀ = ∫₀^∞ (−W₀′(t)) · 2N⁺_ζ(t) dt` (`z0_eq_W0`);
* `𝗓₀ > 0` (needed for the merged form `M₆` of §12.3 to be an affine form of positive slope);
* `a₀` in the displayed form `(κλ)^{1/2} max{ max_{[0,c̄]} φ₀⁺, curve entry }` and its rational bound.
  (i+) (definitions.md Sürüm 1.5/1.5a; faz5_iplus): `a₀ = a₀'` (`code/notes/S1_iplus_lemma.md` §3.6; `Box.phi0I` = `φ₀'`,
  `Box.curveI` = `max(E_lo, E_hi, c_d)`, `BoxLemmaU.lean` (i+) section), `a₀' ≤ A0I = 326443/100000`
  (`Sharp.enc_a0Val_I`), `κ = 3773/10000`.
  Sürüm 1.3 (replaced by (i+)): `a₀ = a₀♮` of Lemma U♮ (`code/notes/lemmas_4c_part4.md` §4; `Box.phi0` = `φ₀♮`,
  `Box.curve0` = `a₀^{♮,curve}`) and `a₀♮ ≤ 186/25 = 7.44`.
  Sürüm 1.1 (geçersiz, Sürüm 1.3): Lemma U (Rev. 1), §5R, `κ = 937/2000`, `a₀ ≤ 102757/10000`;
* `bmorEll q T = ellD1 q T` (`rfl`): the `ℓ` of hypotheses `D1_used` and `D1_BMOR` is the `ℓ_q(t)` of the
  certificate N07 (`Box.ellD1`).
-/

namespace Goldbach.Cert.Box

open Real MeasureTheory Set

/-- `W₀(t) = √π · cosh(πt)^{−1/2}` (part 1 P3d, verbatim). -/
noncomputable def W0 (t : ℝ) : ℝ := Real.sqrt π * Real.cosh (π * t) ^ (-(1 / 2 : ℝ))

/-- **Ö-2.** `W₀′(t) = −mW0p t`, i.e. `mW0p = −W₀′`. -/
theorem hasDerivAt_W0 (t : ℝ) : HasDerivAt W0 (-mW0p t) t := by
  have hc : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have h1 : HasDerivAt (fun x => Real.cosh (π * x)) (Real.sinh (π * t) * (π * 1)) t :=
    ((hasDerivAt_id' t).const_mul π).cosh
  have h2 := (h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hc.ne')).const_mul (Real.sqrt π)
  have e1 : Real.cosh (π * t) ^ (-(1 / 2 : ℝ) - 1) =
      1 / (Real.cosh (π * t) * Real.sqrt (Real.cosh (π * t))) := by
    rw [show (-(1 / 2 : ℝ) - 1) = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hc.le,
      Real.rpow_add hc, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have hval : Real.sqrt π * (Real.sinh (π * t) * (π * 1) * (-(1 / 2 : ℝ)) *
      Real.cosh (π * t) ^ (-(1 / 2 : ℝ) - 1)) = -mW0p t := by
    rw [e1]; unfold mW0p; ring
  rw [← hval]
  exact h2

theorem deriv_W0 (t : ℝ) : deriv W0 t = -mW0p t := (hasDerivAt_W0 t).deriv

/-- `𝗓₀ = ∫₀^∞ (−W₀′(t)) · 2N⁺_ζ(t) dt` (part 1 P3d / part 3 §1, with `W₀` as defined there). -/
theorem z0_eq_W0 : z0 = ∫ t in Ioi 0, -(deriv W0 t) * (2 * NplusZeta t) := by
  unfold z0
  congr 1
  funext t
  rw [deriv_W0, neg_neg]

/-- `𝓑(e) > 0`. -/
theorem BZ_e_pos : 0 < BZ (Real.exp 1) := by
  have hpi := pi_pos
  have he := e_lt_28
  have he0 := Real.exp_pos 1
  have h2 : Real.log (Real.exp 1 / (2 * π * Real.exp 1)) = -Real.log (2 * π) := by
    rw [show Real.exp 1 / (2 * π * Real.exp 1) = (2 * π)⁻¹ by field_simp, Real.log_inv]
  have h3 : Real.log (2 * π) ≤ 2 * π - 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * π); linarith
  have h4 : Real.exp 1 / (2 * π) * Real.log (2 * π) ≤ Real.exp 1 / (2 * π) * (2 * π - 1) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : Real.exp 1 / (2 * π) * (2 * π - 1) ≤ Real.exp 1 := by
    rw [mul_sub, div_mul_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
    have : 0 ≤ Real.exp 1 / (2 * π) * 1 := by positivity
    linarith
  unfold BZ
  rw [h2, Real.log_exp, Real.log_one]
  nlinarith

/-- `𝗓₀ > 0`. -/
theorem z0_pos : 0 < z0 := by
  unfold z0
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ z0_integrable]
  · have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun t => mW0p t * (2 * NplusZeta t)) ∩ Ioi 0 := by
      intro t ht
      refine ⟨?_, ht.1⟩
      rw [Function.mem_support]
      have hpi := pi_pos
      have hs : 0 < Real.sinh (π * t) := Real.sinh_pos_iff.mpr (by have := ht.1; positivity)
      have hc := Real.cosh_pos (π * t)
      have h1 : 0 < mW0p t := by unfold mW0p; positivity
      have h2 : 0 < NplusZeta t := by
        have ht' : t < Real.exp 1 := by linarith [ht.2, e_gt_27]
        unfold NplusZeta
        simp only [ht', ↓reduceIte]
        exact lt_max_of_lt_right BZ_e_pos
      exact (mul_pos h1 (by linarith)).ne'
    calc (0 : ENNReal) < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
      _ ≤ _ := measure_mono hsub
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
    exact mul_nonneg (mW0p_nonneg (le_of_lt ht)) (by linarith [NplusZeta_nonneg t])

end Goldbach.Cert.Box

namespace Goldbach.Cert.Sharp

open Goldbach.Cert Real
open scoped Pointwise

/-- **K-2.** `a₀` in the displayed form `(κλ)^{1/2} max{ max_{[0,c̄]} φ₀⁺, curve entry }` equals `a0Val`.
(i+) (faz5_iplus): `a0Val = a₀'`, so `φ₀ = φ₀'` (`Box.phi0I`) and the curve entry is `max(E_lo, E_hi, c_d)`
(`Box.curveI`). Sürüm 1.3 (replaced by (i+)): `a₀♮` of Lemma U♮ (`lemmas_4c_part4.md` §4; `φ₀ = φ₀♮`, curve entry
`(1+c̄²)^{−1/4}(…)`). Sürüm 1.1 (geçersiz, Sürüm 1.3): Lemma U (Rev. 1), §5R. The proof is the same in all versions. -/
theorem a0Val_eq_def : a0Val =
    max (sSup ((fun u => Real.sqrt (Box.kapU * Box.lamU) * max 0 (Box.phi0I u)) ''
      Set.Icc 0 Box.cbarU)) (Real.sqrt (Box.kapU * Box.lamU) * Box.curveI) := by
  have hs : 0 ≤ Real.sqrt (Box.kapU * Box.lamU) := Real.sqrt_nonneg _
  have himg : (fun u => Real.sqrt (Box.kapU * Box.lamU) * max 0 (Box.phi0I u)) '' Set.Icc 0 Box.cbarU =
      Real.sqrt (Box.kapU * Box.lamU) • ((fun u => max 0 (Box.phi0I u)) '' Set.Icc 0 Box.cbarU) := by
    rw [← Set.image_smul, Set.image_image]; rfl
  unfold a0Val
  rw [himg, Real.sSup_smul_of_nonneg hs, smul_eq_mul, mul_max_of_nonneg _ _ hs]

/-- **K-2.** `a₀♮ ≤ A0 = 186/25 = 7.44` (Sürüm 1.3). Sürüm 1.1 (geçersiz, Sürüm 1.3): `a₀ ≤ 102757/10000`. -/
theorem a0_le : a0Val ≤ 186 / 25 := enc_a0Val.2

end Goldbach.Cert.Sharp

namespace Goldbach

/-- **K-1 (first half).** The `ℓ` of hypotheses `D1_used` (main chain, definitions.md Sürüm 1.4) and `D1_BMOR`
(`bmorEll`) is the `ℓ_q(t)` of certificate N07. -/
theorem bmorEll_eq_ellD1 (q : ℕ) (T : ℝ) : bmorEll q T = Cert.Box.ellD1 (q : ℝ) T := rfl

end Goldbach
