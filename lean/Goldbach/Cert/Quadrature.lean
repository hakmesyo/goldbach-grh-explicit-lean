import Goldbach.Cert.BoxN0

/-!
# Certificates N22 and N23: `𝗓₀ = Z⁺_ζ(0)` and `𝒥₁(0)` (Phase 5, step 2b)

`code/notes/lemmas_4c_part3.md` §1 (P3c*, `𝗓₀ := Z⁺_ζ(0)`), part 1 P3d (`Z⁺_ζ`, `W_ϑ`) and P3c(3)
(`𝒥_q(ϑ)`); `code/lean/FAZ5_PLAN.md` §1, items N22, N23.

* `𝗓₀ = ∫₀^∞ (−W₀′(t)) 2N⁺_ζ(t) dt` with `−W₀′(t) = (π^{3/2}/2) sinh(πt) cosh(πt)^{−3/2}`;
* `𝒥₁(0) = π^{−1/2} ∫₀^∞ (log(t+2) + c_{L11}) / (√(cosh πt) √(1/4+t²)) dt`, as a function of
  the constant `c = c_{L11} ≥ 0`.

**Route (not a Riemann sum).** The constant `C` of Theorem A is insensitive to `𝗓₀` and `𝒥₁(0)`
(they enter only through `𝖽₀`, `ℛ₁`, divided by powers of `N_*`; measured in
`code/numerics/cert_box_2b.py`), so closed-form majorants suffice:
`sinh x / cosh x^{3/2} ≤ cosh x^{−1/2} ≤ √2 e^{−x/2}`,
`N⁺_ζ(t) ≤ 3.77417 + (0.23767·10/27) t + t²/97`, `log(t+2) ≤ log 2 + t/2`, `√(1/4+t²) ≥ 1/2`,
and `∫₀^∞ t^k e^{−rt} dt = k!/r^{k+1}` (Mathlib's Gamma integral). Results:
`z0_le : 𝗓₀ ≤ 77/4`, `J10_le : 𝒥₁(0)(c) ≤ 1029/1000 + (1017/1000) c` for `c ≥ 0`, together with the
integrability of both integrands on `(0, ∞)`.
-/

namespace Goldbach.Cert.Box

open Real MeasureTheory Set

/-! ## Definitions -/

/-- `−W₀′(t) = (π^{3/2}/2) sinh(πt) cosh(πt)^{−3/2}` (part 1 P3d, `W₀(t) = √π cosh(πt)^{−1/2}`). -/
noncomputable def mW0p (t : ℝ) : ℝ :=
  π * sqrt π / 2 * (sinh (π * t) / (cosh (π * t) * sqrt (cosh (π * t))))

/-- `𝗓₀ = Z⁺_ζ(0) = ∫₀^∞ (−W₀′) 2N⁺_ζ dt`. -/
noncomputable def z0 : ℝ := ∫ t in Ioi 0, mW0p t * (2 * NplusZeta t)

/-- The integrand of `𝒥₁(0)` with the constant `c` in place of `c_{L11}`. -/
noncomputable def jInt (c t : ℝ) : ℝ :=
  (log (t + 2) + c) / (sqrt (cosh (π * t)) * sqrt (1 / 4 + t ^ 2))

/-- `𝒥₁(0) = π^{−1/2} ∫₀^∞ (log(t+2) + c) / (√cosh(πt) √(1/4+t²)) dt` (`c = c_{L11}`). -/
noncomputable def J10 (c : ℝ) : ℝ := 1 / sqrt π * ∫ t in Ioi 0, jInt c t

/-! ## Gamma-type integrals -/

theorem intPowExp (k : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ k * exp (-(r * t))) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ k * exp (-(r * t)) = (k.factorial : ℝ) / r ^ (k + 1) := by
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr
  have e1 : ∀ t : ℝ, t ^ ((k : ℝ) + 1 - 1) * exp (-(r * t)) = t ^ k * exp (-(r * t)) := by
    intro t; rw [add_sub_cancel_right, rpow_natCast]
  simp_rw [e1] at key
  have hval : (1 / r) ^ ((k : ℝ) + 1) * Gamma ((k : ℝ) + 1) = (k.factorial : ℝ) / r ^ (k + 1) := by
    rw [Real.Gamma_nat_eq_factorial, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast, div_pow, one_pow]
    ring
  rw [hval] at key
  refine ⟨?_, key⟩
  exact Integrable.of_integral_ne_zero (by rw [key]; positivity)

/-- `∫₀^∞ e^{−rt}(A + Bt + Ct²) dt = A/r + B/r² + 2C/r³`, with integrability. -/
theorem quadExp {r A B C : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => A * (t ^ 0 * exp (-(r * t))) + B * (t ^ 1 * exp (-(r * t))) +
      C * (t ^ 2 * exp (-(r * t)))) (Ioi 0) ∧
    ∫ t in Ioi 0, (A * (t ^ 0 * exp (-(r * t))) + B * (t ^ 1 * exp (-(r * t))) +
      C * (t ^ 2 * exp (-(r * t)))) = A / r + B / r ^ 2 + 2 * C / r ^ 3 := by
  obtain ⟨i0, v0⟩ := intPowExp 0 hr
  obtain ⟨i1, v1⟩ := intPowExp 1 hr
  obtain ⟨i2, v2⟩ := intPowExp 2 hr
  have j0 := i0.const_mul A
  have j1 := i1.const_mul B
  have j2 := i2.const_mul C
  have j01 : Integrable (fun t : ℝ => A * (t ^ 0 * exp (-(r * t))) + B * (t ^ 1 * exp (-(r * t))))
      (volume.restrict (Ioi 0)) := j0.add j1
  refine ⟨j01.add j2, ?_⟩
  rw [integral_add j01 j2, integral_add j0 j1, integral_const_mul, integral_const_mul,
    integral_const_mul, v0, v1, v2]
  simp [Nat.factorial]
  ring

/-! ## Pointwise bounds -/

theorem cosh_ge_half_exp (x : ℝ) : exp x / 2 ≤ cosh x := by
  rw [Real.cosh_eq]; have := exp_pos (-x); linarith

/-- `cosh(x)^{−1/2} ≤ √2 e^{−x/2}`. -/
theorem inv_sqrt_cosh_le (x : ℝ) : 1 / sqrt (cosh x) ≤ sqrt 2 * exp (-(x / 2)) := by
  have hc : 0 < cosh x := cosh_pos x
  have hs : sqrt (exp x / 2) ≤ sqrt (cosh x) := Real.sqrt_le_sqrt (cosh_ge_half_exp x)
  have he : sqrt (exp x / 2) = exp (x / 2) / sqrt 2 := by
    rw [Real.sqrt_div (exp_pos x).le, show exp x = exp (x / 2) ^ 2 by
      rw [← Real.exp_nat_mul]; ring_nf, Real.sqrt_sq (exp_pos _).le]
  have h2 : 0 < sqrt 2 := by positivity
  rw [he] at hs
  have hpos : 0 < exp (x / 2) / sqrt 2 := by positivity
  calc 1 / sqrt (cosh x) ≤ 1 / (exp (x / 2) / sqrt 2) := one_div_le_one_div_of_le hpos hs
    _ = sqrt 2 * exp (-(x / 2)) := by rw [Real.exp_neg]; field_simp

theorem mW0p_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ mW0p t := by
  unfold mW0p
  have hc := cosh_pos (π * t)
  have hs : 0 ≤ sinh (π * t) := Real.sinh_nonneg_iff.mpr (by have := pi_pos; positivity)
  positivity

/-- `−W₀′(t) ≤ (π^{3/2}/2) √2 e^{−πt/2}` for `t ≥ 0`. -/
theorem mW0p_le {t : ℝ} (ht : 0 ≤ t) :
    mW0p t ≤ π * sqrt π / 2 * (sqrt 2 * exp (-(π / 2 * t))) := by
  unfold mW0p
  have hc := cosh_pos (π * t)
  have hsq : 0 < sqrt (cosh (π * t)) := Real.sqrt_pos.mpr hc
  have hs : sinh (π * t) ≤ cosh (π * t) := (Real.sinh_lt_cosh _).le
  have h1 : sinh (π * t) / (cosh (π * t) * sqrt (cosh (π * t))) ≤ 1 / sqrt (cosh (π * t)) := by
    rw [div_le_div_iff₀ (by positivity) hsq]
    nlinarith
  have h2 := inv_sqrt_cosh_le (π * t)
  have h3 : -(π * t / 2) = -(π / 2 * t) := by ring
  rw [h3] at h2
  have hk : 0 ≤ π * sqrt π / 2 := by have := pi_pos; positivity
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hk

/-- `N⁺_ζ(t) ≤ 3.77417 + (0.23767·10/27) t + t²/97` for `t ≥ 0`. -/
theorem NplusZeta_le {t : ℝ} (ht : 0 ≤ t) :
    NplusZeta t ≤ 377417 / 100000 + 23767 / 270000 * t + 1 / 97 * t ^ 2 := by
  have he := e_gt_27
  have hpi0 := pi_pos
  have hR : 0 ≤ 377417 / 100000 + 23767 / 270000 * t + 1 / 97 * t ^ 2 := by positivity
  unfold NplusZeta
  split_ifs with h
  · refine max_le hR ?_
    rw [BZ_e]
    have hl := log_two_pi_ge_crude
    have hep : (27 / 10 : ℝ) / (2 * π) ≤ exp 1 / (2 * π) :=
      div_le_div_of_nonneg_right he.le (by positivity)
    have hpi4 : π < 4 := Real.pi_lt_four
    have : (27 / 10 : ℝ) / (2 * π) ≥ 27 / 80 := by
      rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have hprod : (27 / 80 : ℝ) * (179 / 100) ≤ exp 1 / (2 * π) * log (2 * π) :=
      mul_le_mul (by linarith) hl (by norm_num) (by positivity)
    nlinarith
  · push Not at h
    refine max_le hR ?_
    have ht0 : 0 < t := by linarith
    have h1 : log t ≤ t / exp 1 := by
      have := Real.log_le_sub_one_of_pos (div_pos ht0 (exp_pos 1))
      rw [log_div ht0.ne' (exp_pos 1).ne', log_exp] at this; linarith
    have hlt1 : 1 ≤ log t := by
      have := log_le_log (exp_pos 1) h; rwa [log_exp] at this
    have h2 : log (log t) ≤ log t - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hte : t / exp 1 ≤ t * (10 / 27) := by
      rw [div_le_iff₀ (exp_pos 1)]; nlinarith
    have h3 : log (t / (2 * π * exp 1)) ≤ t / (2 * π * exp 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h4 : t / (2 * π) * log (t / (2 * π * exp 1)) ≤ t / (2 * π) * (t / (2 * π * exp 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h5 : t / (2 * π) * (t / (2 * π * exp 1)) ≤ 1 / 97 * t ^ 2 := by
      have hden : (97 : ℝ) ≤ 2 * π * (2 * π * exp 1) := by
        have h3 := Real.pi_gt_three
        have h9 : (9 : ℝ) ≤ π * π := by nlinarith
        have h97 : (9 : ℝ) * (27 / 10) ≤ π * π * exp 1 :=
          mul_le_mul h9 he.le (by norm_num) (by positivity)
        have : 2 * π * (2 * π * exp 1) = 4 * (π * π * exp 1) := by ring
        linarith
      rw [show t / (2 * π) * (t / (2 * π * exp 1)) = t ^ 2 / (2 * π * (2 * π * exp 1)) by
        field_simp]
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    unfold BZ
    nlinarith

/-- Pointwise majorant of the `𝗓₀` integrand on `t ≥ 0`. -/
theorem z0_integrand_le {t : ℝ} (ht : 0 ≤ t) :
    mW0p t * (2 * NplusZeta t) ≤ π * sqrt π * sqrt 2 *
      (377417 / 100000 * (t ^ 0 * exp (-(π / 2 * t))) + 23767 / 270000 * (t ^ 1 * exp (-(π / 2 * t)))
        + 1 / 97 * (t ^ 2 * exp (-(π / 2 * t)))) := by
  have h1 := mW0p_le ht
  have h0 := mW0p_nonneg ht
  have h2 := NplusZeta_le ht
  have hN0 : 0 ≤ NplusZeta t := by unfold NplusZeta; split_ifs <;> exact le_max_left _ _
  have hE := exp_pos (-(π / 2 * t))
  have hpi0 := pi_pos
  have hk : 0 ≤ π * sqrt π / 2 * (sqrt 2 * exp (-(π / 2 * t))) := by positivity
  calc mW0p t * (2 * NplusZeta t)
      ≤ π * sqrt π / 2 * (sqrt 2 * exp (-(π / 2 * t))) *
          (2 * (377417 / 100000 + 23767 / 270000 * t + 1 / 97 * t ^ 2)) :=
        mul_le_mul h1 (by linarith) (by linarith) hk
    _ = _ := by ring

theorem NplusZeta_nonneg (t : ℝ) : 0 ≤ NplusZeta t := by
  unfold NplusZeta; split_ifs <;> exact le_max_left _ _

theorem measurable_NplusZeta : Measurable NplusZeta := by
  unfold NplusZeta BZ
  refine Measurable.ite measurableSet_Iio measurable_const ?_
  fun_prop

theorem measurable_mW0p : Measurable mW0p := by
  unfold mW0p
  fun_prop

/-- **N22.** The `𝗓₀` integrand is integrable on `(0, ∞)` and `𝗓₀ ≤ 77/4`. -/
theorem z0_integrable : IntegrableOn (fun t => mW0p t * (2 * NplusZeta t)) (Ioi 0) := by
  have hr : (0 : ℝ) < π / 2 := by have := pi_pos; positivity
  obtain ⟨hg, -⟩ := quadExp (A := 377417 / 100000) (B := 23767 / 270000) (C := 1 / 97) hr
  refine Integrable.mono' (hg.const_mul (π * sqrt π * sqrt 2)) ?_ ?_
  · exact (measurable_mW0p.mul (measurable_const.mul measurable_NplusZeta)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mW0p_nonneg ht0)
      (by have := NplusZeta_nonneg t; linarith))]
    exact z0_integrand_le ht0

theorem z0_le : z0 ≤ 77 / 4 := by
  have hr : (0 : ℝ) < π / 2 := by have := pi_pos; positivity
  obtain ⟨hg, hv⟩ := quadExp (A := 377417 / 100000) (B := 23767 / 270000) (C := 1 / 97) hr
  have hmono : z0 ≤ ∫ t in Ioi 0, π * sqrt π * sqrt 2 *
      (377417 / 100000 * (t ^ 0 * exp (-(π / 2 * t))) + 23767 / 270000 * (t ^ 1 * exp (-(π / 2 * t)))
        + 1 / 97 * (t ^ 2 * exp (-(π / 2 * t)))) := by
    unfold z0
    exact setIntegral_mono_on z0_integrable (hg.const_mul _) measurableSet_Ioi
      (fun t ht => z0_integrand_le (le_of_lt ht))
  rw [integral_const_mul, hv] at hmono
  refine hmono.trans ?_
  -- `π√π√2 (A/(π/2) + B/(π/2)² + 2C/(π/2)³) = √π √2 (2A + 4B/π + 16C/π²)`
  have hpi0 := pi_pos
  have hrw : π * sqrt π * sqrt 2 * (377417 / 100000 / (π / 2) + 23767 / 270000 / (π / 2) ^ 2 +
      2 * (1 / 97) / (π / 2) ^ 3) =
      sqrt π * sqrt 2 * (377417 / 50000 + 23767 / 67500 * (1 / π) + 16 / 97 * (1 / π) ^ 2) := by
    field_simp; ring
  rw [hrw]
  have hsp : sqrt π ≤ 17725 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; have := pi_hi; norm_num at this ⊢; linarith
  have hs2 : sqrt 2 ≤ 141422 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hI := one_div_pi_le
  have hI0 : 0 ≤ 1 / π := by positivity
  have hb : 377417 / 50000 + 23767 / 67500 * (1 / π) + 16 / 97 * (1 / π) ^ 2 ≤
      (377417 / 50000 + 23767 / 67500 * (318310 / 1000000) + 16 / 97 * (318310 / 1000000) ^ 2 : ℝ) := by
    have h' : 1 / π ≤ 318310 / 1000000 := by norm_num at hI ⊢; linarith
    have := pow_le_pow_left₀ hI0 h' 2
    nlinarith
  have hb0 : 0 ≤ 377417 / 50000 + 23767 / 67500 * (1 / π) + 16 / 97 * (1 / π) ^ 2 := by positivity
  calc sqrt π * sqrt 2 * (377417 / 50000 + 23767 / 67500 * (1 / π) + 16 / 97 * (1 / π) ^ 2)
      ≤ (17725 / 10000) * (141422 / 100000) *
          (377417 / 50000 + 23767 / 67500 * (318310 / 1000000) + 16 / 97 * (318310 / 1000000) ^ 2) :=
        mul_le_mul (mul_le_mul hsp hs2 (Real.sqrt_nonneg _) (by norm_num)) hb hb0 (by norm_num)
    _ ≤ 77 / 4 := by norm_num

/-! ## N23: `𝒥₁(0)` -/

theorem log_add_two_le {t : ℝ} (ht : 0 ≤ t) : log (t + 2) ≤ log 2 + t / 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (t + 2) / 2)
  rw [log_div (by positivity) (by norm_num)] at h
  linarith

theorem jInt_le {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    jInt c t ≤ 2 * sqrt 2 * ((log 2 + c) * (t ^ 0 * exp (-(π / 2 * t))) +
      1 / 2 * (t ^ 1 * exp (-(π / 2 * t)))) := by
  unfold jInt
  have hpi0 := pi_pos
  have hl0 : 0 ≤ log (t + 2) := log_nonneg (by linarith)
  have hnum0 : 0 ≤ log (t + 2) + c := by linarith
  have hnum : log (t + 2) + c ≤ log 2 + t / 2 + c := by linarith [log_add_two_le ht]
  have hcs := Real.sqrt_pos.mpr (cosh_pos (π * t))
  have hq : 1 / 2 ≤ sqrt (1 / 4 + t ^ 2) := by
    apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg t]
  have hw1 := inv_sqrt_cosh_le (π * t)
  have h3 : -(π * t / 2) = -(π / 2 * t) := by ring
  rw [h3] at hw1
  have hw2 : 1 / sqrt (1 / 4 + t ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hE := exp_pos (-(π / 2 * t))
  have hden : (log (t + 2) + c) / (sqrt (cosh (π * t)) * sqrt (1 / 4 + t ^ 2)) =
      (log (t + 2) + c) * (1 / sqrt (cosh (π * t))) * (1 / sqrt (1 / 4 + t ^ 2)) := by
    field_simp
  rw [hden]
  have hA : 0 ≤ 1 / sqrt (cosh (π * t)) := by positivity
  have hB : 0 ≤ 1 / sqrt (1 / 4 + t ^ 2) := by positivity
  calc (log (t + 2) + c) * (1 / sqrt (cosh (π * t))) * (1 / sqrt (1 / 4 + t ^ 2))
      ≤ (log 2 + t / 2 + c) * (sqrt 2 * exp (-(π / 2 * t))) * 2 := by
        apply mul_le_mul (mul_le_mul hnum hw1 hA (by linarith [log_add_two_le ht])) hw2 hB
        have : 0 ≤ log 2 := log_nonneg (by norm_num)
        positivity
    _ = _ := by ring

theorem jInt_nonneg {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) : 0 ≤ jInt c t := by
  unfold jInt
  have hl0 : 0 ≤ log (t + 2) := log_nonneg (by linarith)
  have hl1 : 0 ≤ log (t + 2) + c := by linarith
  positivity

theorem measurable_jInt (c : ℝ) : Measurable (jInt c) := by
  unfold jInt
  fun_prop

/-- **N23.** For `c ≥ 0` the integrand of `𝒥₁(0)` is integrable on `(0, ∞)` and
`𝒥₁(0)(c) ≤ 1029/1000 + (1017/1000) c`. -/
theorem jInt_integrable {c : ℝ} (hc : 0 ≤ c) : IntegrableOn (jInt c) (Ioi 0) := by
  have hr : (0 : ℝ) < π / 2 := by have := pi_pos; positivity
  obtain ⟨hg, -⟩ := quadExp (A := log 2 + c) (B := 1 / 2) (C := 0) hr
  have hg' : IntegrableOn (fun t : ℝ => (log 2 + c) * (t ^ 0 * exp (-(π / 2 * t))) +
      1 / 2 * (t ^ 1 * exp (-(π / 2 * t)))) (Ioi 0) := by
    refine hg.congr_fun (fun t _ => by simp) measurableSet_Ioi
  refine Integrable.mono' (hg'.const_mul (2 * sqrt 2)) (measurable_jInt c).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_eq_abs, abs_of_nonneg (jInt_nonneg hc ht0)]
  exact jInt_le hc ht0

theorem J10_le {c : ℝ} (hc : 0 ≤ c) : J10 c ≤ 1029 / 1000 + 1017 / 1000 * c := by
  have hr : (0 : ℝ) < π / 2 := by have := pi_pos; positivity
  obtain ⟨hg, hv⟩ := quadExp (A := log 2 + c) (B := 1 / 2) (C := 0) hr
  have hg' : IntegrableOn (fun t : ℝ => (log 2 + c) * (t ^ 0 * exp (-(π / 2 * t))) +
      1 / 2 * (t ^ 1 * exp (-(π / 2 * t)))) (Ioi 0) := by
    refine hg.congr_fun (fun t _ => by simp) measurableSet_Ioi
  have hv' : ∫ t in Ioi 0, ((log 2 + c) * (t ^ 0 * exp (-(π / 2 * t))) +
      1 / 2 * (t ^ 1 * exp (-(π / 2 * t)))) = (log 2 + c) / (π / 2) + 1 / 2 / (π / 2) ^ 2 := by
    rw [← show (log 2 + c) / (π / 2) + 1 / 2 / (π / 2) ^ 2 + 2 * 0 / (π / 2) ^ 3 =
        (log 2 + c) / (π / 2) + 1 / 2 / (π / 2) ^ 2 by ring, ← hv]
    congr 1; ext t; simp
  have hmono : ∫ t in Ioi 0, jInt c t ≤ ∫ t in Ioi 0, 2 * sqrt 2 *
      ((log 2 + c) * (t ^ 0 * exp (-(π / 2 * t))) + 1 / 2 * (t ^ 1 * exp (-(π / 2 * t)))) :=
    setIntegral_mono_on (jInt_integrable hc) (hg'.const_mul _) measurableSet_Ioi
      (fun t ht => jInt_le hc (le_of_lt ht))
  rw [integral_const_mul, hv'] at hmono
  have hpi0 := pi_pos
  have hsp0 : 0 < sqrt π := Real.sqrt_pos.mpr hpi0
  unfold J10
  have h1 : 1 / sqrt π * ∫ t in Ioi 0, jInt c t ≤
      1 / sqrt π * (2 * sqrt 2 * ((log 2 + c) / (π / 2) + 1 / 2 / (π / 2) ^ 2)) :=
    mul_le_mul_of_nonneg_left hmono (by positivity)
  refine h1.trans ?_
  -- `= (2√2/√π) ((log 2 + c)(2/π) + 2/π²)`
  have hrw : 1 / sqrt π * (2 * sqrt 2 * ((log 2 + c) / (π / 2) + 1 / 2 / (π / 2) ^ 2)) =
      (sqrt 2 * (1 / sqrt π)) * (4 * (1 / π) * log 2 + 4 * (1 / π) ^ 2 + 4 * (1 / π) * c) := by
    field_simp; ring
  rw [hrw]
  have hs2 : sqrt 2 ≤ 141422 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsp : 1 / sqrt π ≤ 5642 / 10000 := by
    rw [div_le_iff₀ hsp0]
    have : (177245 / 100000 : ℝ) ≤ sqrt π := by
      apply Real.le_sqrt_of_sq_le; have := pi_lo; norm_num at this ⊢; linarith
    nlinarith
  have hI := one_div_pi_le
  have hI' : 1 / π ≤ 318310 / 1000000 := by norm_num at hI ⊢; linarith
  have hI0 : 0 ≤ 1 / π := by positivity
  have hl2 : log 2 ≤ 6931471808 / 10000000000 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hl20 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hK : sqrt 2 * (1 / sqrt π) ≤ 141422 / 100000 * (5642 / 10000) :=
    mul_le_mul hs2 hsp (by positivity) (by norm_num)
  have hK0 : 0 ≤ sqrt 2 * (1 / sqrt π) := by positivity
  have hB : 4 * (1 / π) * log 2 + 4 * (1 / π) ^ 2 + 4 * (1 / π) * c ≤
      4 * (318310 / 1000000) * (6931471808 / 10000000000) + 4 * (318310 / 1000000) ^ 2 +
        4 * (318310 / 1000000) * c := by
    have a1 : (1 / π) * log 2 ≤ (318310 / 1000000) * (6931471808 / 10000000000) :=
      mul_le_mul hI' hl2 hl20 (by norm_num)
    have a2 : (1 / π) ^ 2 ≤ (318310 / 1000000) ^ 2 := pow_le_pow_left₀ hI0 hI' 2
    have a3 : (1 / π) * c ≤ (318310 / 1000000) * c := mul_le_mul_of_nonneg_right hI' hc
    linarith
  have hB0 : 0 ≤ 4 * (1 / π) * log 2 + 4 * (1 / π) ^ 2 + 4 * (1 / π) * c := by positivity
  calc sqrt 2 * (1 / sqrt π) * (4 * (1 / π) * log 2 + 4 * (1 / π) ^ 2 + 4 * (1 / π) * c)
      ≤ 141422 / 100000 * (5642 / 10000) * (4 * (318310 / 1000000) * (6931471808 / 10000000000) +
          4 * (318310 / 1000000) ^ 2 + 4 * (318310 / 1000000) * c) :=
        mul_le_mul hK hB hB0 (by norm_num)
    _ ≤ 1029 / 1000 + 1017 / 1000 * c := by nlinarith

end Goldbach.Cert.Box
