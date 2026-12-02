import Goldbach.Cert.BoxN0

/-!
# Certificate N26♮: the constant `a₀♮` of Lemma U♮ (Sürüm 1.3)

**Generated file** — produced by `code/numerics/cert_box_2b.py --params 1.3` (do not edit by hand).

`code/notes/lemmas_4c_part4.md` §4 (Lemma U♮, with the sharp zero-sum majorant A6♮ of §2): with
`n₁ = 1/π`, `n₀^{D1}`, `n₀^ζ` of `Goldbach.Cert.BoxN0`, `κ = 3773/10000`, `λ = 667/1250`,
`N_* = 64670000000000`, `κ_- = κ − N_*^{−1/2}`, `c̄ = 2πλ/κ_-²`, `𝔡_n(u) = √(π/2) n log(1 + (1+u)/e)`,
`b_A♮ = √π n₀^{D1}(1 + log κ) + √(2/π)(n₁(log κ + log(e + 2/π)) + n₁) + √(π/2) n₀^{D1} log(1 + 2/(πe))`,
`b_A^{ζ♮} = √π n₀^ζ + √(2/π)(n₁ log(e + 2/π) + n₁) + √(π/2) n₀^ζ log(1 + 2/(πe))`,
`b_B♮(u) = √(π/2)(n₁ log(κ(e+1+u)) + n₁)`,
`φ₀♮(u) = (1+u²)^{−1/4}[(1+u) b_B♮(u) + max(b_A^{ζ♮} + 𝔡_{n₀^ζ}(u), b_A♮ + 𝔡_{n₀^{D1}}(u))]`,
`a₀♮ = (κλ)^{1/2} max{ max_{[0,c̄]} (φ₀♮)⁺, a₀^{♮,curve} }`, where
`a₀^{♮,curve} = (1+c̄²)^{−1/4}[(1+c̄)[b_B♮(c̄)]⁺ + max(b_A^{ζ♮} + 𝔡_{n₀^ζ}(c̄), [b_A♮]⁺ + 𝔡_{n₀^{D1}}(c̄))]`.
Proved: both entries are `≤ A0 = 186 / 25` (`a0_segment_le`, `a0_curve_le`), i.e. `a₀♮ ≤ A0`.
The names `phi0`, `curve0`, `a0_segment_le`, `a0_curve_le` are those of the Sürüm 1.1 file (Lemma U (Rev. 1));
their content is now the ♮ form. Sürüm 1.1 (geçersiz, Sürüm 1.3): `κ = 937/2000`, `φ₀` of `lemmas_4c_part3.md`
§5R, `A0 = 102757/10000` (archived; `results/faz5_step2b/20261127-001110`).

Method (no assumption on where the maximum of `φ₀♮` lies — it is interior, near `u ≈ 0.34`): the D1 branch
is `≤` the ζ branch (`log κ ≤ 0`, `n₀^{D1} ≤ n₀^ζ`, `𝔡_n` nondecreasing in `n`). On a box `[u₀,u₁]` the ζ
numerator `(1+u) b_B♮(u) + b_A^{ζ♮} + 𝔡_{n₀^ζ}(u)` is nondecreasing and `(1+u²)^{−1/4}` is nonincreasing, so
`φ₀♮ ≤ num(u₁)/r` with `r⁴ ≤ 1+u₀²`; `log(e+1+u₁)` is bounded by the tangent line at a rational anchor `a`
with a Taylor-certified `log a ≤ L_a`, and `log κ ≤ LKu` (`box_le`). 32 boxes cover `[0, c̄_u]`,
`c̄ ≤ c̄_u = 2943963208083 / 125000000000`; 31 anchors.
-/

namespace Goldbach.Cert.Box

open Real

/-! ## Definitions (`lemmas_4c_part4.md` §4, verbatim) -/

noncomputable def kapU : ℝ := 3773 / 10000
noncomputable def lamU : ℝ := 667 / 1250
noncomputable def NstarU : ℝ := 64670000000000
/-- `κ_- = κ − N_*^{−1/2}`. -/
noncomputable def kapmU : ℝ := kapU - 1 / sqrt NstarU
/-- `c̄ = 2πλ/κ_-²`. -/
noncomputable def cbarU : ℝ := 2 * π * lamU / kapmU ^ 2
/-- `(1+u²)^{−1/4}` (written with square roots; `w4_eq_rpow`). -/
noncomputable def w4 (u : ℝ) : ℝ := 1 / sqrt (sqrt (1 + u ^ 2))
/-- `𝔡_n(u) = √(π/2) · n · log(1 + (1+u)/e)` (`lemmas_4c_part4.md` §2). -/
noncomputable def dN (n u : ℝ) : ℝ := sqrt (π / 2) * n * log (1 + (1 + u) / exp 1)
/-- `b_A^{ζ♮}`. -/
noncomputable def bAzN : ℝ := sqrt π * n0Zeta + sqrt (2 / π) * (1 / π * log (exp 1 + 2 / π) + 1 / π) +
  sqrt (π / 2) * n0Zeta * log (1 + 2 / (π * exp 1))
/-- `b_A♮` (D1 part). -/
noncomputable def bAdN : ℝ := sqrt π * n0D1 * (1 + log kapU) +
  sqrt (2 / π) * (1 / π * (log kapU + log (exp 1 + 2 / π)) + 1 / π) +
  sqrt (π / 2) * n0D1 * log (1 + 2 / (π * exp 1))
/-- `b_B♮(u)` (the same for both branches). -/
noncomputable def bBN (u : ℝ) : ℝ := sqrt (π / 2) * (1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π)
/-- `φ₀♮(u)` of Lemma U♮. -/
noncomputable def phi0 (u : ℝ) : ℝ :=
  w4 u * ((1 + u) * bBN u + max (bAzN + dN n0Zeta u) (bAdN + dN n0D1 u))
/-- The curve entry `a₀^{♮,curve}` (without the factor `(κλ)^{1/2}`). -/
noncomputable def curve0 : ℝ :=
  w4 cbarU * ((1 + cbarU) * max 0 (bBN cbarU) +
    max (bAzN + dN n0Zeta cbarU) (max 0 bAdN + dN n0D1 cbarU))

theorem w4_eq_rpow (u : ℝ) : (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) = w4 u := by
  have h0 : 0 ≤ 1 + u ^ 2 := by positivity
  unfold w4
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0, Real.rpow_neg h0, one_div]
  norm_num

/-- `𝔡_n(u) = √(π/2) n (log(e+1+u) − 1)` for `u ≥ 0`. -/
theorem dN_eq (n : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    dN n u = sqrt (π / 2) * n * (log (exp 1 + 1 + u) - 1) := by
  have he := exp_pos 1
  have h1 : 1 + (1 + u) / exp 1 = (exp 1 + 1 + u) / exp 1 := by field_simp; ring
  unfold dN
  rw [h1, log_div (by linarith) he.ne', log_exp]

/-! ## Rational enclosures of the constants -/

noncomputable def N1u : ℝ := 3183098861837907 / 10000000000000000
noncomputable def Eu : ℝ := 27182818284590453 / 10000000000000000
noncomputable def EIu : ℝ := 459849301464303 / 1250000000000000
noncomputable def SPIu : ℝ := 17724538509055161 / 10000000000000000
noncomputable def S2Pu : ℝ := 3989422804014327 / 5000000000000000
noncomputable def SP2u : ℝ := 12533141373155003 / 10000000000000000
noncomputable def SKLu : ℝ := 140217214305163 / 312500000000000
noncomputable def LEPu : ℝ := 121042244088077 / 100000000000000
noncomputable def L2PEu : ℝ := 21042244088077 / 100000000000000
noncomputable def LKu : ℝ := -48735732600593 / 50000000000000
noncomputable def BAZu : ℝ := 1314926711840859 / 100000000000000
noncomputable def CBu : ℝ := 2943963208083 / 125000000000
noncomputable def A0 : ℝ := 186 / 25

theorem N1u_ge : 1 / π ≤ N1u := by
  have := one_div_pi_le; unfold N1u; norm_num at this ⊢; linarith
theorem Eu_ge : exp 1 ≤ Eu := by
  have := e_hi; unfold Eu; norm_num at this ⊢; linarith
theorem EIu_ge : 1 / exp 1 ≤ EIu := by
  have h := e_lo
  rw [div_le_iff₀ (exp_pos 1)]
  unfold EIu; norm_num at h ⊢; nlinarith
theorem SPIu_ge : sqrt π ≤ SPIu := by
  rw [Real.sqrt_le_left (by unfold SPIu; norm_num)]
  have := pi_hi; unfold SPIu; norm_num at this ⊢; linarith
theorem S2Pu_ge : sqrt (2 / π) ≤ S2Pu := by
  rw [Real.sqrt_le_left (by unfold S2Pu; norm_num)]
  have h := one_div_pi_le
  have : 2 / π = 2 * (1 / π) := by ring
  rw [this]; unfold S2Pu; norm_num at h ⊢; nlinarith
theorem SP2u_ge : sqrt (π / 2) ≤ SP2u := by
  rw [Real.sqrt_le_left (by unfold SP2u; norm_num)]
  have := pi_hi; unfold SP2u; norm_num at this ⊢; linarith
theorem SKLu_ge : sqrt (kapU * lamU) ≤ SKLu := by
  rw [Real.sqrt_le_left (by unfold SKLu; norm_num)]
  unfold SKLu kapU lamU; norm_num
theorem LEPu_ge : log (exp 1 + 2 / π) ≤ LEPu := by
  have h1 : exp 1 + 2 / π ≤ Eu + 2 * N1u := by
    have := Eu_ge; have := N1u_ge
    have : 2 / π = 2 * (1 / π) := by ring
    linarith
  have h2 : log (Eu + 2 * N1u) ≤ LEPu := by
    apply log_le_of_le_expLo (by unfold Eu N1u; norm_num) (by unfold LEPu; norm_num) 2 15 (by norm_num)
    unfold Eu N1u LEPu
    simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact (log_le_log (by positivity) h1).trans h2
theorem L2PEu_ge : log (1 + 2 / (π * exp 1)) ≤ L2PEu := by
  have hpi := pi_pos
  have he := exp_pos 1
  have h1 : 1 + 2 / (π * exp 1) ≤ 1 + 2 * N1u * EIu := by
    have hN := N1u_ge; have hE := EIu_ge
    have e1 : 2 / (π * exp 1) = 2 * ((1 / π) * (1 / exp 1)) := by field_simp
    have h0 : 0 ≤ 1 / exp 1 := by positivity
    have : (1 / π) * (1 / exp 1) ≤ N1u * EIu := mul_le_mul hN hE h0 (by unfold N1u; norm_num)
    rw [e1]; linarith
  have h2 : log (1 + 2 * N1u * EIu) ≤ L2PEu := by
    apply log_le_of_le_expLo (by unfold N1u EIu; norm_num) (by unfold L2PEu; norm_num) 1 11 (by norm_num)
    unfold N1u EIu L2PEu
    simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  exact (log_le_log (by positivity) h1).trans h2
theorem LKu_ge : log kapU ≤ LKu := by
  have h : (48735732600593 / 50000000000000 : ℝ) ≤ log (1 / kapU) := by
    apply le_log_of_expHi_le (by norm_num) 1 14 (by norm_num) (by norm_num) (by norm_num)
    unfold kapU
    simp only [expHi, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  have := log_le_neg_of_le_log_inv (by unfold kapU; norm_num) h
  unfold LKu; linarith

theorem log_kapU_neg : log kapU ≤ 0 := by
  unfold kapU; exact (log_nonpos (by norm_num) (by norm_num))

theorem L2PE_nonneg : 0 ≤ log (1 + 2 / (π * exp 1)) := by
  have hpi := pi_pos; have he := exp_pos 1
  exact log_nonneg (by have : 0 ≤ 2 / (π * exp 1) := (by positivity); linarith)

theorem dN_nonneg {n u : ℝ} (hn : 0 ≤ n) (hu : 0 ≤ u) : 0 ≤ dN n u := by
  have he := exp_pos 1
  have hl : 0 ≤ log (1 + (1 + u) / exp 1) :=
    log_nonneg (by have : 0 ≤ (1 + u) / exp 1 := (by positivity); linarith)
  unfold dN; positivity

theorem dN_mono_n {n n' u : ℝ} (hnn : n ≤ n') (hu : 0 ≤ u) : dN n u ≤ dN n' u := by
  have he := exp_pos 1
  have hl : 0 ≤ log (1 + (1 + u) / exp 1) :=
    log_nonneg (by have : 0 ≤ (1 + u) / exp 1 := (by positivity); linarith)
  unfold dN
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnn (Real.sqrt_nonneg _)) hl

theorem bBN_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ bBN u := by
  unfold bBN
  have he := e_gt_27
  have hl : 0 ≤ log (kapU * (exp 1 + 1 + u)) := by
    apply log_nonneg; unfold kapU; nlinarith
  have hpi := pi_pos
  positivity

theorem bAzN_nonneg : 0 ≤ bAzN := by
  unfold bAzN
  have he := e_gt_27
  have hpi := pi_pos
  have h2p : (0 : ℝ) < 2 / π := by positivity
  have hl : 0 ≤ log (exp 1 + 2 / π) := log_nonneg (by linarith)
  have hl2 := L2PE_nonneg
  have : 0 ≤ n0Zeta := by unfold n0Zeta; norm_num
  positivity

theorem bAzN_le : bAzN ≤ BAZu := by
  have hpi := pi_pos
  have h1 := SPIu_ge; have h2 := S2Pu_ge; have h3 := N1u_ge; have h4 := LEPu_ge
  have h5 := SP2u_ge; have h6 := L2PEu_ge; have hl2 := L2PE_nonneg
  have he := e_gt_27
  have h2p : (0 : ℝ) < 2 / π := by positivity
  have hl : 0 ≤ log (exp 1 + 2 / π) := log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num
  have hin : 1 / π * log (exp 1 + 2 / π) + 1 / π ≤ N1u * LEPu + N1u := by
    have a1 : 1 / π * log (exp 1 + 2 / π) ≤ N1u * LEPu :=
      mul_le_mul h3 h4 hl (by unfold N1u; norm_num)
    linarith
  have hin0 : 0 ≤ 1 / π * log (exp 1 + 2 / π) + 1 / π := by positivity
  have b1 : sqrt π * n0Zeta ≤ SPIu * n0Zeta := mul_le_mul_of_nonneg_right h1 hn
  have b2 : sqrt (2 / π) * (1 / π * log (exp 1 + 2 / π) + 1 / π) ≤ S2Pu * (N1u * LEPu + N1u) :=
    mul_le_mul h2 hin hin0 (by unfold S2Pu; norm_num)
  have b3 : sqrt (π / 2) * n0Zeta * log (1 + 2 / (π * exp 1)) ≤ SP2u * n0Zeta * L2PEu :=
    mul_le_mul (mul_le_mul_of_nonneg_right h5 hn) h6 hl2 (by unfold SP2u n0Zeta; norm_num)
  have b4 : SPIu * n0Zeta + S2Pu * (N1u * LEPu + N1u) + SP2u * n0Zeta * L2PEu ≤ BAZu := by
    unfold SPIu n0Zeta S2Pu N1u LEPu SP2u L2PEu BAZu; norm_num
  unfold bAzN; linarith

theorem bAdN_le_bAzN : bAdN ≤ bAzN := by
  have hpi := pi_pos
  have hk := log_kapU_neg
  have hD : (0 : ℝ) ≤ n0D1 := by unfold n0D1; norm_num
  have hDZ : n0D1 ≤ n0Zeta := by unfold n0D1 n0Zeta; norm_num
  have hs := Real.sqrt_nonneg π
  have hs2 := Real.sqrt_nonneg (2 / π)
  have hs3 := Real.sqrt_nonneg (π / 2)
  have hl2 := L2PE_nonneg
  have c1 : n0D1 * (1 + log kapU) ≤ n0Zeta := by nlinarith
  have c2 : 1 / π * (log kapU + log (exp 1 + 2 / π)) + 1 / π ≤
      1 / π * log (exp 1 + 2 / π) + 1 / π := by
    have : 1 / π * log kapU ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hk
    nlinarith
  have c3 : n0D1 * log (1 + 2 / (π * exp 1)) ≤ n0Zeta * log (1 + 2 / (π * exp 1)) :=
    mul_le_mul_of_nonneg_right hDZ hl2
  unfold bAdN bAzN
  have := mul_le_mul_of_nonneg_left c1 hs
  have := mul_le_mul_of_nonneg_left c2 hs2
  have := mul_le_mul_of_nonneg_left c3 hs3
  nlinarith

/-- The ζ branch dominates: `φ₀♮(u) = w4(u) ((1+u) b_B♮(u) + b_A^{ζ♮} + 𝔡_{n₀^ζ}(u))` for `u ≥ 0`. -/
theorem phi0_eq {u : ℝ} (hu : 0 ≤ u) : phi0 u = w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)) := by
  unfold phi0
  rw [max_eq_left]
  have h1 := bAdN_le_bAzN
  have h2 := dN_mono_n (show n0D1 ≤ n0Zeta by unfold n0D1 n0Zeta; norm_num) hu
  linarith

theorem w4_pos (u : ℝ) : 0 < w4 u := by
  unfold w4; have : 0 < sqrt (sqrt (1 + u ^ 2)) := by positivity
  positivity

/-- `c̄ ≤ c̄_u`. -/
theorem cbar_le : cbarU ≤ CBu := by
  have hs : (8041765 : ℝ) ≤ sqrt NstarU := by
    apply Real.le_sqrt_of_sq_le; unfold NstarU; norm_num
  have hkm : kapU - 1 / (8041765 : ℝ) ≤ kapmU := by
    unfold kapmU
    have : 1 / sqrt NstarU ≤ 1 / (8041765 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) hs
    linarith
  have hk0 : (0 : ℝ) < kapU - 1 / (8041765 : ℝ) := by unfold kapU; norm_num
  have hsq : (kapU - 1 / (8041765 : ℝ)) ^ 2 ≤ kapmU ^ 2 :=
    pow_le_pow_left₀ hk0.le hkm 2
  have hpi := pi_hi
  have hpi0 := pi_pos
  unfold cbarU
  calc 2 * π * lamU / kapmU ^ 2 ≤ 2 * π * lamU / (kapU - 1 / (8041765 : ℝ)) ^ 2 := by
        apply div_le_div_of_nonneg_left (by unfold lamU; positivity) (by positivity) hsq
    _ ≤ 2 * (314159265358979323847 / 100000000000000000000) * lamU /
          (kapU - 1 / (8041765 : ℝ)) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        unfold lamU; nlinarith
    _ ≤ CBu := by unfold lamU kapU CBu; norm_num

/-! ## The generic box lemma -/

/-- On `[u₀,u₁] ⊆ [0,∞)`: `(κλ)^{1/2} w4(u)((1+u) b_B♮(u) + b_A^{ζ♮} + 𝔡_{n₀^ζ}(u)) ≤ A0`, given rational side
conditions: `r⁴ ≤ 1+u₀²`; anchor `log a ≤ L_a`; and the final rational inequality. -/
theorem box_le {u0 u1 r a La : ℝ} (h0 : 0 ≤ u0) (hr : 0 < r) (hr4 : r ^ 4 ≤ 1 + u0 ^ 2)
    (ha : 0 < a) (hLa : log a ≤ La)
    (hfin : SKLu * ((BAZu + (1 + u1) * (SP2u * (N1u * (LKu + (La + (Eu + 1 + u1) / a - 1)) + N1u)) +
      SP2u * n0Zeta * ((La + (Eu + 1 + u1) / a - 1) - 1)) / r) ≤ A0) :
    ∀ u, u0 ≤ u → u ≤ u1 →
      sqrt (kapU * lamU) * (w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u))) ≤ A0 := by
  intro u hu0 hu1
  have hu : 0 ≤ u := h0.trans hu0
  have hpi := pi_pos
  have he := e_gt_27
  have he0 := exp_pos 1
  set ell := La + (Eu + 1 + u1) / a - 1 with hell_def
  have hx : 0 < exp 1 + 1 + u := by linarith
  -- log(e+1+u) ≤ ℓ (monotonicity, then the tangent line at the anchor)
  have hlog : log (exp 1 + 1 + u) ≤ ell := by
    have hEu := Eu_ge
    have h1 : log (exp 1 + 1 + u) ≤ log (Eu + 1 + u1) := log_le_log hx (by linarith)
    have h2 := log_le_tangent (by linarith : 0 < Eu + 1 + u1) ha
    rw [hell_def]; linarith
  have hlog1 : 1 ≤ log (exp 1 + 1 + u) := by
    have h := log_le_log he0 (by linarith : exp 1 ≤ exp 1 + 1 + u)
    rwa [log_exp] at h
  -- b_B♮ bound
  have hk0 : (0 : ℝ) < kapU := by unfold kapU; norm_num
  have hlm : log (kapU * (exp 1 + 1 + u)) = log kapU + log (exp 1 + 1 + u) :=
    log_mul hk0.ne' hx.ne'
  have hl0 : 0 ≤ log (kapU * (exp 1 + 1 + u)) := by
    apply log_nonneg; unfold kapU; nlinarith
  have hlk := LKu_ge
  have hN1 := N1u_ge
  have hin : 1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π ≤ N1u * (LKu + ell) + N1u := by
    have a1 : 1 / π * log (kapU * (exp 1 + 1 + u)) ≤ N1u * (LKu + ell) :=
      mul_le_mul hN1 (by rw [hlm]; linarith) hl0 (by unfold N1u; norm_num)
    linarith
  have hin0 : 0 ≤ 1 / π * log (kapU * (exp 1 + 1 + u)) + 1 / π := by positivity
  have hB : bBN u ≤ SP2u * (N1u * (LKu + ell) + N1u) := by
    unfold bBN; exact mul_le_mul SP2u_ge hin hin0 (by unfold SP2u; norm_num)
  have hB0 := bBN_nonneg hu
  -- 𝔡 bound
  have hn : (0 : ℝ) ≤ n0Zeta := by unfold n0Zeta; norm_num
  have hD : dN n0Zeta u ≤ SP2u * n0Zeta * (ell - 1) := by
    rw [dN_eq n0Zeta hu]
    have e0 : 0 ≤ log (exp 1 + 1 + u) - 1 := by linarith
    have e1 : log (exp 1 + 1 + u) - 1 ≤ ell - 1 := by linarith
    have s1 : sqrt (π / 2) * n0Zeta ≤ SP2u * n0Zeta := mul_le_mul_of_nonneg_right SP2u_ge hn
    have s0 : 0 ≤ SP2u * n0Zeta := by unfold SP2u n0Zeta; norm_num
    calc sqrt (π / 2) * n0Zeta * (log (exp 1 + 1 + u) - 1)
        ≤ SP2u * n0Zeta * (log (exp 1 + 1 + u) - 1) := mul_le_mul_of_nonneg_right s1 e0
      _ ≤ SP2u * n0Zeta * (ell - 1) := mul_le_mul_of_nonneg_left e1 s0
  have hD0 := dN_nonneg hn hu
  have hA := bAzN_le
  have hA0 := bAzN_nonneg
  have hnum : (1 + u) * bBN u + (bAzN + dN n0Zeta u) ≤
      BAZu + (1 + u1) * (SP2u * (N1u * (LKu + ell) + N1u)) + SP2u * n0Zeta * (ell - 1) := by
    have : (1 + u) * bBN u ≤ (1 + u1) * (SP2u * (N1u * (LKu + ell) + N1u)) :=
      mul_le_mul (by linarith) hB hB0 (by linarith)
    linarith
  have hnum0 : 0 ≤ (1 + u) * bBN u + (bAzN + dN n0Zeta u) :=
    add_nonneg (mul_nonneg (by linarith) hB0) (add_nonneg hA0 hD0)
  -- weight bound
  have hw : w4 u ≤ 1 / r := by
    unfold w4
    apply one_div_le_one_div_of_le hr
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    have : r ^ 4 = (r ^ 2) ^ 2 := by ring
    nlinarith
  have hw0 := (w4_pos u).le
  have hprod : w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)) ≤
      (BAZu + (1 + u1) * (SP2u * (N1u * (LKu + ell) + N1u)) + SP2u * n0Zeta * (ell - 1)) / r := by
    rw [div_eq_mul_one_div, mul_comm _ (1 / r)]
    exact mul_le_mul hw hnum hnum0 (by positivity)
  have hsk := SKLu_ge
  have hP0 : 0 ≤ w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)) := mul_nonneg hw0 hnum0
  calc sqrt (kapU * lamU) * (w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)))
      ≤ SKLu * ((BAZu + (1 + u1) * (SP2u * (N1u * (LKu + ell) + N1u)) + SP2u * n0Zeta * (ell - 1)) / r) :=
        mul_le_mul hsk hprod hP0 (by unfold SKLu; norm_num)
    _ ≤ A0 := hfin

/-! ## Covering lemma -/

/-- `CoverOK f M a [b₁,…,bₙ]`: `f ≤ M` on each `[a,b₁]`, `[b₁,b₂]`, … . -/
def CoverOK (f : ℝ → ℝ) (M : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | a, b :: l => (∀ u, a ≤ u → u ≤ b → f u ≤ M) ∧ CoverOK f M b l

theorem CoverOK.spec {f : ℝ → ℝ} {M : ℝ} :
    ∀ (l : List ℝ) (a b : ℝ), CoverOK f M a (b :: l) → ∀ u, a ≤ u →
      u ≤ (b :: l).getLast (List.cons_ne_nil _ _) → f u ≤ M
  | [], a, b, h, u, h1, h2 => h.1 u h1 (by simpa using h2)
  | c :: l, a, b, h, u, h1, h2 => by
      rcases le_or_gt u b with hb | hb
      · exact h.1 u h1 hb
      · exact CoverOK.spec l b c h.2 u hb.le (by simpa using h2)

/-! ## Anchors (Taylor-certified upper bounds of `log a`) -/

theorem anchor0 : log (3892737 / 1000000 : ℝ) ≤ (543645003677 / 400000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor1 : log (394033 / 100000 : ℝ) ≤ (6856322380739 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor2 : log (793773 / 200000 : ℝ) ≤ (3446200399043 / 2500000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor3 : log (1994617 / 500000 : ℝ) ≤ (2767198465043 / 2000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor4 : log (2002589 / 500000 : ℝ) ≤ (13875880239773 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor5 : log (4018459 / 1000000 : ℝ) ≤ (13908984958067 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor6 : log (4030039 / 1000000 : ℝ) ≤ (13937760533313 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor7 : log (4040549 / 1000000 : ℝ) ≤ (139638057383 / 100000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor8 : log (810077 / 200000 : ℝ) ≤ (13988119383289 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor9 : log (4059853 / 1000000 : ℝ) ≤ (7005733830309 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor10 : log (2034603 / 500000 : ℝ) ≤ (7017239472139 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor11 : log (4078673 / 1000000 : ℝ) ≤ (2811543380829 / 2000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor12 : log (4088493 / 1000000 : ℝ) ≤ (440055138281 / 312500000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor13 : log (409889 / 100000 : ℝ) ≤ (14107162053487 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor14 : log (4110191 / 1000000 : ℝ) ≤ (176683687431 / 125000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor15 : log (4122769 / 1000000 : ℝ) ≤ (7082625124953 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor16 : log (4137133 / 1000000 : ℝ) ≤ (3550007589657 / 2500000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor17 : log (4154031 / 1000000 : ℝ) ≤ (1780098985141 / 1250000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor18 : log (52181 / 12500 : ℝ) ≤ (14289897996477 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor19 : log (4200139 / 1000000 : ℝ) ≤ (14351176199799 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor20 : log (1058417 / 250000 : ℝ) ≤ (144306875679 / 100000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor21 : log (1069909 / 250000 : ℝ) ≤ (7269339796241 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor22 : log (1086609 / 250000 : ℝ) ≤ (7346780994689 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor23 : log (4450747 / 1000000 : ℝ) ≤ (14930719472591 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor24 : log (578613 / 125000 : ℝ) ≤ (7661600615069 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 15 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor25 : log (4968289 / 1000000 : ℝ) ≤ (16030755152421 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 15 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor26 : log (5696609 / 1000000 : ℝ) ≤ (8699355427647 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 2 15 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor27 : log (1849181 / 250000 : ℝ) ≤ (10005185997429 / 5000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 3 14 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor28 : log (5598383 / 500000 : ℝ) ≤ (24156249866049 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 3 15 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor29 : log (4496737 / 250000 : ℝ) ≤ (577929276753 / 200000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 3 16 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

theorem anchor30 : log (13398943 / 500000 : ℝ) ≤ (32883230038087 / 10000000000000 : ℝ) := by
  apply log_le_of_le_expLo (by norm_num) (by norm_num) 4 15 (by norm_num)
  simp only [expLo, Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

/-! ## Boxes -/

/-- The ζ-branch function bounded by the boxes. -/
noncomputable def gZ (u : ℝ) : ℝ := sqrt (kapU * lamU) * (w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)))

theorem box0 : ∀ u, (0 : ℝ) ≤ u → u ≤ (874259471 / 5000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (0 : ℝ)) (u1 := (874259471 / 5000000000 : ℝ)) (r := (1 : ℝ))
    (a := (3892737 / 1000000 : ℝ)) (La := (543645003677 / 400000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor0 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box1 : ∀ u, (874259471 / 5000000000 : ℝ) ≤ u → u ≤ (2220484953 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (874259471 / 5000000000 : ℝ)) (u1 := (2220484953 / 10000000000 : ℝ)) (r := (201511439394207 / 200000000000000 : ℝ))
    (a := (394033 / 100000 : ℝ)) (La := (6856322380739 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor1 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box2 : ∀ u, (2220484953 / 10000000000 : ℝ) ≤ u → u ≤ (2505834609 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (2220484953 / 10000000000 : ℝ)) (u1 := (2505834609 / 10000000000 : ℝ)) (r := (1012104814713269 / 1000000000000000 : ℝ))
    (a := (793773 / 200000 : ℝ)) (La := (3446200399043 / 2500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor2 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box3 : ∀ u, (2505834609 / 10000000000 : ℝ) ≤ u → u ≤ (541905403 / 2000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (2505834609 / 10000000000 : ℝ)) (u1 := (541905403 / 2000000000 : ℝ)) (r := (507670678652683 / 500000000000000 : ℝ))
    (a := (1994617 / 500000 : ℝ)) (La := (2767198465043 / 2000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor3 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box4 : ∀ u, (541905403 / 2000000000 : ℝ) ≤ u → u ≤ (2868964653 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (541905403 / 2000000000 : ℝ)) (u1 := (2868964653 / 10000000000 : ℝ)) (r := (1017869150573367 / 1000000000000000 : ℝ))
    (a := (2002589 / 500000 : ℝ)) (La := (13875880239773 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor4 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box5 : ∀ u, (2868964653 / 10000000000 : ℝ) ≤ u → u ≤ (3001777307 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (2868964653 / 10000000000 : ℝ)) (u1 := (3001777307 / 10000000000 : ℝ)) (r := (1019971121730107 / 1000000000000000 : ℝ))
    (a := (4018459 / 1000000 : ℝ)) (La := (13908984958067 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor5 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box6 : ∀ u, (3001777307 / 10000000000 : ℝ) ≤ u → u ≤ (31177077 / 100000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (3001777307 / 10000000000 : ℝ)) (u1 := (31177077 / 100000000 : ℝ)) (r := (40872127134469 / 40000000000000 : ℝ))
    (a := (4030039 / 1000000 : ℝ)) (La := (13937760533313 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor6 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box7 : ∀ u, (31177077 / 100000000 : ℝ) ≤ u → u ≤ (12891153 / 40000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (31177077 / 100000000 : ℝ)) (u1 := (12891153 / 40000000 : ℝ)) (r := (511730796799201 / 500000000000000 : ℝ))
    (a := (4040549 / 1000000 : ℝ)) (La := (139638057383 / 100000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor7 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box8 : ∀ u, (12891153 / 40000000 : ℝ) ≤ u → u ≤ (166056479 / 500000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (12891153 / 40000000 : ℝ)) (u1 := (166056479 / 500000000 : ℝ)) (r := (64063236343689 / 62500000000000 : ℝ))
    (a := (810077 / 200000 : ℝ)) (La := (13988119383289 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor8 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box9 : ∀ u, (166056479 / 500000000 : ℝ) ≤ u → u ≤ (853950611 / 2500000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (166056479 / 500000000 : ℝ)) (u1 := (853950611 / 2500000000 : ℝ)) (r := (1026502446590797 / 1000000000000000 : ℝ))
    (a := (4059853 / 1000000 : ℝ)) (La := (7005733830309 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor9 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box10 : ∀ u, (853950611 / 2500000000 : ℝ) ≤ u → u ≤ (87733247 / 250000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (853950611 / 2500000000 : ℝ)) (u1 := (87733247 / 250000000 : ℝ)) (r := (1027973452106381 / 1000000000000000 : ℝ))
    (a := (2034603 / 500000 : ℝ)) (La := (7017239472139 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor10 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box11 : ∀ u, (87733247 / 250000000 : ℝ) ≤ u → u ≤ (1802000873 / 5000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (87733247 / 250000000 : ℝ)) (u1 := (1802000873 / 5000000000 : ℝ)) (r := (514730410958977 / 500000000000000 : ℝ))
    (a := (4078673 / 1000000 : ℝ)) (La := (2811543380829 / 2000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor11 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box12 : ∀ u, (1802000873 / 5000000000 : ℝ) ≤ u → u ≤ (3702113057 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (1802000873 / 5000000000 : ℝ)) (u1 := (3702113057 / 10000000000 : ℝ)) (r := (515500250741793 / 500000000000000 : ℝ))
    (a := (4088493 / 1000000 : ℝ)) (La := (440055138281 / 312500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor12 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box13 : ∀ u, (3702113057 / 10000000000 : ℝ) ≤ u → u ≤ (761237077 / 2000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (3702113057 / 10000000000 : ℝ)) (u1 := (761237077 / 2000000000 : ℝ)) (r := (516315909186003 / 500000000000000 : ℝ))
    (a := (409889 / 100000 : ℝ)) (La := (14107162053487 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor13 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box14 : ∀ u, (761237077 / 2000000000 : ℝ) ≤ u → u ≤ (1959609053 / 5000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (761237077 / 2000000000 : ℝ)) (u1 := (1959609053 / 5000000000 : ℝ)) (r := (1034401373602161 / 1000000000000000 : ℝ))
    (a := (4110191 / 1000000 : ℝ)) (La := (176683687431 / 125000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor14 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box15 : ∀ u, (1959609053 / 5000000000 : ℝ) ≤ u → u ≤ (1011255503 / 2500000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (1959609053 / 5000000000 : ℝ)) (u1 := (1011255503 / 2500000000 : ℝ)) (r := (129546021389411 / 125000000000000 : ℝ))
    (a := (4122769 / 1000000 : ℝ)) (La := (7082625124953 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor15 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box16 : ∀ u, (1011255503 / 2500000000 : ℝ) ≤ u → u ≤ (1047178121 / 2500000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (1011255503 / 2500000000 : ℝ)) (u1 := (1047178121 / 2500000000 : ℝ)) (r := (207722231497929 / 200000000000000 : ℝ))
    (a := (4137133 / 1000000 : ℝ)) (La := (3550007589657 / 2500000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor16 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box17 : ∀ u, (1047178121 / 2500000000 : ℝ) ≤ u → u ≤ (2178747239 / 5000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (1047178121 / 2500000000 : ℝ)) (u1 := (2178747239 / 5000000000 : ℝ)) (r := (260310290713309 / 250000000000000 : ℝ))
    (a := (4154031 / 1000000 : ℝ)) (La := (1780098985141 / 1250000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor17 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box18 : ∀ u, (2178747239 / 5000000000 : ℝ) ≤ u → u ≤ (1140496659 / 2500000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (2178747239 / 5000000000 : ℝ)) (u1 := (1140496659 / 2500000000 : ℝ)) (r := (1044420939794887 / 1000000000000000 : ℝ))
    (a := (52181 / 12500 : ℝ)) (La := (14289897996477 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor18 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box19 : ∀ u, (1140496659 / 2500000000 : ℝ) ≤ u → u ≤ (301161133 / 625000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (1140496659 / 2500000000 : ℝ)) (u1 := (301161133 / 625000000 : ℝ)) (r := (13105007738227 / 12500000000000 : ℝ))
    (a := (4200139 / 1000000 : ℝ)) (La := (14351176199799 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor19 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box20 : ∀ u, (301161133 / 625000000 : ℝ) ≤ u → u ≤ (5153865773 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (301161133 / 625000000 : ℝ)) (u1 := (5153865773 / 10000000000 : ℝ)) (r := (52679198142313 / 50000000000000 : ℝ))
    (a := (1058417 / 250000 : ℝ)) (La := (144306875679 / 100000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor20 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box21 : ∀ u, (5153865773 / 10000000000 : ℝ) ≤ u → u ≤ (701693211 / 1250000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (5153865773 / 10000000000 : ℝ)) (u1 := (701693211 / 1250000000 : ℝ)) (r := (1060659820648439 / 1000000000000000 : ℝ))
    (a := (1069909 / 250000 : ℝ)) (La := (7269339796241 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor21 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box22 : ∀ u, (701693211 / 1250000000 : ℝ) ≤ u → u ≤ (1570386491 / 2500000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (701693211 / 1250000000 : ℝ)) (u1 := (1570386491 / 2500000000 : ℝ)) (r := (535440556561541 / 500000000000000 : ℝ))
    (a := (1086609 / 250000 : ℝ)) (La := (7346780994689 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor22 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box23 : ∀ u, (1570386491 / 2500000000 : ℝ) ≤ u → u ≤ (45779133 / 62500000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (1570386491 / 2500000000 : ℝ)) (u1 := (45779133 / 62500000 : ℝ)) (r := (271675657280893 / 250000000000000 : ℝ))
    (a := (4450747 / 1000000 : ℝ)) (La := (14930719472591 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor23 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box24 : ∀ u, (45779133 / 62500000 : ℝ) ≤ u → u ≤ (9106230669 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (45779133 / 62500000 : ℝ)) (u1 := (9106230669 / 10000000000 : ℝ)) (r := (278338715199131 / 250000000000000 : ℝ))
    (a := (578613 / 125000 : ℝ)) (La := (7661600615069 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor24 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box25 : ∀ u, (9106230669 / 10000000000 : ℝ) ≤ u → u ≤ (312503293 / 250000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (9106230669 / 10000000000 : ℝ)) (u1 := (312503293 / 250000000 : ℝ)) (r := (116296685732667 / 100000000000000 : ℝ))
    (a := (4968289 / 1000000 : ℝ)) (La := (16030755152421 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor25 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box26 : ∀ u, (312503293 / 250000000 : ℝ) ≤ u → u ≤ (9891637297 / 5000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (312503293 / 250000000 : ℝ)) (u1 := (9891637297 / 5000000000 : ℝ)) (r := (632611915984697 / 500000000000000 : ℝ))
    (a := (5696609 / 1000000 : ℝ)) (La := (8699355427647 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor26 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box27 : ∀ u, (9891637297 / 5000000000 : ℝ) ≤ u → u ≤ (18392211583 / 5000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (9891637297 / 5000000000 : ℝ)) (u1 := (18392211583 / 5000000000 : ℝ)) (r := (93053761700573 / 62500000000000 : ℝ))
    (a := (1849181 / 250000 : ℝ)) (La := (10005185997429 / 5000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor27 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box28 : ∀ u, (18392211583 / 5000000000 : ℝ) ≤ u → u ≤ (74784853263 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (18392211583 / 5000000000 : ℝ)) (u1 := (74784853263 / 10000000000 : ℝ)) (r := (1952420736048037 / 1000000000000000 : ℝ))
    (a := (5598383 / 500000 : ℝ)) (La := (24156249866049 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor28 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box29 : ∀ u, (74784853263 / 10000000000 : ℝ) ≤ u → u ≤ (17835833563 / 1250000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (74784853263 / 10000000000 : ℝ)) (u1 := (17835833563 / 1250000000 : ℝ)) (r := (1373412498683887 / 500000000000000 : ℝ))
    (a := (4496737 / 250000 : ℝ)) (La := (577929276753 / 200000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor29 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box30 : ∀ u, (17835833563 / 1250000000 : ℝ) ≤ u → u ≤ (230796050091 / 10000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (17835833563 / 1250000000 : ℝ)) (u1 := (230796050091 / 10000000000 : ℝ)) (r := (3782018739113823 / 1000000000000000 : ℝ))
    (a := (13398943 / 500000 : ℝ)) (La := (32883230038087 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor30 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem box31 : ∀ u, (230796050091 / 10000000000 : ℝ) ≤ u → u ≤ (2943963208083 / 125000000000 : ℝ) → gZ u ≤ A0 := by
  intro u h1 h2
  refine box_le (u0 := (230796050091 / 10000000000 : ℝ)) (u1 := (2943963208083 / 125000000000 : ℝ)) (r := (1201594227469413 / 250000000000000 : ℝ))
    (a := (5598383 / 500000 : ℝ)) (La := (24156249866049 / 10000000000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    anchor28 ?_ u h1 h2
  unfold SKLu BAZu SP2u N1u LKu Eu n0Zeta A0; norm_num

theorem cover_all : CoverOK gZ A0 0 [(874259471 / 5000000000 : ℝ), (2220484953 / 10000000000 : ℝ), (2505834609 / 10000000000 : ℝ), (541905403 / 2000000000 : ℝ), (2868964653 / 10000000000 : ℝ), (3001777307 / 10000000000 : ℝ), (31177077 / 100000000 : ℝ), (12891153 / 40000000 : ℝ), (166056479 / 500000000 : ℝ), (853950611 / 2500000000 : ℝ), (87733247 / 250000000 : ℝ), (1802000873 / 5000000000 : ℝ), (3702113057 / 10000000000 : ℝ), (761237077 / 2000000000 : ℝ), (1959609053 / 5000000000 : ℝ), (1011255503 / 2500000000 : ℝ), (1047178121 / 2500000000 : ℝ), (2178747239 / 5000000000 : ℝ), (1140496659 / 2500000000 : ℝ), (301161133 / 625000000 : ℝ), (5153865773 / 10000000000 : ℝ), (701693211 / 1250000000 : ℝ), (1570386491 / 2500000000 : ℝ), (45779133 / 62500000 : ℝ), (9106230669 / 10000000000 : ℝ), (312503293 / 250000000 : ℝ), (9891637297 / 5000000000 : ℝ), (18392211583 / 5000000000 : ℝ), (74784853263 / 10000000000 : ℝ), (17835833563 / 1250000000 : ℝ), (230796050091 / 10000000000 : ℝ), (2943963208083 / 125000000000 : ℝ)] := by
  simp only [CoverOK]
  exact ⟨box0, box1, box2, box3, box4, box5, box6, box7, box8, box9, box10, box11, box12, box13, box14, box15, box16, box17, box18, box19, box20, box21, box22, box23, box24, box25, box26, box27, box28, box29, box30, box31, trivial⟩

theorem gZ_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ CBu) : gZ u ≤ A0 :=
  CoverOK.spec [(2220484953 / 10000000000 : ℝ), (2505834609 / 10000000000 : ℝ), (541905403 / 2000000000 : ℝ), (2868964653 / 10000000000 : ℝ), (3001777307 / 10000000000 : ℝ), (31177077 / 100000000 : ℝ), (12891153 / 40000000 : ℝ), (166056479 / 500000000 : ℝ), (853950611 / 2500000000 : ℝ), (87733247 / 250000000 : ℝ), (1802000873 / 5000000000 : ℝ), (3702113057 / 10000000000 : ℝ), (761237077 / 2000000000 : ℝ), (1959609053 / 5000000000 : ℝ), (1011255503 / 2500000000 : ℝ), (1047178121 / 2500000000 : ℝ), (2178747239 / 5000000000 : ℝ), (1140496659 / 2500000000 : ℝ), (301161133 / 625000000 : ℝ), (5153865773 / 10000000000 : ℝ), (701693211 / 1250000000 : ℝ), (1570386491 / 2500000000 : ℝ), (45779133 / 62500000 : ℝ), (9106230669 / 10000000000 : ℝ), (312503293 / 250000000 : ℝ), (9891637297 / 5000000000 : ℝ), (18392211583 / 5000000000 : ℝ), (74784853263 / 10000000000 : ℝ), (17835833563 / 1250000000 : ℝ), (230796050091 / 10000000000 : ℝ), (2943963208083 / 125000000000 : ℝ)] 0 (874259471 / 5000000000 : ℝ)
    cover_all u h0 (le_of_le_of_eq h1 (by unfold CBu; rfl))

/-! ## N26♮: `a₀♮ ≤ A0` -/

/-- Segment entry: `(κλ)^{1/2} φ₀♮(u)⁺ ≤ A0` for `0 ≤ u ≤ c̄`. -/
theorem a0_segment_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ cbarU) :
    sqrt (kapU * lamU) * max 0 (phi0 u) ≤ A0 := by
  have hc := cbar_le
  rw [phi0_eq h0]
  have hP0 : 0 ≤ w4 u * ((1 + u) * bBN u + (bAzN + dN n0Zeta u)) := by
    have h0' := bAzN_nonneg; have h1' := bBN_nonneg h0; have h2' := (w4_pos u).le
    have h3' := dN_nonneg (show (0 : ℝ) ≤ n0Zeta by unfold n0Zeta; norm_num) h0
    exact mul_nonneg h2' (add_nonneg (mul_nonneg (by linarith) h1') (add_nonneg h0' h3'))
  rw [max_eq_right hP0]
  exact gZ_le h0 (h1.trans hc)

/-- Curve entry: `(κλ)^{1/2} a₀^{♮,curve} ≤ A0` (`a₀^{♮,curve} = φ₀♮(c̄)` here, since `b_B♮(c̄) ≥ 0` and the
ζ branch dominates). -/
theorem a0_curve_le : sqrt (kapU * lamU) * curve0 ≤ A0 := by
  have hc0 : 0 ≤ cbarU := by unfold cbarU lamU; have := pi_pos; positivity
  have hB0 := bBN_nonneg hc0
  have hA0 := bAzN_nonneg
  have hd := dN_mono_n (show n0D1 ≤ n0Zeta by unfold n0D1 n0Zeta; norm_num) hc0
  have hm : (1 + cbarU) * max 0 (bBN cbarU) +
      max (bAzN + dN n0Zeta cbarU) (max 0 bAdN + dN n0D1 cbarU) =
      (1 + cbarU) * bBN cbarU + (bAzN + dN n0Zeta cbarU) := by
    rw [max_eq_right hB0]
    congr 1
    apply max_eq_left
    have h1 : max 0 bAdN ≤ bAzN := max_le hA0 bAdN_le_bAzN
    linarith
  unfold curve0
  rw [hm]
  exact gZ_le hc0 cbar_le

end Goldbach.Cert.Box
