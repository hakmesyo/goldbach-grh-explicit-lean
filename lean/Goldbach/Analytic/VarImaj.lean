/-
Faz 5 M7d (Z4). Appendix A, Lemma `lem:sharpmaj`, second inequality: `I ≤ N L 𝔦^♯(N)` (`Imaj`).

* `epsA1_eq_eA1N`: with the default `t₀ = x^{3/2}` (s8, after the proof of Lemma `lem:P4a`), `ε_{A1} = ε_{A1}^♯(N)` exactly
  (`eA1N Ifin N`; `2t₀/(e x) F⁺(x/2) = (4/e)x^{−1/2} + 2√2𝗓₀/e + (2𝖽₀/e)x^{1/2}`, `2 log(1/t₀) = 3(L + log(λ/2))`,
  `x^{−1/2} = (λN/2)^{1/2}`).
* `epsI_le_eIN`: `ε_I ≤ ε_I^♯(N)` (`eIN Ifin N`), by the steps of the proof of Lemma `lem:sharpmaj`: `Q > κ₋√N`
  (`λN/(8Q) ≤ λ√N/(8κ₋)`, `λN Q^{−1/2} ≤ λκ₋^{−1/2}N^{3/4}`), `log Q ≤ L_κ`, `Q ≤ κ√N`, `arsinh U^c ≤ 𝒜^♯`,
  `log(e+1+U^c) ≤ ℰ^♯`, `log(1+U^c) ≤ 𝒫^♯`, `ν + π/Q ≤ w_*N^{−1/2}`, `ℛ_1 = R1`, `𝒥_1(arctan U^c) ≤ 𝒥^♯(log 3 + c_{L11}, 𝒫^♯)`
  (Lemma `lem:A8`(1)), `Θ⁺_Q ≤ Θ^♯`, `c_{8b} ≤ c8bP(10⁴)`, `c_{1/2} ≤ chalfP(10⁴)`.
* `i0fun_le_i0`: `i₀ (true c_{8b}) ≤ i₀ (c8bP(10⁴)) = Cert.Sharp.i0`.
* `Imaj_of_A1bound`: `A1bound → Imaj`, with `i₀ ≤ max(0, i₀)` and `𝔦^♯NL = (λ/4)NL + i₀⁺N + ε_I^♯` (`L ≠ 0`).
-/
import Goldbach.Analytic.VarP4a45

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Analytic Goldbach.Elementary

/-- **`ε_{A1}` at `t₀ = x^{3/2}`** is the certificate's `ε_{A1}^♯(N)` (`N ≥ N_*`). -/
theorem epsA1_eq_eA1N {N : ℝ} (hN : Nst ≤ N) :
    epsA1 N (xA N ^ (3 / 2 : ℝ)) = Goldbach.Cert.Estar.eA1N Goldbach.Cert.Estar.Ifin N := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hN0 := N_pos hN
  have hl := lam_pos
  set x := xA N with hxdef
  have hx : 0 < x := by rw [hxdef]; unfold xA; positivity
  set s := √x with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx.le
  have ht : x ^ (3 / 2 : ℝ) = x * s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hxm : x ^ (-(1 / 2 : ℝ)) = s⁻¹ := by rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  have hx2m : (x / 2) ^ (-(1 / 2 : ℝ)) = √2 * s⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div' x (by norm_num : (0 : ℝ) ≤ 2),
      inv_div, div_eq_mul_inv]
  have hinv : lam * N / 2 = x⁻¹ := by rw [hxdef]; unfold xA; field_simp
  have hA : √(lam * N / 2) = s⁻¹ := by rw [hinv, Real.sqrt_inv]
  have hB : √(2 / (lam * N)) = s := rfl
  have hL : Goldbach.Cert.Estar.flB2 (Real.log N) = -2 * Real.log s := by
    unfold Goldbach.Cert.Estar.flB2
    rw [add_comm, ← Real.log_mul (by positivity) hN0.ne', show lam / 2 * N = lam * N / 2 by ring, hinv,
      Real.log_inv, ← hs2, Real.log_pow]
    push_cast; ring
  have hlt : Real.log (1 / (x * s)) = -3 * Real.log s := by
    rw [← hs2, show 1 / (s ^ 2 * s) = (s ^ 3)⁻¹ by ring, Real.log_inv, Real.log_pow]
    push_cast; ring
  unfold epsA1 Fplus Goldbach.Cert.Estar.eA1N
  rw [← hxdef, ht, hxm, hx2m, hA, hB, hlt, hL]
  rw [← hs2]
  have he := Real.exp_pos 1
  field_simp
  ring

/-- A product of four nonnegative factors is monotone in each factor. -/
lemma mul4_le {a b c d a' b' c' d' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b) (hbb : b ≤ b')
    (hc : 0 ≤ c) (hcc : c ≤ c') (hd : 0 ≤ d) (hdd : d ≤ d') : a * b * c * d ≤ a' * b' * c' * d' := by
  have ha' : 0 ≤ a' := ha.trans haa
  have hb' : 0 ≤ b' := hb.trans hbb
  have hc' : 0 ≤ c' := hc.trans hcc
  exact mul_le_mul (mul_le_mul (mul_le_mul haa hbb hb ha') hcc hc (mul_nonneg ha' hb')) hdd hd
    (mul_nonneg (mul_nonneg ha' hb') hc')

/-- `ℛ_1 = 𝖿₁ + 𝗓₀ + 𝒥₁(0)` is the certificate's `R1 Ifin`. -/
lemma Rcal_one_eq_R1 : Rcal 1 = R1 Goldbach.Cert.Estar.Ifin := by
  have hZ : Zhat 1 0 = Cert.Box.z0 := by
    have h3 : ¬ (3 : ℝ) ≤ 1 := by norm_num
    unfold Zhat Zplusq
    simp only [h3, ↓reduceIte]
    rw [ZplusZeta_zero_eq_z0]
    exact max_eq_left Cert.Sharp.z0_nonneg
  unfold Rcal R1
  rw [hZ, Jcal_one_zero_Ifin]
  rfl

/-- The facts of the proof of Lemma `lem:sharpmaj` used below (`N ≥ N_*`). -/
lemma sharp_facts {N : ℝ} (hN : Nst ≤ N) :
    Real.arsinh (Ucore N) ≤ Goldbach.Cert.Estar.fAsh (Real.log N) ∧
    Real.log (Real.exp 1 + 1 + Ucore N) ≤ Goldbach.Cert.Estar.fEsh (Real.log N) ∧
    Real.log (1 + Ucore N) ≤ Goldbach.Cert.Estar.fPsh (Real.log N) ∧
    √(nu N + Real.pi / (Qn N : ℝ)) ≤ √w / Goldbach.Cert.Estar.xq N := by
  have hN0 := N_pos hN
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hpi := Real.pi_pos
  have hkm := kapm_pos
  have hl := lam_pos
  have he := Real.exp_pos 1
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hU := Ucore_pos hN
  obtain ⟨hUle, h1N⟩ := Ucore_le hN
  have hQl := S3_lower hN
  have hQ0 : (0 : ℝ) < Qn N := lt_trans (by positivity) hQl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (arsinh_le_log hU.le).trans ?_
    unfold Goldbach.Cert.Estar.fAsh
    refine log_le_half_add hN0 (by unfold iNs sqN; positivity) (by linarith) ?_
    have : √N * (2 * Real.pi * lam / kapm + iNs) = 2 * (√N * (Real.pi * lam / kapm)) + √N * iNs := by ring
    rw [this]; linarith
  · unfold Goldbach.Cert.Estar.fEsh
    refine log_le_half_add hN0 (by unfold iNs sqN; positivity) (by positivity) ?_
    have h2 : Real.exp 1 + 1 ≤ (Real.exp 1 + 1) * (√N * iNs) := by nlinarith
    have : √N * (Real.pi * lam / kapm + (Real.exp 1 + 1) * iNs) =
        √N * (Real.pi * lam / kapm) + (Real.exp 1 + 1) * (√N * iNs) := by ring
    rw [this]; linarith
  · unfold Goldbach.Cert.Estar.fPsh
    refine log_le_half_add hN0 (by unfold iNs sqN; positivity) (by linarith) ?_
    have : √N * (Real.pi * lam / kapm + iNs) = √N * (Real.pi * lam / kapm) + √N * iNs := by ring
    rw [this]; linarith
  · have hsN : 0 < sqN := by unfold sqN Nst; positivity
    have hsle : sqN ≤ √N := Real.sqrt_le_sqrt hN
    have hxq : Goldbach.Cert.Estar.xq N = √(√N) := rfl
    rw [hxq, ← Real.sqrt_div' w hs.le]
    refine Real.sqrt_le_sqrt ?_
    unfold w nu
    have hNs : √N * √N = N := Real.mul_self_sqrt hN0.le
    have h1 : 1 / (lam * N) ≤ 1 / (lam * sqN) / √N := by
      rw [div_div]
      apply one_div_le_one_div_of_le (mul_pos (mul_pos hl hsN) hs)
      calc lam * sqN * √N ≤ lam * √N * √N :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsle hl.le) hs.le
        _ = lam * N := by rw [mul_assoc, hNs]
    have h2 : Real.pi / (Qn N : ℝ) ≤ Real.pi / kapm / √N := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hpi.le (by positivity) hQl.le
    rw [add_div]
    linarith

/-- **Lemma `lem:sharpmaj`**: `𝔥_1(N) ≤ 𝔥_1^♯(N)` (`h1shN Ifin N`; `N ≥ N_*`). -/
theorem h1fun_le_h1shN {N : ℝ} (hN : Nst ≤ N) : h1fun N ≤ Goldbach.Cert.Estar.h1shN Goldbach.Cert.Estar.Ifin N := by
  have hU := Ucore_pos hN
  obtain ⟨-, -, hP, hw⟩ := sharp_facts hN
  have haJ : 0 ≤ aJ := by
    unfold Cert.Sharp.aJ Cert.Sharp.log3
    have := cL11_nonneg
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    linarith
  have hJ1 := A8_1_cL11 (q := 1) le_rfl hU.le
  rw [Real.log_one, zero_add] at hJ1
  have hJ2 : Jsh aJ (Real.log (1 + Ucore N)) ≤ Jsh aJ (Goldbach.Cert.Estar.fPsh (Real.log N)) :=
    Jsh_mono haJ le_rfl (Real.log_nonneg (by linarith)) hP
  have hJ0 : 0 ≤ Jcal (1 : ℝ) cL11 (Real.arctan (Ucore N)) := by
    have := Jcal_nonneg (q := 1) cL11_nonneg (Real.arctan (Ucore N))
    simpa using this
  have hJ : √(nu N + Real.pi / (Qn N : ℝ)) * Jcal 1 cL11 (Real.arctan (Ucore N)) ≤
      √w / Goldbach.Cert.Estar.xq N * Jsh aJ (Goldbach.Cert.Estar.fPsh (Real.log N)) :=
    mul_le_mul hw (hJ1.trans hJ2) hJ0 (by unfold Goldbach.Cert.Estar.xq; positivity)
  unfold h1fun Goldbach.Cert.Estar.h1shN
  rw [Rcal_one_eq_R1]
  linarith

/-- `log Q ≤ L_κ`, `0 ≤ log Q`, `ℓ_λ = fll`, `Θ⁺_Q ≤ Θ^♯` (`N ≥ N_*`). -/
lemma ThetaQ_le_fTh {N : ℝ} (hN : Nst ≤ N) : ThetaQ N ≤ Goldbach.Cert.Estar.fTh (Real.log N) := by
  have hQ := S2 hN
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN (q := Qn N) (by omega) le_rfl
  have hell := ell_eq hN
  have he := ell_pos hN
  have hc := cTheta_nonneg
  have h2 := log2_pos
  unfold ThetaQ Goldbach.Cert.Estar.fTh
  rw [← hell]
  have e2 : Real.log 2 = Sharp.log2 := rfl
  rw [e2]
  have h3 : Real.log (Qn N : ℝ) / Sharp.log2 * ell N ≤ Goldbach.Cert.Estar.fLk (Real.log N) / Sharp.log2 * ell N :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlL h2.le) he.le
  have h4 := mul_le_mul_of_nonneg_left hlL hc
  have e : Goldbach.Cert.Estar.fLk (Real.log N) / Sharp.log2 * ell N =
      Goldbach.Cert.Estar.fLk (Real.log N) * ell N / Sharp.log2 := by ring
  linarith

/-- **Lemma `lem:sharpmaj`**: `𝒳_Z⁺ ≤ 𝒳_Z^♯(N)` (`N ≥ N_*`). -/
theorem XZplus_le_XZN {N : ℝ} (hN : Nst ≤ N) : XZplus N ≤ Goldbach.Cert.Estar.XZN Goldbach.Cert.Estar.Ifin N := by
  have hN0 := N_pos hN
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hpi := Real.pi_pos
  have hkm := kapm_pos
  have hl := lam_pos
  have he := Real.exp_pos 1
  have hU := Ucore_pos hN
  have hQl := S3_lower hN
  have hQ0 : (0 : ℝ) < Qn N := lt_trans (by positivity) hQl
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN (q := Qn N) (by omega) le_rfl
  obtain ⟨-, hE, -, -⟩ := sharp_facts hN
  have hc := c8b_le_cert
  have hc1 := one_le_c8b
  have hh := chalf_le_cert
  have hh1 := one_le_chalf
  have ha := a1z_nonneg
  have hn1 : 0 ≤ n1 := by unfold Cert.Sharp.n1; positivity
  have hn0z : (0 : ℝ) ≤ Cert.Box.n0Zeta := by unfold Cert.Box.n0Zeta; norm_num
  -- first term
  have hT1 : 3 * a1n Cert.Box.n0Zeta * c8b / Real.pi * √(lam * N) * (1 + Real.log (Qn N : ℝ)) ≤
      3 * a1z Goldbach.Cert.Estar.Ifin * Cert.c8bP 10000 / Real.pi * √(lam * N) *
        (1 + Goldbach.Cert.Estar.fLk (Real.log N)) := by
    have e : a1z Goldbach.Cert.Estar.Ifin = a1n Cert.Box.n0Zeta := rfl
    rw [e]
    refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (by linarith) (by linarith)
      (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha) (by linarith)) hpi.le)
        (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hpi.le
  -- second term
  set xq := Goldbach.Cert.Estar.xq N with hxqdef
  have hxq0 : 0 < xq := by rw [hxqdef]; unfold Goldbach.Cert.Estar.xq; positivity
  have hxq4 : xq ^ 4 = N := by
    rw [hxqdef]; unfold Goldbach.Cert.Estar.xq
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hN0.le]
  have hsQ : √kapm * xq ≤ √(Qn N : ℝ) := by
    rw [hxqdef]; unfold Goldbach.Cert.Estar.xq
    rw [← Real.sqrt_mul hkm.le]; exact Real.sqrt_le_sqrt hQl.le
  have hsk : 0 < √kapm := Real.sqrt_pos.2 hkm
  have hdiv : lam * N / √(Qn N : ℝ) ≤ lam / √kapm * xq ^ 3 := by
    calc lam * N / √(Qn N : ℝ) ≤ lam * N / (√kapm * xq) :=
          div_le_div_of_nonneg_left hlamp.le (by positivity) hsQ
      _ = lam / √kapm * xq ^ 3 := by rw [← hxq4]; field_simp
  have hl1 : l1fun (Ucore N) ≤ n1 * Goldbach.Cert.Estar.fEsh (Real.log N) + n1 +
      Goldbach.Cert.Estar.Ifin.n0z / Real.exp 1 := by
    have e : Goldbach.Cert.Estar.Ifin.n0z = Cert.Box.n0Zeta := rfl
    rw [e]; unfold l1fun
    have := mul_le_mul_of_nonneg_left hE hn1
    linarith
  have hl10 := l1fun_nonneg hU.le
  have hT2 : 2 * chalf * (lam * N) / √(Qn N : ℝ) * l1fun (Ucore N) ≤
      2 * Cert.chalfP 10000 * lam / √kapm * xq ^ 3 *
        (n1 * Goldbach.Cert.Estar.fEsh (Real.log N) + n1 + Goldbach.Cert.Estar.Ifin.n0z / Real.exp 1) := by
    have e1 : 2 * chalf * (lam * N) / √(Qn N : ℝ) * l1fun (Ucore N) =
        2 * chalf * (lam * N / √(Qn N : ℝ)) * l1fun (Ucore N) := by ring
    have e2 : 2 * Cert.chalfP 10000 * lam / √kapm * xq ^ 3 *
        (n1 * Goldbach.Cert.Estar.fEsh (Real.log N) + n1 + Goldbach.Cert.Estar.Ifin.n0z / Real.exp 1) =
        2 * Cert.chalfP 10000 * (lam / √kapm * xq ^ 3) *
          (n1 * Goldbach.Cert.Estar.fEsh (Real.log N) + n1 + Goldbach.Cert.Estar.Ifin.n0z / Real.exp 1) := by ring
    rw [e1, e2]
    have hq0 : 0 ≤ lam * N / √(Qn N : ℝ) := by positivity
    exact mul_le_mul (mul_le_mul (by linarith) hdiv hq0 (by linarith)) hl1 hl10
      (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity))
  unfold XZplus Goldbach.Cert.Estar.XZN
  rw [← hxqdef]
  linarith

/-- **Lemma `lem:sharpmaj`**: `𝒳_h⁺ ≤ 𝒳_h^♯(N)` (`N ≥ N_*`). -/
theorem Xhplus_le_XhN {N : ℝ} (hN : Nst ≤ N) : Xhplus N ≤ Goldbach.Cert.Estar.XhN Goldbach.Cert.Estar.Ifin N := by
  have hQ := S2 hN
  have hpi := Real.pi_pos
  have hU := Ucore_pos hN
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN (q := Qn N) (by omega) le_rfl
  obtain ⟨hA, -, -, -⟩ := sharp_facts hN
  have hc := c8b_le_cert
  have hc1 := one_le_c8b
  have hT := ThetaQ_le_fTh hN
  have hT0 := ThetaQ_nonneg hN
  have hh := h1fun_le_h1shN hN
  have hh0 := h1fun_nonneg N
  unfold Xhplus Goldbach.Cert.Estar.XhN
  have e : Real.log (Qn N : ℝ) / Real.log 2 * ell N + cTheta * Real.log (Qn N : ℝ) = ThetaQ N := rfl
  rw [e]
  exact mul4_le (by positivity) (div_le_div_of_nonneg_right hc hpi.le) (Real.arsinh_nonneg_iff.2 hU.le) hA
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Lemma `lem:sharpmaj`**: `𝒳_Θ⁺ ≤ 𝒳_Θ^♯(N)` (`N ≥ N_*`). -/
theorem XThplus_le_XTN {N : ℝ} (hN : Nst ≤ N) : XThplus N ≤ Goldbach.Cert.Estar.XTN N := by
  have hQ := S2 hN
  have hpi := Real.pi_pos
  have hU := Ucore_pos hN
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN (q := Qn N) (by omega) le_rfl
  obtain ⟨hA, -, -, -⟩ := sharp_facts hN
  have hc := c8b_le_cert
  have hc1 := one_le_c8b
  have hell := ell_eq hN
  have he := ell_pos hN
  have hct := cTheta_nonneg
  have hQu := Q_le hN
  unfold XThplus Goldbach.Cert.Estar.XTN
  have e : Cert.c8bP 10000 / Real.pi * Goldbach.Cert.Estar.fAsh (Real.log N) * kap * √N *
      (Goldbach.Cert.Estar.fll (Real.log N) + cTheta * Goldbach.Cert.Estar.fLk (Real.log N)) =
      Cert.c8bP 10000 / Real.pi * Goldbach.Cert.Estar.fAsh (Real.log N) * (kap * √N) *
      (Goldbach.Cert.Estar.fll (Real.log N) + cTheta * Goldbach.Cert.Estar.fLk (Real.log N)) := by ring
  rw [e, ← hell]
  have h4 := mul_le_mul_of_nonneg_left hlL hct
  have h5 := mul_nonneg hct hl0
  exact mul4_le (by positivity) (div_le_div_of_nonneg_right hc hpi.le) (Real.arsinh_nonneg_iff.2 hU.le) hA
    (Nat.cast_nonneg _) hQu (by linarith) (by linarith)

/-- **Lemma `lem:sharpmaj`, `ε_I ≤ ε_I^♯`**: `ε_I(N)` at `t₀ = x^{3/2}` is at most `eIN Ifin N` (`N ≥ N_*`). -/
theorem epsI_le_eIN {N : ℝ} (hN : Nst ≤ N) :
    epsI N (xA N ^ (3 / 2 : ℝ)) ≤ Goldbach.Cert.Estar.eIN Goldbach.Cert.Estar.Ifin N := by
  have hN0 := N_pos hN
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hkm := kapm_pos
  have hl := lam_pos
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hQl := S3_lower hN
  have h8 : lam * N / (8 * (Qn N : ℝ)) ≤ lam * √N / (8 * kapm) := by
    calc lam * N / (8 * (Qn N : ℝ)) ≤ lam * N / (8 * (kapm * √N)) :=
          div_le_div_of_nonneg_left hlamp.le (by positivity) (by linarith)
      _ = lam * √N / (8 * kapm) := by
          have hNs : √N * √N = N := Real.mul_self_sqrt hN0.le
          rw [div_eq_div_iff (by positivity) (by positivity)]
          linear_combination (-(8 * lam * kapm)) * hNs
  have h1 := epsA1_eq_eA1N hN
  have h2 := XZplus_le_XZN hN
  have h3 := Xhplus_le_XhN hN
  have h4 := XThplus_le_XTN hN
  unfold epsI Goldbach.Cert.Estar.eIN
  rw [h1]
  linarith

/-- `i₀` with the true `c_{8b}` is at most the certificate's `i₀` (with `c8bP(10⁴)`). -/
lemma i0fun_le_i0 : i0fun ≤ i0 := by
  have hc := c8b_le_cert
  have hpi := Real.pi_pos
  unfold i0fun Cert.Sharp.i0
  have : c8b * kap ^ 2 / Real.pi ^ 2 ≤ Cert.c8bP 10000 * kap * kap / Real.pi ^ 2 := by
    rw [mul_assoc (Cert.c8bP 10000), ← sq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (by positivity)
  linarith

/-- **Lemma `lem:sharpmaj`, second inequality, from Lemma `lem:P4a`(3)**: `A1bound → Imaj`. -/
theorem Imaj_of_A1bound (hA : A1bound) : Imaj := by
  intro hGRH hD1 hD2 N hN
  have hN0 := N_pos hN
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hx0 : 0 < xA N := by unfold xA; positivity
  have hx1 : xA N ≤ 1 := by
    unfold xA; rw [div_le_one hlamp]; linarith [S1 hN]
  have ht0 : 0 < xA N ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have ht1 : xA N ^ (3 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
  have h := P4a5_of_A1bound hA hGRH hD1 hD2 hN ht0 ht1
  have he := epsI_le_eIN hN
  have hi : i0fun * N ≤ max 0 i0 * N :=
    mul_le_mul_of_nonneg_right (i0fun_le_i0.trans (le_max_right _ _)) hN0.le
  have hL : 0 < Real.log N := Real.log_pos (lt_of_lt_of_le (by unfold Nst; norm_num) hN)
  have e : Goldbach.Cert.Estar.iN Goldbach.Cert.Estar.Ifin N * N * Real.log N =
      lam / 4 * N * Real.log N + max 0 i0 * N + Goldbach.Cert.Estar.eIN Goldbach.Cert.Estar.Ifin N := by
    unfold Goldbach.Cert.Estar.iN
    field_simp
  rw [e]
  linarith

end

end Goldbach.Analytic.LowOrder
