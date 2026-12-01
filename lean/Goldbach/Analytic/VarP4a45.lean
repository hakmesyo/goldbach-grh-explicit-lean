/-
Faz 5 M7d (Z2). Paper §8, Lemma `lem:P4a`(4) and (5), with (3) as the named hypothesis `A1bound`
(proved in `VarP4a3.lean`).

Definitions as in the paper (s8, before Lemma `lem:P4a`, and Lemma `lem:P4a`(3),(5)):
* `xA N = x = 2/(λN)`;
* `Fplus y = F⁺(y) = 1/y + 𝗓₀ y^{−1/2} + 𝖽₀`, `𝖽₀ = 𝖿₁ + 𝗓₀ + 2𝒥₁(0)` (the certificate's `Cert.Sharp.d0 Ifin`,
  `𝗓₀ = Ifin.z0`);
* `epsA1 N t₀ = ε_{A1} = (2t₀/(e x))F⁺(x/2) + (𝗓₀x^{−1/2} + 𝖽₀)(2 log(1/t₀) + e^{−1}) + 2 + c_e`;
* `A1bound` (Lemma `lem:P4a`(3)): `A₁ ≤ (λN/2)(log(λN/2) − γ_E) + ε_{A1}` for `N ≥ N_*`, `0 < t₀ ≤ 1` (GRH, D1, D2);
* `i0fun = i₀ = (λ/2)(log(λ/(2κ₋)) − 2γ_E − 1/4) + c_{8b}κ²/π²` (true `c_{8b}`), `epsI N t₀ = ε_I =
  ε_{A1} + λN/(8Q) + 2(𝒳_Z⁺ + 𝒳_h⁺ + 𝒳_Θ⁺)`.

* `P4a4` (**Lemma `lem:P4a`(4)**): `A₂ ≥ (λN/2)(log Q + γ_E + 1/4 − 1/(4Q)) − c_{8b}Q²/π²` (`P2_5_L2`,
  `arctan y ≥ π/2 − 1/y`, A4(a) `A4a_log`, A4(b) `A4b_q_div_totient`).
* `P4a5_of_A1bound` (**Lemma `lem:P4a`(5)** from (1)–(4)): `I ≤ (λ/4)NL + i₀N + ε_I(N)` (`P4a1_algebra`,
  `−2Re𝒳 ≤ 2|𝒳|`, `log Q ≥ L/2 + log κ₋`, `Q² ≤ κ²N`).
-/
import Goldbach.Analytic.VarP4a2
import Goldbach.Elementary.MuPhiLower

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Analytic Goldbach.Elementary

/-! ## Definitions -/

/-- `x = 2/(λN)`. -/
def xA (N : ℝ) : ℝ := 2 / (lam * N)

/-- `F⁺(y) = 1/y + 𝗓₀ y^{−1/2} + 𝖽₀`. -/
def Fplus (y : ℝ) : ℝ := 1 / y + Goldbach.Cert.Estar.Ifin.z0 * y ^ (-(1 / 2 : ℝ)) + d0 Goldbach.Cert.Estar.Ifin

/-- `ε_{A1} = (2t₀/(e x))F⁺(x/2) + (𝗓₀x^{−1/2} + 𝖽₀)(2 log(1/t₀) + e^{−1}) + 2 + c_e`. -/
def epsA1 (N t0 : ℝ) : ℝ :=
  2 * t0 / (Real.exp 1 * xA N) * Fplus (xA N / 2) +
    (Goldbach.Cert.Estar.Ifin.z0 * xA N ^ (-(1 / 2 : ℝ)) + d0 Goldbach.Cert.Estar.Ifin) *
      (2 * Real.log (1 / t0) + 1 / Real.exp 1) + 2 + c_e

/-- **Lemma `lem:P4a`(3)** as a named statement: `A₁ ≤ (λN/2)(log(λN/2) − γ_E) + ε_{A1}` for `N ≥ N_*`, `0 < t₀ ≤ 1`
(GRH, D1, D2). Proved in `VarP4a3.lean` (`P4a3`). -/
def A1bound : Prop :=
  Goldbach.GRHHyp → Goldbach.D1_used → Goldbach.D2_BW →
    ∀ N : ℝ, Nst ≤ N → ∀ t0 : ℝ, 0 < t0 → t0 ≤ 1 →
      A1var N ≤ lam * N / 2 * (Real.log (lam * N / 2) - Real.eulerMascheroniConstant) + epsA1 N t0

/-- `i₀ = (λ/2)(log(λ/(2κ₋)) − 2γ_E − 1/4) + c_{8b}κ²/π²`. -/
def i0fun : ℝ :=
  lam / 2 * (Real.log (lam / (2 * kapm)) - 2 * Real.eulerMascheroniConstant - 1 / 4) + c8b * kap ^ 2 / Real.pi ^ 2

/-- `ε_I = ε_{A1} + λN/(8Q) + 2(𝒳_Z⁺ + 𝒳_h⁺ + 𝒳_Θ⁺)`. -/
def epsI (N t0 : ℝ) : ℝ := epsA1 N t0 + lam * N / (8 * (Qn N : ℝ)) + 2 * (XZplus N + Xhplus N + XThplus N)

/-! ## Lemma `lem:P4a`(4) -/

/-- `arctan y ≥ π/2 − 1/y` for `y > 0`. -/
lemma arctan_ge_pi_div_two_sub_inv {y : ℝ} (hy : 0 < y) : Real.pi / 2 - y⁻¹ ≤ Real.arctan y := by
  have h1 := Real.arctan_inv_of_pos hy
  have h2 := Real.arctan_le_self (inv_nonneg.2 hy.le)
  linarith

/-- **Lemma `lem:P4a`(4)**: `A₂ ≥ (λN/2)(log Q + γ_E + 1/4 − 1/(4Q)) − c_{8b}Q²/π²` (`N ≥ N_*`). -/
theorem P4a4 {N : ℝ} (hN : Nst ≤ N) :
    lam * N / 2 * (Real.log (Qn N : ℝ) + Real.eulerMascheroniConstant + 1 / 4 - 1 / (4 * (Qn N : ℝ))) -
        c8b * (Qn N : ℝ) ^ 2 / Real.pi ^ 2 ≤ A2var N := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hpi := Real.pi_pos
  have hQ0 : (0 : ℝ) < Qn N := by exact_mod_cast (by omega : 0 < Qn N)
  unfold A2var
  rw [Farey.P2_5_L2 hlamp hQ]
  have hterm : ∀ q ∈ Finset.Icc 1 (Qn N),
      ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) * (lam * N / 2) -
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((q : ℝ) / (Nat.totient q : ℝ)) * ((Qn N : ℝ) / Real.pi ^ 2) ≤
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) *
          (lam * N / Real.pi * Real.arctan (Real.pi * (lam * N) / ((q : ℝ) * (Qn N : ℝ)))) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
    set y := Real.pi * (lam * N) / ((q : ℝ) * (Qn N : ℝ)) with hy
    have hy0 : 0 < y := by positivity
    have ha := arctan_ge_pi_div_two_sub_inv hy0
    have hc : 0 ≤ lam * N / Real.pi := by positivity
    have h1 : lam * N / Real.pi * (Real.pi / 2 - y⁻¹) ≤ lam * N / Real.pi * Real.arctan y :=
      mul_le_mul_of_nonneg_left ha hc
    have e : lam * N / Real.pi * (Real.pi / 2 - y⁻¹) = lam * N / 2 - (q : ℝ) * (Qn N : ℝ) / Real.pi ^ 2 := by
      have hl0 : lam ≠ 0 := lam_pos.ne'
      have hN0 : N ≠ 0 := (N_pos hN).ne'
      rw [hy]; field_simp
    rw [e] at h1
    have hm : 0 ≤ ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hm
    have e2 : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) *
        (lam * N / 2 - (q : ℝ) * (Qn N : ℝ) / Real.pi ^ 2) =
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) * (lam * N / 2) -
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((q : ℝ) / (Nat.totient q : ℝ)) *
            ((Qn N : ℝ) / Real.pi ^ 2) := by ring
    rw [e2] at h2
    exact h2
  have hA := A4a_log hQ
  have hB := A4b_q_div_totient (x := (Qn N : ℝ)) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast] at hB
  have hS : lam * N / 2 * (Real.log (Qn N : ℝ) + Real.eulerMascheroniConstant + 1 / 4 - 1 / (4 * (Qn N : ℝ))) -
      c8b * (Qn N : ℝ) ^ 2 / Real.pi ^ 2 ≤
      lam * N / 2 * ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) -
        (Qn N : ℝ) / Real.pi ^ 2 * ∑ q ∈ Finset.Icc 1 (Qn N),
          ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ((q : ℝ) / (Nat.totient q : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ lam * N / 2)
    have h2 := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ (Qn N : ℝ) / Real.pi ^ 2)
    have e : (Qn N : ℝ) / Real.pi ^ 2 * (c8b * (Qn N : ℝ)) = c8b * (Qn N : ℝ) ^ 2 / Real.pi ^ 2 := by ring
    linarith
  refine hS.trans (le_of_eq_of_le ?_ (Finset.sum_le_sum hterm))
  rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun q _ => by ring
  · exact Finset.sum_congr rfl fun q _ => by ring

/-! ## Lemma `lem:P4a`(5) from (1)–(4) -/

/-- `log Q ≥ L/2 + log κ₋` and `Q² ≤ κ²N` (`N ≥ N_*`; (S)). -/
lemma logQ_ge_and_Qsq_le {N : ℝ} (hN : Nst ≤ N) :
    Real.log N / 2 + Real.log kapm ≤ Real.log (Qn N : ℝ) ∧ (Qn N : ℝ) ^ 2 ≤ kap ^ 2 * N := by
  have hN0 := N_pos hN
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hkm := kapm_pos
  have hQl := S3_lower hN
  have hQu := Q_le hN
  constructor
  · rw [← Real.log_sqrt hN0.le, add_comm, ← Real.log_mul hkm.ne' hs.ne']
    exact Real.log_le_log (by positivity) hQl.le
  · have hQ0 : (0 : ℝ) ≤ Qn N := Nat.cast_nonneg _
    calc (Qn N : ℝ) ^ 2 ≤ (kap * √N) ^ 2 := pow_le_pow_left₀ hQ0 hQu 2
      _ = kap ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hN0.le]

/-- **Lemma `lem:P4a`(5)** from (1)–(4), with (3) as the hypothesis `A1bound`: for `N ≥ N_*` and `0 < t₀ ≤ 1`,
`I ≤ (λ/4)NL + i₀N + ε_I(N)` (GRH, D1, D2). -/
theorem P4a5_of_A1bound (hA : A1bound) (hGRH : Goldbach.GRHHyp) (hD1 : Goldbach.D1_used)
    (hD2 : Goldbach.D2_BW) {N : ℝ} (hN : Nst ≤ N) {t0 : ℝ} (ht0 : 0 < t0) (ht1 : t0 ≤ 1) :
    Ivar N ≤ lam / 4 * N * Real.log N + i0fun * N + epsI N t0 := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hN0 := N_pos hN
  have hpi := Real.pi_pos
  have hl := lam_pos
  have hkm := kapm_pos
  have hc8b := one_le_c8b
  have h1 := P4a1_algebra hlamp hQ
  have h3 := hA hGRH hD1 hD2 N hN t0 ht0 ht1
  have h4 := P4a4 hN
  have h2 := P4a2 hGRH hD1 hD2 hN
  have hre := Complex.abs_re_le_norm (Xvar N)
  have hre' := neg_abs_le (Xvar N).re
  obtain ⟨hlogQ, hQsq⟩ := logQ_ge_and_Qsq_le hN
  have hP : 0 ≤ lam * N / 2 := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hlogQ hP
  have hm2 : c8b * (Qn N : ℝ) ^ 2 / Real.pi ^ 2 ≤ c8b * (kap ^ 2 * N) / Real.pi ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left hQsq (by linarith)
  have hlog1 : Real.log (lam * N / 2) = Real.log (lam / 2) + Real.log N := by
    rw [show lam * N / 2 = lam / 2 * N by ring, Real.log_mul (by positivity) hN0.ne']
  have hlog2 : Real.log (lam / (2 * kapm)) = Real.log (lam / 2) - Real.log kapm := by
    rw [show lam / (2 * kapm) = lam / 2 / kapm by ring, Real.log_div (by positivity) hkm.ne']
  have hQ0 : (0 : ℝ) < Qn N := by exact_mod_cast (by omega : 0 < Qn N)
  have e8 : lam * N / 2 * (1 / (4 * (Qn N : ℝ))) = lam * N / (8 * (Qn N : ℝ)) := by field_simp; ring
  unfold epsI i0fun
  rw [hlog1] at h3
  rw [hlog2]
  set S := XZplus N + Xhplus N + XThplus N with hS
  set P := lam * N / 2 with hPdef
  set Qr := (Qn N : ℝ) with hQr
  set γ := Real.eulerMascheroniConstant with hγ
  have hI2 : Ivar N ≤ (P * (Real.log (lam / 2) + Real.log N - γ) + epsA1 N t0) -
      (P * (Real.log Qr + γ + 1 / 4 - 1 / (4 * Qr)) - c8b * Qr ^ 2 / Real.pi ^ 2) + 2 * S := by
    rw [h1]; linarith
  refine hI2.trans ?_
  have hX : 0 ≤ P * (Real.log Qr - (Real.log N / 2 + Real.log kapm)) +
      (c8b * (kap ^ 2 * N) / Real.pi ^ 2 - c8b * Qr ^ 2 / Real.pi ^ 2) :=
    add_nonneg (mul_nonneg hP (by linarith)) (by linarith)
  have e : (lam / 4 * N * Real.log N +
      (lam / 2 * (Real.log (lam / 2) - Real.log kapm - 2 * γ - 1 / 4) + c8b * kap ^ 2 / Real.pi ^ 2) * N +
      (epsA1 N t0 + lam * N / (8 * Qr) + 2 * S)) -
      ((P * (Real.log (lam / 2) + Real.log N - γ) + epsA1 N t0) -
        (P * (Real.log Qr + γ + 1 / 4 - 1 / (4 * Qr)) - c8b * Qr ^ 2 / Real.pi ^ 2) + 2 * S) =
      P * (Real.log Qr - (Real.log N / 2 + Real.log kapm)) +
        (c8b * (kap ^ 2 * N) / Real.pi ^ 2 - c8b * Qr ^ 2 / Real.pi ^ 2) := by
    rw [hPdef]; field_simp; ring
  linarith

end

end Goldbach.Analytic.LowOrder
