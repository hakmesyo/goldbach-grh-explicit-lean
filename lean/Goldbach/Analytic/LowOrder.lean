/-
Faz 5 M5b. Paper §7, Lemma 7.6 (`lem:Sigma`, "Lower-order part"): for `N ≥ N_*`,
`max_{q ≤ Q} Λ*_low(q) ≤ σ_S^♯(N)`; and the part of the consequence `sup_𝕋 |E| ≤ 𝖲⁺(N)` that does not need
`(eq:supE)` (Lemma 7.1, P3e): for every `q ≤ Q` and `(t,u) ∈ 𝓡̄_N`, `N^{3/4} Ḡ_N(t,u) + Λ*_low(q) ≤ 𝖲⁺(N)`.

**Definitions (orchestrator decision Σ, plan.md 2026-11-29).** The paper's `N`-dependent quantities are formalised
here as functions of `N` (and `q`), with the constants of the certificate (no number is written by hand):
* `Q = ⌊κ√N⌋` (`Qn`), `ν = 1/(λN)` (`nu`), `ℓ_λ = log(λN)` (`ell`), `u^a_q = 2πλN/(q(Q+1))` (`ua`),
  `y_q = ν√(1+(u^a_q)²)` (`yq`) — paper §2 and §7;
* `Θ^+_q = ω(q)ℓ_λ + min(ω(q), c_Θ log q)` (`ThetaPlus`) — paper §5;
* `H*_q = ℛ_q + 1_{q≥3}(ℓ_λ + arctan u^a_q) + y_q^{1/2} 𝒥_q(arctan u^a_q) + Θ^+_q` (`Hstar`) and
  `Λ*_low(q) = √q H*_q + Θ^+_q + qQ/(πφ(q))` (`LamLow`) — paper §7, with `ℛ_q = Analytic.Rcal q` and
  `𝒥_q = Analytic.Jcal q c_{L11}` (Lemma 5.8(3), 5.9);
* `λ = Cert.Sharp.lam`, `κ = Cert.Sharp.kap`, `c_Θ = Cert.cTheta`, `c_{L11} = Cert.Sharp.cL11`.
`σ_S^♯(N)` is NOT redefined: it is the certificate's own `Cert.Estar.sigSN Ifin N` (EstarDefs.lean, step 2c), and
`sigSN_Nst` checks by `rfl` that at `N = N_*` it is `Cert.Sharp.sigS Ifin`, the `σ_S^♯` of `K⁺_*`.

Proof as in the paper: `q ≤ Q ≤ κ√N` gives `0 ≤ log q ≤ L_κ = L/2 + log κ` and `√q ≤ κ^{1/2}N^{1/4}`; Lemma A.1(3)
(`A8_3`, `Rsh_mono`) for `ℛ_q`; Lemma 7.5 (`LemmaA9`) for `Θ^+_q` and the gap term; `q y_q ≤ qν + 2π/(Q+1) ≤
N^{−1/2}(κ/λ + 2π/κ)`, `log(1 + u^a_q) ≤ P_a^♯` and Lemma A.1(1) (`A8_1_cL11`, `Jsh_mono`) for the `𝒥` term.
-/
import Goldbach.Analytic.A8Jsharp
import Goldbach.Analytic.LemmaA9
import Goldbach.Analytic.LeftEdgeExtra

open Set Real

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Cert.Estar Goldbach.Analytic
open scoped ArithmeticFunction.omega

/-! ## The paper's quantities as functions of `N` -/

/-- `Q = ⌊κ√N⌋` (paper §2). -/
def Qn (N : ℝ) : ℕ := ⌊kap * √N⌋₊

/-- `ν = 1/(λN)` (paper §2). -/
def nu (N : ℝ) : ℝ := 1 / (lam * N)

/-- `ℓ_λ = log(λN)` (paper §5). -/
def ell (N : ℝ) : ℝ := Real.log (lam * N)

/-- `u^a_q = 2πλN/(q(Q+1))` (paper §7). -/
def ua (N : ℝ) (q : ℕ) : ℝ := 2 * π * lam * N / ((q : ℝ) * ((Qn N : ℝ) + 1))

/-- `y_q = ν√(1+(u^a_q)²)` (paper §7). -/
def yq (N : ℝ) (q : ℕ) : ℝ := nu N * √(1 + ua N q ^ 2)

/-- `Θ^+_q = ω(q)ℓ_λ + min(ω(q), c_Θ log q)` (paper §5). -/
def ThetaPlus (N : ℝ) (q : ℕ) : ℝ := (ω q : ℝ) * ell N + min (ω q : ℝ) (cTheta * Real.log q)

/-- `H*_q = ℛ_q + 1_{q≥3}(ℓ_λ + arctan u^a_q) + y_q^{1/2}𝒥_q(arctan u^a_q) + Θ^+_q` (paper §7). -/
def Hstar (N : ℝ) (q : ℕ) : ℝ :=
  Rcal q + (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) +
    √(yq N q) * Jcal q cL11 (Real.arctan (ua N q)) + ThetaPlus N q

/-- `Λ*_low(q) = √q H*_q + Θ^+_q + qQ/(πφ(q))` (paper §7). -/
def LamLow (N : ℝ) (q : ℕ) : ℝ :=
  √(q : ℝ) * Hstar N q + ThetaPlus N q + (q : ℝ) * (Qn N : ℝ) / (π * (Nat.totient q : ℝ))

/-- `𝖲⁺(N) = N^{3/4}(a₁L + a₀) + σ_S^♯(N)` (paper Lemma 7.6), with the certificate's `a₁ = Ifin.a1`,
`a₀ = Ifin.a0`, `σ_S^♯ = sigSN Ifin` and `N^{3/4} = (xq N)³`. -/
def Splus (N : ℝ) : ℝ := xq N ^ 3 * (Ifin.a1 * Real.log N + Ifin.a0) + sigSN Ifin N

/-! ## Bridges to the certificate -/

/-- `σ_S^♯(N_*)` of this file is the certificate's `σ_S^♯` (`Cert.Sharp.sigS Ifin`). -/
theorem sigSN_Nst : sigSN Ifin Nst = Sharp.sigS Ifin := rfl

/-- `𝖲⁺(N_*) = N_*^{3/4} L_* 𝔰^♯` with the certificate's `𝔰^♯ = Cert.Sharp.s Ifin`. -/
theorem Splus_Nst : Splus Nst = N34 * L * Sharp.s Ifin := by
  have hN : (0 : ℝ) < Nst := by unfold Nst; norm_num
  have hL : 0 < L := by unfold L; exact Real.log_pos (by unfold Nst; norm_num)
  have h34 : 0 < N34 := by unfold N34 N14 sqN; positivity
  have e1 : xq Nst = N14 := rfl
  have e2 : Real.log Nst = L := rfl
  unfold Splus Sharp.s
  rw [e1, e2, sigSN_Nst]
  have e3 : N14 ^ 3 = N34 := rfl
  rw [e3]
  field_simp

/-- The certificate's `a₁`, `a₀` (of `Ifin`) are those of Lemma 7.4 (`lemmaU_main`). -/
theorem Ifin_a1 : Ifin.a1 = Sharp.a1Val Box.n0D1 := rfl
theorem Ifin_a0 : Ifin.a0 = Sharp.a0Val := rfl

/-! ## Standing conditions (S) for `N ≥ N_*` -/

lemma lam_pos : 0 < lam := by unfold lam; norm_num
lemma kap_pos : 0 < kap := by unfold kap; norm_num

lemma N_pos {N : ℝ} (hN : Nst ≤ N) : 0 < N := lt_of_lt_of_le (by unfold Nst; norm_num) hN

/-- (S1) `λN ≥ 4`. -/
theorem S1 {N : ℝ} (hN : Nst ≤ N) : 4 ≤ lam * N := by
  have : 4 ≤ lam * Nst := by unfold lam Nst; norm_num
  nlinarith [lam_pos]

/-- `κ√N ≥ 2`. -/
theorem two_le_kap_sqrt {N : ℝ} (hN : Nst ≤ N) : 2 ≤ kap * √N := by
  have h6 : (6 : ℝ) ≤ √N := Real.le_sqrt_of_sq_le (by nlinarith [show (36 : ℝ) ≤ Nst by unfold Nst; norm_num])
  unfold kap; nlinarith

/-- (S2) `Q ≥ 2`. -/
theorem S2 {N : ℝ} (hN : Nst ≤ N) : 2 ≤ Qn N := by
  unfold Qn; exact Nat.le_floor (by exact_mod_cast two_le_kap_sqrt hN)

/-- (S3, the part used) `Q ≤ κ√N < Q + 1`. -/
theorem Q_le {N : ℝ} (_hN : Nst ≤ N) : (Qn N : ℝ) ≤ kap * √N :=
  Nat.floor_le (by have := kap_pos; positivity)

theorem lt_Q_add_one (N : ℝ) : kap * √N < (Qn N : ℝ) + 1 := Nat.lt_floor_add_one _

/-- `ℓ_λ = log N + log λ` (the certificate's `fll (log N)`). -/
theorem ell_eq {N : ℝ} (hN : Nst ≤ N) : ell N = fll (Real.log N) := by
  unfold ell fll; rw [Real.log_mul lam_pos.ne' (N_pos hN).ne']; ring

theorem ell_pos {N : ℝ} (hN : Nst ≤ N) : 0 < ell N := by
  unfold ell; exact Real.log_pos (by linarith [S1 hN])

/-- `log(κ√N) = L_κ = L/2 + log κ` (the certificate's `fLk (log N)`). -/
theorem log_kap_sqrt {N : ℝ} (hN : Nst ≤ N) : Real.log (kap * √N) = fLk (Real.log N) := by
  have hs : 0 < √N := Real.sqrt_pos.2 (N_pos hN)
  unfold fLk; rw [Real.log_mul kap_pos.ne' hs.ne', Real.log_sqrt (N_pos hN).le]; ring

/-- For `1 ≤ q ≤ Q`: `0 ≤ log q ≤ L_κ`. -/
theorem log_q_le_Lk {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    0 ≤ Real.log q ∧ Real.log q ≤ fLk (Real.log N) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  refine ⟨Real.log_nonneg hq, ?_⟩
  rw [← log_kap_sqrt hN]
  have : (q : ℝ) ≤ Qn N := by exact_mod_cast hqQ
  exact Real.log_le_log (by linarith) (this.trans (Q_le hN))

theorem Lk_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ fLk (Real.log N) := by
  rw [← log_kap_sqrt hN]; exact Real.log_nonneg (by linarith [two_le_kap_sqrt hN])

/-- For `q ≤ Q`: `√q ≤ κ^{1/2} N^{1/4}`. -/
theorem sqrt_q_le {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hqQ : q ≤ Qn N) : √(q : ℝ) ≤ √kap * xq N := by
  have : (q : ℝ) ≤ Qn N := by exact_mod_cast hqQ
  unfold xq
  rw [← Real.sqrt_mul kap_pos.le]
  exact Real.sqrt_le_sqrt (this.trans (Q_le hN))

/-! ## The four estimates -/

lemma log2_pos : 0 < Sharp.log2 := by unfold Sharp.log2; exact Real.log_pos (by norm_num)

/-- `Θ^+_q ≤ Θ^♯(N)` for `1 ≤ q ≤ Q` (Lemma 7.5). -/
theorem ThetaPlus_le {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    ThetaPlus N q ≤ fTh (Real.log N) := by
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN hq1 hqQ
  have hw := omega_le_log_div_log_two hq1
  have hl2 := log2_pos
  have he := ell_pos hN
  have hc := cTheta_nonneg
  have h1 : (ω q : ℝ) ≤ fLk (Real.log N) / Sharp.log2 :=
    hw.trans (div_le_div_of_nonneg_right hlL hl2.le)
  unfold ThetaPlus fTh
  rw [← ell_eq hN]
  have h2 : min (ω q : ℝ) (cTheta * Real.log q) ≤ cTheta * fLk (Real.log N) :=
    (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlL hc)
  have h3 : (ω q : ℝ) * ell N ≤ fLk (Real.log N) / Sharp.log2 * ell N := mul_le_mul_of_nonneg_right h1 he.le
  have e : fLk (Real.log N) / Sharp.log2 * ell N = fLk (Real.log N) * ell N / Sharp.log2 := by ring
  linarith

/-- `0 ≤ Θ^♯(N)`. -/
theorem fTh_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ fTh (Real.log N) := by
  have := Lk_nonneg hN
  have := log2_pos
  have := cTheta_nonneg
  have he := ell_pos hN
  unfold fTh; rw [← ell_eq hN]; positivity

/-- Gap term: `qQ/(πφ(q)) ≤ (κ/π)√N(1 + L_κ/log 2)` (Lemma 7.5). -/
theorem gap_le {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    (q : ℝ) * (Qn N : ℝ) / (π * (Nat.totient q : ℝ)) ≤ sig_gapN N := by
  obtain ⟨-, hlL⟩ := log_q_le_Lk hN hq1 hqQ
  have hw := omega_le_log_div_log_two hq1
  have hphi := div_totient_le_one_add_omega hq1
  have hl2 := log2_pos
  have hpi := Real.pi_pos
  have ht : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have h1 : (q : ℝ) / (Nat.totient q : ℝ) ≤ 1 + fLk (Real.log N) / Sharp.log2 := by
    have : (ω q : ℝ) ≤ fLk (Real.log N) / Sharp.log2 := hw.trans (div_le_div_of_nonneg_right hlL hl2.le)
    linarith
  have hQ := Q_le hN
  have hQ0 : (0 : ℝ) ≤ Qn N := Nat.cast_nonneg _
  have e : (q : ℝ) * (Qn N : ℝ) / (π * (Nat.totient q : ℝ)) = (q : ℝ) / (Nat.totient q : ℝ) * ((Qn N : ℝ) / π) := by
    field_simp
  rw [e]
  unfold sig_gapN
  have hA : 0 ≤ (q : ℝ) / (Nat.totient q : ℝ) := by positivity
  calc (q : ℝ) / (Nat.totient q : ℝ) * ((Qn N : ℝ) / π)
      ≤ (1 + fLk (Real.log N) / Sharp.log2) * (kap * √N / π) :=
        mul_le_mul h1 (div_le_div_of_nonneg_right hQ hpi.le) (by positivity) (by linarith [Lk_nonneg hN, show 0 ≤ fLk (Real.log N) / Sharp.log2 from div_nonneg (Lk_nonneg hN) hl2.le])
    _ = kap / π * √N * (1 + fLk (Real.log N) / Sharp.log2) := by ring

/-- `q y_q ≤ N^{−1/2}(κ/λ + 2π/κ)` for `1 ≤ q ≤ Q`. -/
theorem q_yq_le {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    (q : ℝ) * yq N q ≤ (kap / lam + 2 * π / kap) / √N := by
  have hN0 := N_pos hN
  have hl := lam_pos
  have hk := kap_pos
  have hpi := Real.pi_pos
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQ := Q_le hN
  have hQ1 := lt_Q_add_one N
  have hQq : (q : ℝ) ≤ Qn N := by exact_mod_cast hqQ
  have hu0 : 0 ≤ ua N q := by unfold ua; positivity
  -- `√(1+u²) ≤ 1+u`
  have hsq : √(1 + ua N q ^ 2) ≤ 1 + ua N q :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have hnu : 0 < nu N := by unfold nu; positivity
  have h1 : (q : ℝ) * yq N q ≤ (q : ℝ) * (nu N * (1 + ua N q)) := by
    unfold yq; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hnu.le) (by linarith)
  -- `q ν u = 2π/(Q+1)`
  have hQp : (0 : ℝ) < (Qn N : ℝ) + 1 := by positivity
  have e : (q : ℝ) * (nu N * (1 + ua N q)) = (q : ℝ) / (lam * N) + 2 * π / ((Qn N : ℝ) + 1) := by
    unfold nu ua; field_simp
  rw [e] at h1
  have h2 : (q : ℝ) / (lam * N) ≤ kap / lam / √N := by
    have hNs : N = √N * √N := (Real.mul_self_sqrt hN0.le).symm
    rw [div_le_div_iff₀ (by positivity) hs]
    have : (q : ℝ) * √N ≤ kap * √N * √N := mul_le_mul_of_nonneg_right (hQq.trans hQ) hs.le
    have e2 : kap / lam * (lam * N) = kap * √N * √N := by
      rw [mul_assoc kap, ← hNs]; field_simp
    rw [e2]; exact this
  have h3 : 2 * π / ((Qn N : ℝ) + 1) ≤ 2 * π / kap / √N := by
    rw [div_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hQ1.le
  have e3 : (kap / lam + 2 * π / kap) / √N = kap / lam / √N + 2 * π / kap / √N := by ring
  linarith

/-- `log(1 + u^a_q) ≤ P_a^♯(N) = L/2 + log(2πλ/κ + N_*^{−1/2})` for `1 ≤ q ≤ Q`. -/
theorem log_one_add_ua_le {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) :
    Real.log (1 + ua N q) ≤ fPa (Real.log N) := by
  have hN0 := N_pos hN
  have hl := lam_pos
  have hk := kap_pos
  have hpi := Real.pi_pos
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hQ1 := lt_Q_add_one N
  have hu0 : 0 ≤ ua N q := by unfold ua; positivity
  have hsN : 0 < sqN := by unfold sqN Nst; positivity
  -- `u^a_q ≤ 2πλ√N/κ`
  have hu : ua N q ≤ 2 * π * lam / kap * √N := by
    unfold ua
    have hQp : (0 : ℝ) < (Qn N : ℝ) + 1 := by positivity
    rw [div_le_iff₀ (by positivity)]
    have hNs : N = √N * √N := (Real.mul_self_sqrt hN0.le).symm
    have h1 : kap * √N ≤ (q : ℝ) * ((Qn N : ℝ) + 1) := by nlinarith
    have h2 : 2 * π * lam / kap * √N * (kap * √N) = 2 * π * lam * N := by
      have : 2 * π * lam / kap * √N * (kap * √N) = 2 * π * lam * (√N * √N) := by field_simp
      rw [this, ← hNs]
    calc 2 * π * lam * N = 2 * π * lam / kap * √N * (kap * √N) := h2.symm
      _ ≤ 2 * π * lam / kap * √N * ((q : ℝ) * ((Qn N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  -- `1 ≤ √N · N_*^{−1/2}`
  have h1 : 1 ≤ √N * iNs := by
    unfold iNs
    rw [mul_one_div, le_div_iff₀ hsN, one_mul]
    exact Real.sqrt_le_sqrt hN
  have hpos : 0 < 2 * π * lam / kap + iNs := by unfold iNs; positivity
  unfold fPa
  rw [← Real.log_sqrt hN0.le, ← Real.log_mul hs.ne' hpos.ne']
  exact Real.log_le_log (by linarith) (by nlinarith)

/-- `ℛ^♯(ℓ) ≥ 0` for `ℓ ≥ 0`. -/
theorem Rsh_nonneg {l : ℝ} (hl : 0 ≤ l) : 0 ≤ Sharp.Rsh Ifin l := by
  have hpi := Real.pi_pos
  have he := Real.exp_pos 1
  have hcZ : 0 ≤ Sharp.cZ Ifin := by
    unfold Sharp.cZ Sharp.sqpi Sharp.s2p Sharp.n1
    rw [Ifin_n0D1]; unfold Box.n0D1; positivity
  have hlep : 0 ≤ Sharp.lep := by
    unfold Sharp.lep; apply Real.log_nonneg
    have : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have : 0 ≤ 2 / π := by positivity
    linarith
  have hn0 : 0 ≤ Sharp.n0v Ifin := by
    unfold Sharp.n0v; rw [Ifin_n0D1]; exact le_trans (by unfold Box.n0D1; norm_num) (le_max_left _ _)
  have hzv : 0 ≤ Sharp.zv Ifin := by
    unfold Sharp.zv Sharp.z1n Sharp.sqpi Sharp.s2p Sharp.n1; positivity
  have haJ : 0 ≤ Sharp.aJ := by
    unfold Sharp.aJ Sharp.log3
    have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); have := cL11_nonneg; linarith
  have hJ0 : 0 ≤ Sharp.Jsh 0 0 := by unfold Sharp.Jsh Sharp.invs2pi; positivity
  have hJ := Jsh_mono (A := 0) (A' := l + Sharp.aJ) (P := 0) (P' := 0) le_rfl (by linarith) le_rfl le_rfl
  have hf1 : 1 ≤ Sharp.f1 := le_max_left _ _
  unfold Sharp.Rsh
  have := mul_nonneg hcZ hl
  linarith

/-- The `𝒥` term: `√q · y_q^{1/2} 𝒥_q(arctan u^a_q) ≤ N^{−1/4}(κ/λ + 2π/κ)^{1/2} 𝒥^♯(L_κ + log 3 + c_{L11}, P_a^♯)`. -/
theorem J_term_le {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    √(q : ℝ) * (√(yq N q) * Jcal q cL11 (Real.arctan (ua N q))) ≤ sig_JN N := by
  have hN0 := N_pos hN
  have hs : 0 < √N := Real.sqrt_pos.2 hN0
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have : NeZero q := ⟨by omega⟩
  have hJ0 : 0 ≤ Jcal q cL11 (Real.arctan (ua N q)) := Jcal_nonneg cL11_nonneg _
  have hu0 : 0 ≤ ua N q := by unfold ua; have := lam_pos; positivity
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN hq1 hqQ
  have haJ : 0 ≤ Sharp.aJ := by
    unfold Sharp.aJ Sharp.log3
    have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); have := cL11_nonneg; linarith
  -- `𝒥_q ≤ 𝒥^♯(L_κ + aJ, P_a^♯)`
  have hJ1 := A8_1_cL11 hq hu0
  have hJ2 := Jsh_mono (A := Real.log q + Sharp.aJ) (A' := fLk (Real.log N) + Sharp.aJ)
    (P := Real.log (1 + ua N q)) (P' := fPa (Real.log N)) (by linarith) (by linarith)
    (Real.log_nonneg (by linarith)) (log_one_add_ua_le hN hq1)
  -- `√q √y_q ≤ (κ/λ + 2π/κ)^{1/2} / N^{1/4}`
  have hB : √(q : ℝ) * √(yq N q) ≤ √(kap / lam + 2 * π / kap) / xq N := by
    rw [← Real.sqrt_mul (by linarith)]
    have hxq : xq N = √(√N) := rfl
    rw [hxq, ← Real.sqrt_div' _ hs.le]
    exact Real.sqrt_le_sqrt (q_yq_le hN hq1 hqQ)
  have hB0 : 0 ≤ √(kap / lam + 2 * π / kap) / xq N := by unfold xq; positivity
  unfold sig_JN
  calc √(q : ℝ) * (√(yq N q) * Jcal q cL11 (Real.arctan (ua N q)))
      = √(q : ℝ) * √(yq N q) * Jcal q cL11 (Real.arctan (ua N q)) := by ring
    _ ≤ √(kap / lam + 2 * π / kap) / xq N * Jcal q cL11 (Real.arctan (ua N q)) :=
        mul_le_mul_of_nonneg_right hB hJ0
    _ ≤ √(kap / lam + 2 * π / kap) / xq N * Sharp.Jsh (fLk (Real.log N) + Sharp.aJ) (fPa (Real.log N)) :=
        mul_le_mul_of_nonneg_left (hJ1.trans hJ2) hB0

/-! ## Lemma 7.6 -/

/-- **Lemma 7.6 (Σ).** For every real `N ≥ N_*` and every integer `1 ≤ q ≤ Q = ⌊κ√N⌋`:
`Λ*_low(q) ≤ σ_S^♯(N)`, with the certificate's `σ_S^♯ = Cert.Estar.sigSN Ifin` (at `N = N_*`:
`Cert.Sharp.sigS Ifin`, `sigSN_Nst`). -/
theorem lemmaSigma {N : ℝ} (hN : Nst ≤ N) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    LamLow N q ≤ sigSN Ifin N := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  obtain ⟨hl0, hlL⟩ := log_q_le_Lk hN hq1 hqQ
  -- `ℛ_q ≤ ℛ^♯(L_κ)`
  have hR : Rcal q ≤ Sharp.Rsh Ifin (fLk (Real.log N)) := (A8_3 hq).trans (Rsh_mono hl0 hlL)
  -- indicator term
  have hI : (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) ≤ fll (Real.log N) + π / 2 := by
    rw [← ell_eq hN]
    split_ifs
    · linarith [Real.arctan_lt_pi_div_two (ua N q)]
    · linarith [ell_pos hN, Real.pi_pos]
  have hT := ThetaPlus_le hN hq1 hqQ
  have hB0 : 0 ≤ Sharp.Rsh Ifin (fLk (Real.log N)) + fll (Real.log N) + π / 2 + fTh (Real.log N) := by
    have := Rsh_nonneg (Lk_nonneg hN)
    have := fTh_nonneg hN
    have := ell_pos hN
    rw [← ell_eq hN]
    linarith [Real.pi_pos]
  have hsq := sqrt_q_le hN hqQ
  have hsq0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have hbr : Rcal q + (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) + ThetaPlus N q ≤
      Sharp.Rsh Ifin (fLk (Real.log N)) + fll (Real.log N) + π / 2 + fTh (Real.log N) := by linarith
  have hmain : √(q : ℝ) * (Rcal q + (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) + ThetaPlus N q) ≤
      √kap * xq N * (Sharp.Rsh Ifin (fLk (Real.log N)) + fll (Real.log N) + π / 2 + fTh (Real.log N)) :=
    (mul_le_mul_of_nonneg_left hbr hsq0).trans (mul_le_mul_of_nonneg_right hsq hB0)
  have hJ := J_term_le hN hq1 hqQ
  have hG := gap_le hN hq1 hqQ
  unfold LamLow Hstar sigSN sig_brN
  have e : √(q : ℝ) * (Rcal q + (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) +
      √(yq N q) * Jcal q cL11 (Real.arctan (ua N q)) + ThetaPlus N q) =
      √(q : ℝ) * (Rcal q + (if 3 ≤ q then ell N + Real.arctan (ua N q) else 0) + ThetaPlus N q) +
      √(q : ℝ) * (√(yq N q) * Jcal q cL11 (Real.arctan (ua N q))) := by ring
  rw [e]
  linarith

/-- **Lemma 7.6 (Σ), max form.** For `N ≥ N_*`: `max_{1 ≤ q ≤ Q} Λ*_low(q) ≤ σ_S^♯(N)` (the index set is nonempty by
`S2`). -/
theorem lemmaSigma_max {N : ℝ} (hN : Nst ≤ N) (hne : (Finset.Icc 1 (Qn N)).Nonempty) :
    (Finset.Icc 1 (Qn N)).sup' hne (LamLow N) ≤ sigSN Ifin N := by
  refine Finset.sup'_le hne _ fun q hq => ?_
  rw [Finset.mem_Icc] at hq
  exact lemmaSigma hN hq.1 hq.2

/-- The index set `{1, …, Q}` of Lemma 7.6 is nonempty for `N ≥ N_*`. -/
theorem Icc_Q_nonempty {N : ℝ} (hN : Nst ≤ N) : (Finset.Icc 1 (Qn N)).Nonempty :=
  Finset.nonempty_Icc.2 (le_trans (by norm_num) (S2 hN))

/-- **Lemma 7.6, consequence (the part not using `(eq:supE)`).** For `N ≥ N_*`, every `(t,u) ∈ 𝓡̄_N`
(`1/(κ√N) ≤ t ≤ 1`, `0 ≤ u ≤ c̄/t`) and every integer `1 ≤ q ≤ Q`:
`N^{3/4} Ḡ_N(t,u) + Λ*_low(q) ≤ 𝖲⁺(N) = N^{3/4}(a₁L + a₀) + σ_S^♯(N)` (Lemma 7.4 `lemmaU_main` + `lemmaSigma`).
With `(eq:supE)` (Lemma 7.1, not formalised here) this gives `sup_𝕋 |E| ≤ 𝖲⁺(N)`. -/
theorem Splus_bound {N t u : ℝ} (hN : Nst ≤ N) (ht0 : 1 / (Box.kapU * √N) ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u)
    (hu1 : u ≤ Box.cbarU / t) {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Qn N) :
    xq N ^ 3 * (√(t * Box.kapU * Box.lamU) * (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) *
        Zhat (t * Box.kapU * √N) (Real.arctan u)) + LamLow N q ≤ Splus N := by
  have hNs : Box.NstarU ≤ N := by rw [Box.NstarU_eq]; exact hN
  have hU := lemmaU_main hNs ht0 ht1 hu0 hu1
  have hS := lemmaSigma hN hq1 hqQ
  have hx : 0 ≤ xq N ^ 3 := by unfold xq; positivity
  unfold Splus
  rw [Ifin_a1, Ifin_a0]
  nlinarith [mul_le_mul_of_nonneg_left hU hx]

end

end Goldbach.Analytic.LowOrder
