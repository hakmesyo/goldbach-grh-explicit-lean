/-
Faz 5 M7a. Paper §8 (`sec:variance`): bridges and the quantities of Lemmas `lem:P4a`, `lem:P4e`,
`lem:P4b`, `lem:P4c`.

Notation (M5d/M5e): `f = fGen N`, `𝔐 = Farey.Mfun N`, `E = Efun N = f − 𝔐`, `Y(β) = Farey.Yb N β`, `ν = nu N`,
`rⁿ = e^{−nν}` written `Real.exp (-((n : ℝ) * nu N))`, `Q = Qn N`, `δ_q = Farey.delta Q q`,
`𝒜_q = (Finset.range q).filter (·.Coprime q)`, `R = Elementary.Rfun`, `𝔖 = Elementary.singSeries`.

Bridges (M5e critic (c), K3):
* `lam_eq`: `λ = 667/1250` (the `λ` of `Elementary.V` in `PropKstar_analytic`).
* `Vterm_eq_sq`: `(R(n) − n𝔖(n))² e^{−2n/(λN)} = (R(n)rⁿ − n𝔖(n)rⁿ)²` (`(e^{−nν})² = e^{−2n/(λN)}`);
  `V_hasSum`: the series `V(N)` has sum `V(N)` (no `tsum = 0` junk); `V_hasSum_int`: the same over `n ∈ ℤ` with the
  indicator `1 ≤ n` (the index form of Lemma 4.1, `P1_parseval_Mfun`).
* `card_Aq`: `#𝒜_q = φ(q)`.
* `exp_nu_comm`, `ratCast_div`: the two spellings of K3.
* `Xvar_formula` (Lemma `lem:P4a`(1), second formula): `P2_5_cross` with `G = E` and `lemmaA1`, with
  `F_{χ₀}(Y) = f_{χ₀}(Y) − Y^{−1}` written `fchi 1 Y − Y⁻¹` (`Fbar 1`).

Definitions: `Ivar = I = ∫₀¹|E|²`, `A1var = A₁ = ∫₀¹|f|²`, `A2var = A₂ = ∫₀¹|𝔐|²`, `Xvar = 𝒳 = ∫₀¹ E 𝔐̄`,
`Jvar = 𝕁 = ∫₀¹|E|²|𝔐|²`, `mcoef N n = m(n) = (𝔐²)^(n)`, `Bterm`, `Bvar = B = Σ_{n≥1}|m(n) − n𝔖(n)rⁿ|²`.
No hypothesis (GRH, D1, D2, L11 not used).
-/
import Goldbach.Elementary.Chebyshev
import Goldbach.Analytic.CoresA1
import Goldbach.Analytic.CoreIntegrals

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic
open scoped ArithmeticFunction.vonMangoldt

/-! ## Bridges -/

/-- `λ = 667/1250`. -/
theorem lam_eq : lam = 667 / 1250 := rfl

/-- K3: `e^{−(ν n)} = e^{−(n ν)}`. -/
theorem exp_nu_comm (N n : ℝ) : Real.exp (-(nu N * n)) = Real.exp (-(n * nu N)) := by rw [mul_comm]

/-- K3: `((a/q : ℚ) : ℝ) = a/q`. -/
theorem ratCast_div (a q : ℕ) : ((((a : ℚ) / q : ℚ)) : ℝ) = (a : ℝ) / q := by push_cast; ring

/-- `#𝒜_q = φ(q)`. -/
theorem card_Aq (q : ℕ) : ((Finset.range q).filter (fun a => a.Coprime q)).card = Nat.totient q := by
  rw [Nat.totient]
  congr 1
  exact Finset.filter_congr (fun a _ => Nat.coprime_comm)

/-- **V bridge**: `(R(n) − n𝔖(n))² e^{−2n/(λN)} = (R(n)rⁿ − n𝔖(n)rⁿ)²`, `rⁿ = e^{−nν}`, `λ = 667/1250`. -/
theorem Vterm_eq_sq (N : ℝ) (n : ℕ) :
    Elementary.Vterm (667 / 1250) N n =
      (Elementary.Rfun n * Real.exp (-((n : ℝ) * nu N)) -
        n * Elementary.singSeries n * Real.exp (-((n : ℝ) * nu N))) ^ 2 := by
  unfold Elementary.Vterm nu
  rw [← sub_mul, mul_pow, lam_eq]
  congr 1
  rw [sq, ← Real.exp_add]
  congr 1
  ring

/-- `V(N)` is the sum of its (convergent) series. -/
theorem V_hasSum {N : ℝ} (hN : 0 < N) :
    HasSum (Elementary.Vterm (667 / 1250) N) (Elementary.V (667 / 1250) N) :=
  (Elementary.Vterm_summable (by norm_num) hN).hasSum

/-- `V(N)` over `n ∈ ℤ` with the indicator `1 ≤ n` (index form of Lemma 4.1). -/
theorem V_hasSum_int {N : ℝ} (hN : 0 < N) :
    HasSum (fun n : ℤ => if 1 ≤ n then Elementary.Vterm (667 / 1250) N n.toNat else 0)
      (Elementary.V (667 / 1250) N) := by
  refine hasSum_int_of_nonneg_support (fun k hk => if_neg (by omega)) ((V_hasSum hN).congr_fun fun n => ?_)
  by_cases h : 1 ≤ (n : ℤ)
  · simp only [if_pos h, Int.toNat_natCast]
  · have : n = 0 := by omega
    subst this
    simp only [if_neg h, Elementary.Vterm_zero]

/-! ## The quantities of §8 -/

/-- `I = ∫₀¹ |E|²`. -/
def Ivar (N : ℝ) : ℝ := ∫ α in (0 : ℝ)..1, ‖Efun N α‖ ^ 2

/-- `A₁ = ∫₀¹ |f|²` (`= Σ Λ(n)² r^{2n}`, `A1var_hasSum`). -/
def A1var (N : ℝ) : ℝ := ∫ α in (0 : ℝ)..1, ‖fGen N α‖ ^ 2

/-- `A₂ = ∫₀¹ |𝔐|²`. -/
def A2var (N : ℝ) : ℝ := ∫ α in (0 : ℝ)..1, ‖Farey.Mfun N α‖ ^ 2

/-- `𝒳 = ∫₀¹ E 𝔐̄`. -/
def Xvar (N : ℝ) : ℂ := ∫ α in (0 : ℝ)..1, Efun N α * (starRingEnd ℂ) (Farey.Mfun N α)

/-- `𝕁 = ∫₀¹ |E|² |𝔐|²`. -/
def Jvar (N : ℝ) : ℝ := ∫ α in (0 : ℝ)..1, ‖Efun N α‖ ^ 2 * ‖Farey.Mfun N α‖ ^ 2

/-- `m(n) = (𝔐²)^(n)`. -/
def mcoef (N : ℝ) (n : ℤ) : ℂ := fourierCoeffOn (zero_lt_one' ℝ) (fun α => Farey.Mfun N α ^ 2) n

/-- The `n`-th term of `B`: `|m(n) − n𝔖(n)rⁿ|²` for `n ≥ 1`, `0` for `n = 0`. -/
def Bterm (N : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ n then
    ‖mcoef N n - ((n * Elementary.singSeries n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ)‖ ^ 2
  else 0

/-- `B = Σ_{n≥1} |m(n) − n𝔖(n)rⁿ|²` (convergent: `Bterm_summable`). -/
def Bvar (N : ℝ) : ℝ := ∑' n : ℕ, Bterm N n

/-- `A₁ = Σ Λ(n)² r^{2n}` (`parseval_fGen`). -/
theorem A1var_hasSum {N : ℝ} (hN : 0 < lam * N) :
    HasSum (fun n : ℕ => Λ n ^ 2 * Real.exp (-(2 * (n : ℝ) * nu N))) (A1var N) :=
  parseval_fGen hN

/-! ## Lemma `lem:P4a`(1), the formula for `𝒳` -/

/-- **Lemma `lem:P4a`(1), second formula** (`N ≥ N_*`): `𝒳 = Σ_{q≤Q} μ(q)/φ(q) ∫_{|β|≤δ_q} Ȳ^{−1}[μ(q)F_{χ₀}(Y) + Θ^Σ_q(Y)]`,
`F_{χ₀}(Y) = f_{χ₀}(Y) − Y^{−1}` (`P2_5_cross` with `G = E`, `lemmaA1`). -/
theorem Xvar_formula {N : ℝ} (hN : Nst ≤ N) :
    Xvar N =
      ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
        ∫ β in (-Farey.delta (Qn N) q)..(Farey.delta (Qn N) q), ((starRingEnd ℂ) (Farey.Yb N β))⁻¹ *
          (((ArithmeticFunction.moebius q : ℤ) : ℂ) *
              (fchi (1 : DirichletCharacter ℂ q) (Farey.Yb N β) - (Farey.Yb N β)⁻¹) +
            ThetaSigma q (Farey.Yb N β)) := by
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  unfold Xvar
  rw [Farey.P2_5_cross hlamp hQ (Efun_periodic N) (intervalIntegrable_Efun hlamp hQ 0 1)]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
  have hqQ : q ≤ Qn N := (Finset.mem_Icc.1 hq).2
  haveI : NeZero q := ⟨by omega⟩
  congr 1
  refine intervalIntegral.integral_congr fun β hβ => ?_
  have hd0 := Farey.delta_pos (by omega : 1 ≤ Qn N) hq1
  have hβ' := Farey.mem_uIcc_abs hd0.le hβ
  have hsum : ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Efun N ((((a : ℚ) / q : ℚ) : ℝ) + β) =
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Efun N ((a : ℝ) / q + β) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ratCast_div]
  push_cast at hsum ⊢
  rw [hsum, lemmaA1 hN hqQ hβ']
  unfold Fbar
  rw [if_pos rfl, inv_one]

end

end Goldbach.Analytic.LowOrder
