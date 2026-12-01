import Mathlib
import Goldbach.Basic

/-!
# Named hypotheses of Theorem A (Phase 5, step 1)

Named hypotheses of the formal statements of Theorem A, besides `GRHHyp` (they are hypotheses of the
statement, never axioms). Main formal statement (definitions.md Sürüm 1.4a): `Goldbach.TheoremA_used`, with
the two named hypotheses `D1_used` (below) and `D2_BW`. The source-faithful form of D1, `D1_BMOR`, is a
hypothesis only of `TheoremA_final`, `CorollaryC_final`, which are derived from the `_used` statements by
`D1_BMOR_imp_D1_used`. (definitions.md Versions 0.8 and 0.9: the original two named hypotheses were
`D1_BMOR`, `D2_BW`; Sürüm 1.4 replaced `D1_BMOR` by `D1_used` in the proof chain.)

* `D1_BMOR` — Bennett, Martin, O'Bryant, Rechnitzer, *Counting zeros of Dirichlet
  L-functions*: **Theorem 1.1 as stated in arXiv:2005.02989v1** (published as Math. Comp. 90
  (2021) 1455–1482, DOI 10.1090/mcom/3599; journal constants not compared);
* `D2_BW` — Bellotti, Wong, *Improved estimates for the argument and zero-counting function of
  the Riemann zeta-function*: **Theorem 1.1, second estimate, as stated in
  arXiv:2412.15470v2** (published Math. Comp., DOI 10.1090/mcom/4133; journal constants
  DOĞRULANMADI).

**Sürüm 1.4 (definitions.md).** The main chain (Proposition K̄*, the explicit formula, the zero
majorants) assumes the weaker named hypothesis `D1_used` (upper half for every `ℓ`, lower half only
for `ℓ > 1.567`, no `χ(−1)`), and `D1_BMOR_imp_D1_used : D1_BMOR → D1_used` is proved below.
`D1_BMOR` (the restriction to primitive characters of [BMOR, Thm 1.1]) stays as the statement
faithful to the source; it is the hypothesis of `TheoremA_final`, `CorollaryC_final` only (Sürüm 1.4a: the
main formal statements `TheoremA_used`, `CorollaryC_used` assume `D1_used`).

The numerical verification of binary Goldbach up to `4·10^18` (Oliveira e Silva, Herzog,
Pardi, Math. Comp. 83 (2014) 2033–2060) is the named hypothesis `BinaryGoldbachUpTo`, used only
by Corollary C (definitions.md Version 0.2).

Decimal constants of the sources are written as exact rationals:
`1.567 = 1567/1000`, `0.22737 = 22737/100000`, `0.5 = 1/2`,
`0.11200 = 14/125`, `0.12567 = 12567/100000`, `3.77417 = 377417/100000`.
`e` is `Real.exp 1`, `π` is `Real.pi`, `log` is `Real.log` (natural logarithm).

## Multiplicity

Zeros are counted with multiplicity by Mathlib's `analyticOrderNatAt f ρ` (the order of
vanishing of the analytic function `f` at `ρ`, `Mathlib/Analysis/Analytic/Order.lean`).
For a primitive character `χ` of modulus `q > 1`, `χ ≠ 1`, so `DirichletCharacter.LFunction χ`
is entire (`DirichletCharacter.differentiable_LFunction`); `riemannZeta` is holomorphic on
`ℂ \ {1}`, in particular on the open strip `0 < re s < 1`. In both cases the function is not
identically zero, hence at every zero `ρ` in the strip `analyticOrderNatAt f ρ` is the usual
multiplicity (a positive integer). For `L(s, χ)` (entire) the zeros in a compact rectangle are
finitely many. For `ζ` the compact rectangle `0 ≤ re s ≤ 1`, `0 ≤ im s ≤ T` (the closure of
`bwZeroSet T`) contains the pole `s = 1`, where `ζ` is not holomorphic, so the
identity-theorem argument does not apply there directly: the finiteness proof for
`bwZeroSet T` must treat the pole separately (e.g. use `(s − 1) ζ(s)`, which is entire, or
`ζ(s) ≠ 0` near `s = 1`).

The count is the finite sum `∑ᶠ ρ ∈ S, analyticOrderNatAt f ρ` over the zero set `S`.
Mathlib convention: `finsum` over an infinite support is `0`; this case does not occur here
(finiteness above), but proving the finiteness is part of any later use of the hypotheses
(Phase 5, see `code/lean/FAZ5_PLAN.md`).
-/

namespace Goldbach

open Complex

/-! ## Zero-counting functions -/

/-- The zero set counted by Bennett–Martin–O'Bryant–Rechnitzer: zeros `ρ = β + iγ` of
`L(s, χ)` with `0 < β < 1` and `|γ| ≤ T` (two-sided, equality included).

Source, §1 after eq. (1.2), verbatim: "We write N(T,χ) for the standard counting function for
zeros of L(s,χ) with 0<β<1 and |γ|≤T." -/
def bmorZeroSet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T ∧ DirichletCharacter.LFunction χ ρ = 0}

/-- `N(T, χ)` of [BMOR, §1]: the number of zeros of `L(s, χ)` (Mathlib's
`DirichletCharacter.LFunction χ`) with `0 < β < 1`, `|γ| ≤ T`, counted with multiplicity
(multiplicity = `analyticOrderNatAt`; see the module docstring). Source: "counted with
multiplicity if there are any multiple zeros" (§1). -/
noncomputable def zeroCountL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ bmorZeroSet χ T, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ

/-- The zero set counted by Bellotti–Wong: zeros `ρ = β + iγ` of `ζ` with `0 < β < 1` and
`0 < γ ≤ T` (one-sided).

Source (arXiv:2412.15470v2, Introduction), verbatim:
"N(T)=#{ρ∈ℂ | ζ(ρ)=0, 0<β<1, 0<γ≤T} for T>0." -/
def bwZeroSet (T : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ T ∧ riemannZeta ρ = 0}

/-- `N(T)` of [BW]: the number of zeros of `riemannZeta` with `0 < β < 1`, `0 < γ ≤ T`,
counted with multiplicity (`analyticOrderNatAt`; see the module docstring). -/
noncomputable def zeroCountZeta (T : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ bwZeroSet T, analyticOrderNatAt riemannZeta ρ

/-- `ℓ = log(q(T+2)/(2π))` of [BMOR, Theorem 1.1]. -/
noncomputable def bmorEll (q : ℕ) (T : ℝ) : ℝ :=
  Real.log ((q : ℝ) * (T + 2) / (2 * Real.pi))

/-! ## D1: Bennett–Martin–O'Bryant–Rechnitzer, Theorem 1.1 -/

/-- **`D1_BMOR`** = the restriction to primitive characters of [BMOR, Thm 1.1], as stated in
arXiv:2005.02989v1 (published as Math. Comp. 90 (2021) 1455–1482; journal constants not compared):
M. A. Bennett, G. Martin, K. O'Bryant, A. Rechnitzer, *Counting zeros of Dirichlet L-functions*,
Math. Comp. 90 (2021), no. 329, 1455–1482, DOI 10.1090/mcom/3599; arXiv:2005.02989v1, §1,
Theorem 1.1 (TeX lines 170–176, `state/literature.md` Tur 15).

Since definitions.md Sürüm 1.4 this is **not** a hypothesis of the main chain: the main chain
assumes the weaker `D1_used` below, and `D1_BMOR_imp_D1_used` proves `D1_BMOR → D1_used`.
`D1_BMOR` is kept as the text faithful to the source; it is a hypothesis of `TheoremA_final`,
`CorollaryC_final` (statements unchanged) and, through the bridge, of nothing else in the chain.

Source statement (arXiv v1, §1):
"Let χ be a character with conductor q>1 and let T≥5/7. Set ℓ := log(q(T+2)/(2π)).
If ℓ≤1.567, then N(T,χ)=0. If ℓ>1.567, then
|N(T,χ) − ((T/π) log(qT/(2πe)) − χ(−1)/4)| ≤ 0.22737ℓ + 2 log(1+ℓ) − 0.5."
Here N(T,χ) counts zeros of L(s,χ) with 0<β<1, |γ|≤T, with multiplicity (`zeroCountL`).

Formalisation choices (line by line):
* "character with conductor q>1": a primitive character `χ` of modulus `q`
  (`χ.IsPrimitive`, i.e. `conductor χ = q`) with `1 < q`. This is the source statement
  specialised to primitive characters (for them conductor = modulus), hence implied by it.
  Imprimitive characters are not included; the source reduces them to the inducing primitive
  character via `Z(χ) = Z(χ*)` (§1), and the Lean proof must do the same reduction.
* "T ≥ 5/7": `5/7 ≤ T`, `T : ℝ`.
* `ℓ`: `bmorEll q T = Real.log (q * (T + 2) / (2 * Real.pi))`.
* "1.567": `1567/1000`; "0.22737": `22737/100000`; "0.5": `1/2`; `e = Real.exp 1`.
* `χ(−1)` is the complex value `χ (-1)` (`-1 : ZMod q`); the absolute value of the source is
  the complex norm of the difference, which is the real absolute value because
  `χ(−1) = ±1`. No use is made of `χ(−1) ∈ {±1}` in the statement. -/
def D1_BMOR : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → 1 < q →
    ∀ T : ℝ, 5 / 7 ≤ T →
      (bmorEll q T ≤ 1567 / 1000 → zeroCountL χ T = 0) ∧
      (1567 / 1000 < bmorEll q T →
        ‖((zeroCountL χ T : ℝ) : ℂ) -
            ((((T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) : ℝ) : ℂ)
              - χ (-1) / 4)‖
          ≤ 22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2)

/-! ## D1_used: the weakest form of D1 used by the proof (definitions.md Sürüm 1.4) -/

/-- **`D1_used`** — the form of (D1) that the main chain assumes (definitions.md Sürüm 1.4;
`reviews/20261127-2320-critic.md` C1, (b)). For χ primitive mod `q > 1` and `T ≥ 5/7`, with
`ℓ = bmorEll q T`, `M_q(T) = (T/π) log(qT/(2πe))`, `𝓔(ℓ) = 0.22737ℓ + 2 log(1+ℓ) − 0.5`:
* (upper half, every `ℓ`) `N(T,χ) ≤ max(0, M_q(T) + 1/4 + 𝓔(ℓ))`;
* (lower half, only for `ℓ > 1.567`) `M_q(T) − 1/4 − 𝓔(ℓ) ≤ N(T,χ)`.
The upper half does not depend on the threshold `1.567` nor on the sign of `χ(−1)`; the lower
half keeps the guard `ℓ > 1.567` (without it the statement is false: `q = 3`, `T = 5/7`,
`χ₋₃`, `N = 0`, `M_3(5/7) ≈ −0.472`, `𝓔 ≈ 0.020`). It follows from `D1_BMOR`
(`D1_BMOR_imp_D1_used`). -/
def D1_used : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → 1 < q →
    ∀ T : ℝ, 5 / 7 ≤ T →
      ((zeroCountL χ T : ℝ) ≤
        max 0 ((T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) + 1 / 4 +
          (22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2))) ∧
      (1567 / 1000 < bmorEll q T →
        (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) - 1 / 4 -
            (22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2) ≤
          (zeroCountL χ T : ℝ))

/-- **`D1_BMOR → D1_used`** (definitions.md Sürüm 1.4, item 3). For `ℓ ≤ 1.567` the source gives
`N = 0 ≤ max(0, ·)`; for `ℓ > 1.567` the real part of the source inequality gives
`|N − (M_q − Re χ(−1)/4)| ≤ 𝓔(ℓ)`, and `|Re χ(−1)| ≤ ‖χ(−1)‖ ≤ 1` gives both halves. -/
theorem D1_BMOR_imp_D1_used : D1_BMOR → D1_used := by
  intro hD1 q _ χ hχ hq T hT
  set M : ℝ := (T / Real.pi) * Real.log ((q : ℝ) * T / (2 * Real.pi * Real.exp 1)) with hM
  set E : ℝ := 22737 / 100000 * bmorEll q T + 2 * Real.log (1 + bmorEll q T) - 1 / 2 with hE
  have key : 1567 / 1000 < bmorEll q T →
      M - 1 / 4 - E ≤ (zeroCountL χ T : ℝ) ∧ (zeroCountL χ T : ℝ) ≤ M + 1 / 4 + E := by
    intro hℓ
    have h := (hD1 q χ hχ hq T hT).2 hℓ
    set z : ℂ := ((zeroCountL χ T : ℝ) : ℂ) - (((M : ℝ) : ℂ) - χ (-1) / 4) with hz
    have hre : z.re = (zeroCountL χ T : ℝ) - (M - (χ (-1)).re / 4) := by
      simp [hz]
    have h1 : |(zeroCountL χ T : ℝ) - (M - (χ (-1)).re / 4)| ≤ E := by
      rw [← hre]; exact le_trans (Complex.abs_re_le_norm z) h
    have hc : |(χ (-1)).re| ≤ 1 :=
      le_trans (Complex.abs_re_le_norm _) (DirichletCharacter.norm_le_one χ (-1))
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 hc
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  refine ⟨?_, fun hℓ => (key hℓ).1⟩
  by_cases hℓ : bmorEll q T ≤ 1567 / 1000
  · rw [(hD1 q χ hχ hq T hT).1 hℓ]; simp
  · push Not at hℓ
    exact le_max_of_le_right (key hℓ).2

/- Lean round 1.4a (critic `reviews/20261128-0140-critic.md` (d)): the former coercion
`instCoeD1BMORD1used : Coe D1_BMOR D1_used` was removed; `Goldbach.Analytic.summable_Zchi` now takes `D1_used`.
`D1_BMOR` is used only through the explicit bridge `D1_BMOR_imp_D1_used`. -/

/-! ## D2: Bellotti–Wong, Theorem 1.1 (second estimate) -/

/-- **Named hypothesis D2** = Theorem 1.1, second estimate, as stated in arXiv:2412.15470v2
(published Math. Comp., DOI 10.1090/mcom/4133; journal constants DOĞRULANMADI):
C. Bellotti, P.-J. Wong,
*Improved estimates for the argument and zero-counting function of the Riemann
zeta-function*, Math. Comp. (online 2025-11-14), DOI 10.1090/mcom/4133; arXiv:2412.15470v2
(7 July 2025), Theorem 1.1.

Verbatim statement (arXiv v2): "For every T≥e, we have
|N(T) − (T/2π) log(T/(2πe))| ≤ 0.10076 log T + 0.24460 log log T + 8.08344
and |N(T) − (T/2π) log(T/(2πe))| ≤ 0.11200 log T + 0.12567 log log T + 3.77417,
where the first estimate becomes sharper than the second one for T≥exp(447.981)."
Only the **second** estimate is used. N(T) = #{ρ : ζ(ρ)=0, 0<β<1, 0<γ≤T}, with
multiplicity (`zeroCountZeta`). The constant 7/8 of the Riemann–von Mangoldt formula is
already inside 3.77417 (BW (3.14), (5.1)); it is **not** added.

Constants: `0.11200 = 14/125`, `0.12567 = 12567/100000`, `3.77417 = 377417/100000`;
`e = Real.exp 1`. Version note: the values are those of arXiv v2; the journal version's second
estimate is DOĞRULANMADI (not verified) in `state/literature.md` (Tur 11). -/
def D2_BW : Prop :=
  ∀ T : ℝ, Real.exp 1 ≤ T →
    |(zeroCountZeta T : ℝ) - T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))|
      ≤ 14 / 125 * Real.log T + 12567 / 100000 * Real.log (Real.log T) + 377417 / 100000

/-! ## Numerical verification of binary Goldbach (Corollary C only) -/

/-- **Named hypothesis for Corollary C**: every even `n` with `4 ≤ n ≤ N` is a sum of two
primes.

Used with `N = 4·10^18`, the range of the computation of T. Oliveira e Silva, S. Herzog,
S. Pardi, *Empirical verification of the even Goldbach conjecture and computation of prime
gaps up to 4·10^18*, Math. Comp. 83 (2014), 2033–2060, DOI 10.1090/S0025-5718-2013-02787-1. **Caveat (definitions.md Version 0.2,
limits.md L1):** the test was run up to `4·10^18`, but the independent double check covers
only `n ≤ 4·10^17`; the range `(4·10^17, 4·10^18]` rests on a single computation. Lean does
not (and cannot) recompute it; it enters only as this hypothesis, never as an axiom.
Theorem A does not use it. -/
def BinaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ N → Even n → IsSumOfTwoPrimes n

end Goldbach
