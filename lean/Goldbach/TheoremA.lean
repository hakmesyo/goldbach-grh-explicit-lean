import Mathlib
import Goldbach.Basic
import Goldbach.Hypotheses
import Goldbach.Cert.Prototype

/-!
# Theorem A and Corollary C — final statements (Phase 5, step 1; constant: Sürüm 1.5)

Statements (`def … : Prop`) and the reductions between them; no proof of Theorem A in this file.
**Main formal statement (definitions.md Sürüm 1.4a): `TheoremA_used`** (and `CorollaryC_used`), with the
named hypotheses `GRHHyp`, `D1_used`, `D2_BW` (`CorollaryC_used`: also `BinaryGoldbachUpTo (4·10^18)`).
Both are proved in Lean: `Goldbach.Analytic.LowOrder.theoremA_used_holds : TheoremA_used` and
`Goldbach.Analytic.LowOrder.corollaryC_used_holds : CorollaryC_used` (`Analytic/Montage.lean`); the same
statements written out explicitly are `Goldbach.Final.final_theoremA`, `Goldbach.Final.final_corollaryC`
(`Final.lean`). The proof: the analytic statement of Proposition K̄* gives Theorem A by
`Goldbach.Elementary.theoremA_used_of_propKstar : PropKstar_analytic → TheoremA_used`
(`Elementary/Chebyshev.lean`, Phase 5 step 3; the P7 chain (a), (a′), (b), (c), (d) is proved there), and
`PropKstar_analytic` itself is proved in Lean as `Goldbach.Analytic.LowOrder.propKstar_analytic_holds`
(`Analytic/Montage.lean`: `lem:sharpmaj` (2)–(4) from `lem:P4a`, `lem:P4e`, `lem:P4b`, assembled with
`lem:P4c`; the hypotheses of `PropKstar_analytic` are only `GRHHyp`, `D1_used`, `D2_BW`).
`TheoremA_final`, `CorollaryC_final` (hypothesis `D1_BMOR`, the source-faithful form of [BMOR, Thm 1.1]) are
kept with unchanged text and are derived from the `_used` statements by `D1_BMOR_imp_D1_used`
(`theoremA_final_of_used`, `corollaryC_final_of_used`).

Constants (definitions.md Sürüm 1.5, user decision 2026-12-01):
* `C = 311 / 100 = 3.11`. Reason: with the (i+) form of Lemma U (`code/notes/S1_iplus_lemma.md`; definitions.md
  Sürüm 1.5/1.5a), the boxed formula with every ingredient certified in Lean is
  `≤ 776861545863/250000000000 = 3.107446183452` (`Goldbach.Cert.Sharp.C_le_C_I`, `Cert/Compose.lean`), hence
  `≤ 311/100` (`Goldbach.Cert.Sharp.C_le_C_A`).
  **Sürüm 1.3 (geçersiz, Sürüm 1.5):** `C = 22/5 = 4.4` (`C_A_v13`): with the sharp zero-sum majorant A6♮ and
  Lemma U♮ (`code/notes/lemmas_4c_part4.md`), the full-precision computation
  (`results/4d_C_A6sharp/20261127-153308/metrics.json`, `result.C_rational_upper`) gave
  `2174143521563/500000000000 = 4.348287043126` (`C_A6sharp_le_C_A_v13`), the coarsest Lean-compatible scenario
  (`A6sharp_extra.scenarios.composite_coarse_lemma."A6sharp@new_selected"`) gave
  `870261034683/200000000000 = 4.351305173415` (`C_A6sharp_coarse_le_C_A_v13`); both are stated against `C_A_v13`.
  **Sürüm 1.1 (geçersiz, Sürüm 1.3):** `C = 513/100 = 5.13` (`C_A_v11`), with `κ = 937/2000` and `a₀` of
  Lemma U (Rev. 1). **Sürüm 1.0 (geçersiz, Sürüm 1.1):** `C = 51222/10000 = 5.1222`.
* `k = 3`,
* `X₀ = 4 · 10^18`.

Hypotheses — hypotheses of the statement, not axioms. `TheoremA_used` (Sürüm 1.4a): `GRHHyp`, `D1_used`
(the weaker form of [BMOR, Thm 1.1] used by the proof, Sürüm 1.4), `D2_BW`. `TheoremA_final` (Versions 0.8,
0.9): `GRHHyp`, `D1_BMOR`, `D2_BW`. The Hadamard identity is not a hypothesis (Version 0.9).
Paper sentence: "The formal statement assumes GRH and, as named hypotheses, the explicit
zero-counting theorems [BMOR, Thm 1.1] (in the weaker form D1′ that the proof uses) and [BW, Thm 1.1]."

The parameter conditions (C1)–(C7) of `code/notes/lemmas_4c_part3.md` §9.2 concern the fixed
parameters `b = 207/50, λ = 667/1250, κ = 3773/10000, N_* = 64670000000000, X₀ = 4·10^18` (Sürüm 1.3;
Sürüm 1.1 (geçersiz): `κ = 937/2000`); they do
not appear in the statement. Where each is proved (all collected in
`Goldbach.Cert.Estar.propKstar_numeric_full`, `Cert/Close2d.lean`):
* (C1)–(C4), (C7) and (E*)(i): in Lean (`Goldbach.Cert.Sharp.cond_*`, `Cert/Compose.lean`);
* (C6) = (E*)(ii) for the final inputs, with its (X6) consequence `K(N) ≤ K⁺_*` (`N ≥ N_*`): in Lean
  (`Goldbach.Cert.Estar.propKstar_numeric`, `Cert/Close2c.lean`);
* (C5): in Lean as `Goldbach.Cert.Box.G_D1`, `Goldbach.Cert.Box.G_zeta` (`Cert/BoxN0.lean`;
  `n₁ = 1/π`, `n₀^∨ := max(n₀^{D1}, n₀^ζ)` is a definition), only for the majorant functions
  `NplusD1`, `NplusZeta`; that D1 (`D1_used`), D2 give `N ≤ N⁺` for these majorants (part 1 P3d) is proved
  in Lean stand-alone (`Goldbach.Analytic.zeroCountL_le_NplusD1`, `Goldbach.Analytic.zeroCountZeta_le_NplusZeta`,
  `Analytic/ZeroMajorants.lean`, M4); Proposition K̄* itself is proved in Lean (`propKstar_analytic_holds`,
  `Analytic/Montage.lean`) from `GRHHyp`, `D1_used`, `D2_BW` alone;
* `C₂⁻ ≤ C₂` (P5(c)): in Lean, `Goldbach.Elementary.C2m_le_C2` (`Elementary/SingularSeries.lean`);
* the `P = 10^4` majorant inequalities for `c_{8b}, c_{1/2}, c_T, c_g` (Lemma `lem:A4`(e); finite-to-infinite
  Euler products) that justify evaluating `K⁺_*` with these majorants: in Lean,
  `Goldbach.Elementary.c8b_le_c8bP`, `chalf_le_chalfP`, `cT_le_cTP`, `cg_le_cgP`
  (`Elementary/EulerMajorants.lean`, M6a; bridges `c8b_le_cert`, … at `P = 10^4`).
The composition of these pieces with P5–P7 into Theorem A is in Lean:
`Goldbach.Elementary.theoremA_used_of_propKstar` (`Elementary/Chebyshev.lean`; `theoremA_of_propKstar` for
`TheoremA_final`), and with `propKstar_analytic_holds` it gives `theoremA_used_holds`.
-/

namespace Goldbach

/-- The constant `C` of Theorem A: `311 / 100 = 3.11` (definitions.md Sürüm 1.5, user decision 2026-12-01). The
boxed formula certified in Lean is `≤ 776861545863/250000000000 = 3.107446183452` (`Goldbach.Cert.Sharp.C_le_C_I`),
hence `≤ C_A` (`Goldbach.Cert.Sharp.C_le_C_A`).
Sürüm 1.3 (geçersiz, Sürüm 1.5): `C_A = 22/5` (kept as `C_A_v13`).
Sürüm 1.1 (geçersiz, Sürüm 1.3): `C_A = 513/100` (kept as `C_A_v11`).
Sürüm 1.0 (geçersiz, Sürüm 1.1): `C_A = 51222/10000`. -/
noncomputable def C_A : ℝ := 311 / 100

/-- **Sürüm 1.3 (geçersiz, Sürüm 1.5).** The former constant of Theorem A, `22/5 = 4.4` (definitions.md Sürüm 1.3,
user decision 2026-11-27). Kept only so that the Sürüm 1.3 measurement lemmas below stay true statements about the
constant they were made for. -/
noncomputable def C_A_v13 : ℝ := 22 / 5

/-- **Sürüm 1.1 (geçersiz, Sürüm 1.3).** The former constant of Theorem A, `513/100 = 5.13` (definitions.md
Sürüm 1.1, user decision 2026-11-26). Kept only so that the Sürüm 1.1 lemmas below stay true statements
about the constant they were proved for. -/
noncomputable def C_A_v11 : ℝ := 513 / 100

/-- `X₀ = 4 · 10^18` (metrics.json → `result.selected_parameters.X0`). -/
def X0_A : ℕ := 4 * 10 ^ 18

/-- **Theorem A (source-faithful form).** Assume GRH for all Dirichlet L-functions (`GRHHyp`) and
the named hypotheses D1 = [BMOR, Thm 1.1] restricted to primitive characters (`D1_BMOR`) and
D2 = [BW, Thm 1.1, second estimate] (`D2_BW`). Then for every integer `X ≥ 4·10^18`,
`E(X) ≤ (311/100) · √X · (log X)^3`,
where `E X = #{n | 4 ≤ n ≤ X, n even, n not a sum of two primes}` (`Goldbach.E`).

Paper statement: "Under GRH, for every X ≥ X₀, E(X) ≤ C X^{1/2} (log X)^3", with `C = 3.11`, `k = 3`,
`X₀ = 4·10^18` (definitions.md Sürüm 1.5; in the formal statement D1, D2 are named hypotheses, Sürüm 1.2).
Reason for `C = 3.11`: with the (i+) form of Lemma U the boxed formula certified in Lean is
`≤ 776861545863/250000000000 = 3.107446183452` (`Goldbach.Cert.Sharp.C_le_C_I`), hence `≤ 311/100`
(`Goldbach.Cert.Sharp.C_le_C_A`).
Sürüm 1.3 (geçersiz, Sürüm 1.5): the constant was `22/5 = 4.4`.
Sürüm 1.1 (geçersiz, Sürüm 1.3): the constant was `513/100 = 5.13`.
Sürüm 1.0 (geçersiz, Sürüm 1.1): the constant was `51222/10000 = 5.1222`.
Sürüm 1.4a: the main formal statement is `TheoremA_used` (hypothesis `D1_used` in place of `D1_BMOR`, same
conclusion); this statement follows from it by `theoremA_final_of_used`. -/
def TheoremA_final : Prop :=
  GRHHyp → D1_BMOR → D2_BW →
    ∀ X : ℕ, 4 * 10 ^ 18 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3

/-- **Corollary C (final statement).** Under the hypotheses of Theorem A and the named
hypothesis `BinaryGoldbachUpTo (4 * 10^18)` (numerical verification of Oliveira e Silva,
Herzog, Pardi 2014; **tested up to 4·10^18, independent double check only up to 4·10^17**,
definitions.md Version 0.2, limits.md L1), the bound of Theorem A,
`E(X) ≤ (311/100) · √X · (log X)^3` (`C = 3.11`, definitions.md Sürüm 1.5; Sürüm 1.3 (geçersiz, Sürüm 1.5):
`4.4`; Sürüm 1.1 (geçersiz, Sürüm 1.3): `5.13`; Sürüm 1.0 (geçersiz): `5.1222`), holds for every `X ≥ 4`.
Since `X₀ = 4·10^18`, the two ranges `[4, 4·10^18]` and `[4·10^18, ∞)` cover all `X ≥ 4`. -/
def CorollaryC_final : Prop :=
  GRHHyp → D1_BMOR → D2_BW → BinaryGoldbachUpTo (4 * 10 ^ 18) →
    ∀ X : ℕ, 4 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3

/-- Consistency of the two statement forms: `TheoremA_final` is `TheoremA_statement` of
`Goldbach.Basic` with `C = C_A`, `k = 3`, `X₀ = X0_A`, with the additional hypotheses D1, D2
(a weaker statement). -/
theorem theoremA_final_iff :
    TheoremA_final ↔
      (GRHHyp → D1_BMOR → D2_BW → ∀ X : ℕ, X0_A ≤ X →
        (E X : ℝ) ≤ C_A * Real.sqrt X * (Real.log X) ^ 3) := Iff.rfl

/-- If every even `n ∈ [4, N]` is a sum of two primes, then `E X = 0` for `X ≤ N`. -/
theorem E_eq_zero_of_binaryGoldbachUpTo {N X : ℕ} (h : BinaryGoldbachUpTo N) (hX : X ≤ N) :
    E X = 0 := by
  unfold E goldbachExceptions
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn hne
  rcases Finset.mem_Icc.1 hn with ⟨h4, hnX⟩
  exact hne.2 (h n h4 (le_trans hnX hX) hne.1)

/-- **Reduction: Theorem A ⇒ Corollary C** (fully proved, no `sorry`). For `X < 4·10^18` the
hypothesis `BinaryGoldbachUpTo (4·10^18)` gives `E X = 0 ≤ C √X (log X)^3`; for
`X ≥ 4·10^18` Theorem A applies. -/
theorem corollaryC_of_theoremA : TheoremA_final → CorollaryC_final := by
  intro hA hG hD1 hD2 hBG X hX
  by_cases hX0 : 4 * 10 ^ 18 ≤ X
  · exact hA hG hD1 hD2 X hX0
  · have hE : E X = 0 := E_eq_zero_of_binaryGoldbachUpTo hBG (by omega)
    rw [hE, Nat.cast_zero]
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hsq : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg (by norm_num) hsq) (pow_nonneg hlog 3)

/-! ## Sürüm 1.4a: the main formal statements with `D1_used` -/

/-- **Theorem A (main formal statement, definitions.md Sürüm 1.4a).** Assume GRH for all Dirichlet
L-functions (`GRHHyp`), the named hypothesis `D1_used` (the form of [BMOR, Thm 1.1] used by the proof: for χ
primitive mod `q > 1` and `T ≥ 5/7`, `N(T,χ) ≤ max(0, M_q(T) + 1/4 + 𝓔(ℓ))`, and `M_q(T) − 1/4 − 𝓔(ℓ) ≤ N(T,χ)`
if `ℓ > 1.567`; it follows from [BMOR, Thm 1.1], `D1_BMOR_imp_D1_used`) and D2 = [BW, Thm 1.1, second
estimate] (`D2_BW`). Then for every integer `X ≥ 4·10^18`,
`E(X) ≤ (311/100) · √X · (log X)^3`.
The conclusion and the constant `311/100` are literally those of `TheoremA_final`. -/
def TheoremA_used : Prop :=
  GRHHyp → D1_used → D2_BW →
    ∀ X : ℕ, 4 * 10 ^ 18 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3

/-- **Corollary C (main formal statement, definitions.md Sürüm 1.4a).** Under the hypotheses of
`TheoremA_used` and the named hypothesis `BinaryGoldbachUpTo (4 * 10^18)`, `E(X) ≤ (311/100) · √X · (log X)^3`
for every `X ≥ 4`. The conclusion is literally that of `CorollaryC_final`. -/
def CorollaryC_used : Prop :=
  GRHHyp → D1_used → D2_BW → BinaryGoldbachUpTo (4 * 10 ^ 18) →
    ∀ X : ℕ, 4 ≤ X →
      (E X : ℝ) ≤ 311 / 100 * Real.sqrt X * (Real.log X) ^ 3

/-- Consistency of the statement forms for `TheoremA_used` (the analogue of `theoremA_final_iff`): it is
`TheoremA_statement`-like with `C = C_A`, `k = 3`, `X₀ = X0_A` and the named hypotheses `D1_used`, `D2_BW`. -/
theorem theoremA_used_iff :
    TheoremA_used ↔
      (GRHHyp → D1_used → D2_BW → ∀ X : ℕ, X0_A ≤ X →
        (E X : ℝ) ≤ C_A * Real.sqrt X * (Real.log X) ^ 3) := Iff.rfl

/-- **Reduction: `TheoremA_used ⇒ CorollaryC_used`** (the analogue of `corollaryC_of_theoremA`). -/
theorem corollaryC_used_of_theoremA_used : TheoremA_used → CorollaryC_used := by
  intro hA hG hD1 hD2 hBG X hX
  by_cases hX0 : 4 * 10 ^ 18 ≤ X
  · exact hA hG hD1 hD2 X hX0
  · have hE : E X = 0 := E_eq_zero_of_binaryGoldbachUpTo hBG (by omega)
    rw [hE, Nat.cast_zero]
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hsq : 0 ≤ Real.sqrt X := Real.sqrt_nonneg _
    exact mul_nonneg (mul_nonneg (by norm_num) hsq) (pow_nonneg hlog 3)

/-- **`TheoremA_used ⇒ TheoremA_final`**: the source-faithful statement follows from the main formal statement
by the bridge `D1_BMOR_imp_D1_used` (`Hypotheses.lean`). -/
theorem theoremA_final_of_used : TheoremA_used → TheoremA_final :=
  fun h hG hD1 hD2 => h hG (D1_BMOR_imp_D1_used hD1) hD2

/-- **`CorollaryC_used ⇒ CorollaryC_final`** by the bridge `D1_BMOR_imp_D1_used`. -/
theorem corollaryC_final_of_used : CorollaryC_used → CorollaryC_final :=
  fun h hG hD1 hD2 => h hG (D1_BMOR_imp_D1_used hD1) hD2

/-! ## Sürüm 1.3 (geçersiz, Sürüm 1.5): the constant `C_A_v13 = 22/5` against the A6♮ measurements

The three lemmas below are stated for the Sürüm 1.3 constant `C_A_v13 = 22/5` they were made for and carry the
suffix `_v13`; the former names (`C_A6sharp_le_C_A`, `C_A6sharp_coarse_le_C_A`, `C_A_sub_A6sharp_coarse`) remain
as `@[deprecated]` aliases at the end of this section. The measured values `4.348…`, `4.351…` are above the
current constant `C_A = 311/100`. -/

/-- **Sürüm 1.3 (geçersiz, Sürüm 1.5).** The rigorous upper bound of the full-precision A6♮ run
(`results/4d_C_A6sharp/20261127-153308/metrics.json` → `result.C_rational_upper`) is below the Sürüm 1.3 constant:
`2174143521563/500000000000 = 4.348287043126 ≤ C_A_v13 = 22/5`. -/
theorem C_A6sharp_le_C_A_v13 : (2174143521563 / 500000000000 : ℝ) ≤ C_A_v13 := by
  unfold C_A_v13; norm_num

/-- **Sürüm 1.3 (geçersiz, Sürüm 1.5).** Coarsest Lean-compatible A6♮ scenario is below the Sürüm 1.3 constant:
`870261034683/200000000000 = 4.351305173415 ≤ C_A_v13 = 22/5`
(`results/4d_C_A6sharp/20261127-153308/metrics.json` →
`A6sharp_extra.scenarios.composite_coarse_lemma."A6sharp@new_selected".C_rational_upper`). Measurement of the
boxed formula, not a Lean certificate of it. -/
theorem C_A6sharp_coarse_le_C_A_v13 : (870261034683 / 200000000000 : ℝ) ≤ C_A_v13 := by
  unfold C_A_v13; norm_num

/-- **Sürüm 1.3 (geçersiz, Sürüm 1.5).** Lean loss budget of Sürüm 1.3:
`C_A_v13 − 870261034683/200000000000 = 9738965317/200000000000 ≈ 0.0487`. -/
theorem C_A_v13_sub_A6sharp_coarse :
    C_A_v13 - (870261034683 / 200000000000 : ℝ) = 9738965317 / 200000000000 := by
  unfold C_A_v13; norm_num

/-! Deprecated names (Sürüm 1.3 lemmas before the `_v13` renaming). -/
@[deprecated C_A6sharp_le_C_A_v13 (since := "2026-12-01")] alias C_A6sharp_le_C_A := C_A6sharp_le_C_A_v13
@[deprecated C_A6sharp_coarse_le_C_A_v13 (since := "2026-12-01")] alias C_A6sharp_coarse_le_C_A := C_A6sharp_coarse_le_C_A_v13
@[deprecated C_A_v13_sub_A6sharp_coarse (since := "2026-12-01")] alias C_A_sub_A6sharp_coarse := C_A_v13_sub_A6sharp_coarse

/-- The current constant is below the Sürüm 1.3 constant: `C_A = 311/100 ≤ C_A_v13 = 22/5`. -/
theorem C_A_le_C_A_v13 : C_A ≤ C_A_v13 := by
  unfold C_A C_A_v13; norm_num

/-- The current constant is below the Sürüm 1.1 constant: `C_A = 311/100 ≤ C_A_v11 = 513/100`. -/
theorem C_A_le_C_A_v11 : C_A ≤ C_A_v11 := by
  unfold C_A C_A_v11; norm_num

/-! ## Sürüm 1.1 (geçersiz, Sürüm 1.3)

The following lemmas belong to the Sürüm 1.1 constant `C_A_v11 = 513/100` (parameters `κ = 937/2000`, `a₀` of
Lemma U (Rev. 1)). They are kept with their content unchanged (their conclusions now name `C_A_v11`, the
constant they were proved for); they are not used for Theorem A with `C_A = 311/100` (Sürüm 1.5; Sürüm 1.3: `22/5`).
Renamed with the suffix `_v11`: the old names
(`C_4d_le_C_A`, `C_v10_le_C_A`, `C_coarse_le_C_A`, `C_A_sub_coarse`, `C_formula_reported_le_C_A`,
`C_le_C_A_of_factor_bounds`) remain as `@[deprecated]` aliases at the end of this section, so the records in
`state/claims.md` and earlier `#print axioms` files stay valid. Not to be confused with
`Goldbach.Cert.Sharp.C_le_C_A` (the certificate `≤ C_A = 311/100`, Sürüm 1.5; Sürüm 1.3: `≤ 22/5`). -/

/-- **Sürüm 1.1 (geçersiz, Sürüm 1.3).** The rigorous upper bound of the full-precision 4d run (metrics.json →
`result.C_rational_upper`) is below the Sürüm 1.1 constant:
`25610976263/5000000000 = 5.1221952526 ≤ C_A_v11 = 513/100`.
(Sürüm 1.0 (geçersiz, Sürüm 1.1): the same lemma with `C_A = 51222/10000`.) -/
theorem C_4d_le_C_A_v11 : (25610976263 / 5000000000 : ℝ) ≤ C_A_v11 := by
  unfold C_A_v11; norm_num

/-- **Sürüm 1.1 (geçersiz, Sürüm 1.3).** `51222/10000 = 5.1222 ≤ C_A_v11 = 5.13`.
Used to transport the `≤ 5.1222` certificates of `Goldbach.Cert` (Sürüm 1.0 (geçersiz,
Sürüm 1.1)) to the Sürüm 1.1 constant. -/
theorem C_v10_le_C_A_v11 : (51222 / 10000 : ℝ) ≤ C_A_v11 := by
  unfold C_A_v11; norm_num

/-- **Sürüm 1.1 (geçersiz, Sürüm 1.3).** The coarsest Lean-compatible scenario of Sürüm 1.1 is below `C_A_v11`:
`5126956813229/10^12 = 5.126956813229 ≤ C_A_v11 = 5.13`
(`results/4d_C_lean/20261126-231232/metrics.json` →
`scenarios.composite_coarse_lemma.C_rational_upper`; P = M = 10⁴, 1000 quadrature nodes,
tolerance 10⁻³). Measurement of the boxed formula, not a Lean certificate of it. -/
theorem C_coarse_le_C_A_v11 : (5126956813229 / 1000000000000 : ℝ) ≤ C_A_v11 := by
  unfold C_A_v11; norm_num

/-- **Sürüm 1.1 (geçersiz, Sürüm 1.3).** Margin of the Sürüm 1.1 constant above its coarsest scenario:
`C_A_v11 − 5126956813229/10^12 = 3043186771/10^12 ≈ 3.04·10⁻³`. -/
theorem C_A_v11_sub_coarse :
    C_A_v11 - (5126956813229 / 1000000000000 : ℝ) = 3043186771 / 1000000000000 := by
  unfold C_A_v11; norm_num

/-- **Sürüm 1.1 (geçersiz, Sürüm 1.3).** The composition certified in `Goldbach.Cert.C_formula_reported_le`
(12-decimal factor bounds of the Sürüm 1.1 metrics.json, `F3` from the Lean-proved `m_b` bound) is `≤ C_A_v11`,
via `≤ 5.1222 ≤ 5.13` (in Sürüm 1.0 (geçersiz) `C_A` was `5.1222` itself). -/
theorem C_formula_reported_le_C_A_v11 :
    Cert.C_formula (196646464807 / 100000000000) (229455888013 / 100000000000)
      (5102753 / 500000000000) (1000000000000 / 94247443667)
      (102689894867 / 1000000000000) (205737132093 / 1000000000000) ≤ C_A_v11 :=
  Cert.C_formula_reported_le.trans C_v10_le_C_A_v11

/-- **Sürüm 1.1 (geçersiz, Sürüm 1.3).** Link between the step-1 certificate and the Sürüm 1.1 constant: with
`F1` and `F3 = 1/m_b` certified in Lean for `b = 207/50`, `λ = 667/1250`, and the factors not yet certified at
step 1 (`F2`, `η_*`, `K⁺_*`, N-term) as explicit hypotheses with their Sürüm 1.1 metrics.json bounds, the boxed
formula of lemmas_4c_part3.md §9.2 is `≤ 5.1222 ≤ C_A_v11 = 5.13`.
**Superseded (steps 2a–2c; Sürüm 1.3):** the factors `F2`, `η_*`, `K⁺_*`, N-term are certified for their
definitions without hypotheses, `Goldbach.Cert.Sharp.C_le_C_A` (`Cert/Compose.lean`, `≤ C_A = 311/100`); this
step-1 lemma is kept for the record only. -/
theorem C_le_C_A_v11_of_factor_bounds {F2 eta K Nt : ℝ}
    (h2 : 0 ≤ F2) (h2' : F2 ≤ 229455888013 / 100000000000)
    (he : 0 ≤ eta) (he' : eta ≤ 5102753 / 500000000000)
    (hK : 0 ≤ K) (hK' : K ≤ 102689894867 / 1000000000000)
    (hN : Nt ≤ 205737132093 / 1000000000000) :
    Cert.C_formula (Cert.F1 (207 / 50)) F2 eta (1 / Cert.m_b (207 / 50) (667 / 1250)) K Nt
      ≤ C_A_v11 :=
  (Cert.C_le_of_factor_bounds h2 h2' he he' hK hK' hN).trans C_v10_le_C_A_v11

/-! Deprecated names (Sürüm 1.1 lemmas before the `_v11` renaming). -/
@[deprecated C_4d_le_C_A_v11 (since := "2026-11-27")] alias C_4d_le_C_A := C_4d_le_C_A_v11
@[deprecated C_v10_le_C_A_v11 (since := "2026-11-27")] alias C_v10_le_C_A := C_v10_le_C_A_v11
@[deprecated C_coarse_le_C_A_v11 (since := "2026-11-27")] alias C_coarse_le_C_A := C_coarse_le_C_A_v11
@[deprecated C_A_v11_sub_coarse (since := "2026-11-27")] alias C_A_sub_coarse := C_A_v11_sub_coarse
@[deprecated C_formula_reported_le_C_A_v11 (since := "2026-11-27")] alias C_formula_reported_le_C_A := C_formula_reported_le_C_A_v11
@[deprecated C_le_C_A_v11_of_factor_bounds (since := "2026-11-27")] alias C_le_C_A_of_factor_bounds := C_le_C_A_v11_of_factor_bounds

end Goldbach
