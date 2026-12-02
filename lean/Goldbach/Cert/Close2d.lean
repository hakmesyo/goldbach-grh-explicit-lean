import Goldbach.Cert.Close2c

/-!
# Phase 5, step 2d — Box ↔ Sharp parameter links and the full numerical package

`reviews/2026-11-27_critic_faz5_step2c.md` T-3, K-2 and `reviews/2026-11-27_critic_faz5_step2a.md`
Ö-2, K-1:

* the parameters of the Lemma U certificate (`Box.kapU`, `Box.lamU`, `Box.NstarU`, `Box.cbarU`,
  `BoxLemmaU.lean`) are the parameters `κ, λ, N_*, c̄` of `SharpDefs.lean` (`kapU_eq` … `cbarU_eq`);
  hence `a0Val` (written with the `Box` parameters) is the `a₀` of the `K⁺_*` formula;
* the inputs `Ifin` use the constants `n₀^{D1} = Box.n0D1`, `n₀^ζ = Box.n0Zeta` of (G_D1), (G_ζ)
  (`Ifin_n0D1`, `Ifin_n0z`, `rfl`);
* `propKstar_numeric_full`: `propKstar_numeric` ∧ (C5) = (G_D1) ∧ (G_ζ) ∧ the enclosure of
  `a_J = log 3 + c_{L11}` (`enc_aJ`).

`C₂⁻ ≤ C₂` (P5(c)): in Lean, `Goldbach.Elementary.C2m_le_C2` (`Elementary/SingularSeries.lean`).
That D1 (in the form `Goldbach.D1_used`, definitions.md Sürüm 1.4), D2 give `N ≤ N⁺` for the majorants
`NplusD1`, `NplusZeta` (part 1 P3d) is proved in Lean stand-alone (`Goldbach.Analytic.zeroCountL_le_NplusD1`,
`Goldbach.Analytic.zeroCountZeta_le_NplusZeta`, `Analytic/ZeroMajorants.lean`, M4); Proposition K̄* itself
is proved in Lean (`Goldbach.Analytic.LowOrder.propKstar_analytic_holds`, `Analytic/Montage.lean`). The
`P = 10^4` majorant inequalities for `c_{8b}, c_{1/2}, c_T, c_g` (Lemma `lem:A4`(e)) used in `K⁺_*` are proved in
Lean outside this file (`Goldbach.Elementary.c8b_le_c8bP`, …, `Elementary/EulerMajorants.lean`, M6a).
-/

namespace Goldbach.Cert.Box

open Real

/-- `κ` of Lemma U♮ (Sürüm 1.3; `BoxLemmaU.lean`) is the `κ` of `SharpDefs.lean`. -/
theorem kapU_eq : kapU = Sharp.kap := by
  unfold kapU Sharp.kap; rfl

/-- `λ` of Lemma U♮ (Sürüm 1.3; `BoxLemmaU.lean`) is the `λ` of `SharpDefs.lean`. -/
theorem lamU_eq : lamU = Sharp.lam := by
  unfold lamU Sharp.lam; rfl

/-- `N_*` of Lemma U♮ (Sürüm 1.3; `BoxLemmaU.lean`) is the `N_*` of `SharpDefs.lean`. -/
theorem NstarU_eq : NstarU = Sharp.Nst := by
  unfold NstarU Sharp.Nst; rfl

/-- `κ₋ = κ − N_*^{−1/2}` agrees. -/
theorem kapmU_eq : kapmU = Sharp.kapm := by
  unfold kapmU Sharp.kapm Sharp.iNs Sharp.sqN
  rw [kapU_eq, NstarU_eq]

/-- `c̄ = 2πλ/κ₋²` of Lemma U♮ (Sürüm 1.3; `BoxLemmaU.lean`) is the `c̄` of `SharpDefs.lean`. -/
theorem cbarU_eq : cbarU = Sharp.cbar := by
  unfold cbarU Sharp.cbar
  rw [lamU_eq, kapmU_eq, sq]

/-- `√(κλ)` agrees (the prefactor of `a₀`). -/
theorem sklU_eq : Real.sqrt (kapU * lamU) = Sharp.skl := by
  unfold Sharp.skl
  rw [kapU_eq, lamU_eq]

end Goldbach.Cert.Box

namespace Goldbach.Cert.Estar

open Goldbach.Cert Goldbach.Cert.Sharp Real Set

/-- The `n₀^{D1}` of the final inputs is the constant of (G_D1). -/
theorem Ifin_n0D1 : Ifin.n0D1 = Box.n0D1 := rfl

/-- The `n₀^ζ` of the final inputs is the constant of (G_ζ). -/
theorem Ifin_n0z : Ifin.n0z = Box.n0Zeta := rfl

/-- **Proposition K̄\* — full numerical package (step 2d).** `propKstar_numeric` (step 2c: (C1)–(C4),
(C7), (E\*)(i), (E\*)(ii), (X6), `C ≤ C_A = 311/100` (Sürüm 1.5; Sürüm 1.3 (geçersiz): `22/5`; Sürüm 1.1 (geçersiz):
`513/100`)) together with (C5): (G_D1) for all real `q ≥ 3`,
`t ≥ 0` and (G_ζ) for all `t ≥ 0` with the constants `n₀^{D1} = Ifin.n0D1`, `n₀^ζ = Ifin.n0z`
(`n₁ = 1/π`), and the enclosure of `a_J`. Proved without hypotheses. `C₂⁻ ≤ C₂` (P5(c)): in Lean,
`Goldbach.Elementary.C2m_le_C2`. D1 (`D1_used`), D2 ⇒ `N ≤ N⁺` for the
majorants is proved in `Analytic/ZeroMajorants.lean` (M4); Proposition K̄* is proved in `Analytic/Montage.lean`.
Not covered by this theorem (proved in Lean in `Elementary/EulerMajorants.lean`, M6a): the `P = 10^4` majorant
inequalities (Lemma `lem:A4`(e)). -/
theorem propKstar_numeric_full :
    (((0 < lam ∧ 0 < kap ∧ (1 : ℝ) < 207 / 50) ∧ 4 ≤ lam * Nst ∧ 2 ≤ kap * sqN ∧ 0 < kapm ∧
      Real.exp 1 ^ 3 ≤ Nst ∧ eta < 1 ∧ Nst ≤ X0) ∧
    (0 < L ∧ 0 < lB2 ∧ 0 < ll ∧ 0 < Lk ∧ 0 < lm ∧ 0 < ln ∧ 0 < Ash ∧ 0 < Esh ∧ 0 < Psh ∧ 0 < Lsh ∧
      0 < Pa) ∧
    (AntitoneOn (sN Ifin) (Ici Nst) ∧ AntitoneOn (iN Ifin) (Ici Nst) ∧
      AntitoneOn (QJZ Ifin) (Ici Nst) ∧ AntitoneOn (QJH Ifin) (Ici Nst) ∧
      AntitoneOn QB1 (Ici Nst) ∧ AntitoneOn QB2 (Ici Nst)) ∧
    (∀ N : ℝ, Nst ≤ N → 0 ≤ sN Ifin N ∧ 0 ≤ iN Ifin N ∧ 0 ≤ QJZ Ifin N ∧ 0 ≤ QJH Ifin N ∧
      0 ≤ QB1 N ∧ 0 ≤ QB2 N) ∧
    (∀ N : ℝ, Nst ≤ N → KN Ifin N ≤ Kp Ifin) ∧
    C_formula (F1 (207 / 50)) F2 eta (1 / m_b (207 / 50) (667 / 1250)) (Kp Ifin) Nterm ≤
      Goldbach.C_A) ∧
    (∀ q t : ℝ, 3 ≤ q → 0 ≤ t →
      Box.NplusD1 q t ≤ (t / π + Ifin.n0D1) * Real.log (q * (t + Real.exp 1))) ∧
    (∀ t : ℝ, 0 ≤ t → 2 * Box.NplusZeta t ≤ (t / π + Ifin.n0z) * Real.log (t + Real.exp 1)) ∧
    Enc aJ (4474543488109877377 / 675000000000000000 : ℝ)
      (15274543488649927381 / 675000000000000000 : ℝ) :=
  ⟨propKstar_numeric, fun _ _ hq ht => Box.G_D1 hq ht, fun _ ht => Box.G_zeta ht, enc_aJ⟩

end Goldbach.Cert.Estar
