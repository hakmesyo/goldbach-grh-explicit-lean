import Goldbach.Cert.EstarMono

/-!
# Phase 5, step 2c — the numerical hypotheses of Proposition K̄* closed in Lean

`code/notes/lemmas_4c_part3.md` §9.1 (Proposition K̄*, Rev. 3) and §9.2: besides GRH, D1, D2 the
proposition assumes the parameter conditions (C1)–(C6) and **(E\*)**; (E\*)(ii) is checked through the
expansion rule (X1′)–(X6) of §12.1 and Lemma A7/A7′ (§12.2), and (X6) gives
`sup_{N ≥ N_*} (𝔰^♯√𝔦^♯ + 𝔧^♯ + 𝔟^♯)² = K⁺_*`. With the final inputs `Ifin` (steps 2a/2b) this file
collects (each statement is proved without hypotheses; for what is *not* covered see
`propKstar_numeric` below and `Close2d.lean`):

* (C1)–(C4), (C7) (`Sharp.cond_*`, step 2a) and (E*)(i) for the base forms at `L_*` (`Sharp.cond_Estar_i`);
* (E*)(ii): each of `𝔰^♯, 𝔦^♯, J_Z^♯/(N^{5/2}L³), J_H^♯/(N^{5/2}L³), B₁^♯/(N^{5/2}L³), B₂^♯/(N^{5/2}L³)`,
  as a function of real `N`, is nonincreasing (and nonnegative) on `[N_*, ∞)` (`EstarMono.lean`: the
  expansion into the 46 monomials is proved, each monomial is handled by `Box.A7_of_lower`);
* (X6): `(𝔰^♯√𝔦^♯ + 𝔧^♯ + 𝔟^♯)²(N) ≤ K⁺_*` for every real `N ≥ N_*` (`KN_le`);
* the boxed constant: `C ≤ C_A = 311/100` (`Sharp.C_le_C_A`, via the (i+) bound `Sharp.C_le_C_I`; definitions.md Sürüm 1.5;
  Sürüm 1.3 (geçersiz, Sürüm 1.5): `22/5`; Sürüm 1.1 (geçersiz, Sürüm 1.3): `513/100`).
-/

namespace Goldbach.Cert.Estar

open Goldbach.Cert Goldbach.Cert.Sharp Real Set

theorem sqrt_div_den {J N : ℝ} (hN : 1 < N) :
    Real.sqrt J / denN N = Real.sqrt (J / (Real.sqrt N ^ 5 * Real.log N ^ 3)) := by
  obtain ⟨hN0, hx, hL, h1, -, -, -, -⟩ := Nfacts hN
  have hd : 0 < denN N := by unfold denN; positivity
  have hsq : Real.sqrt N ^ 5 * Real.log N ^ 3 = denN N ^ 2 := by
    unfold denN
    rw [h1, mul_pow, mul_pow, Real.sq_sqrt hL.le]
    ring
  rw [hsq, Real.sqrt_div' J (sq_nonneg _), Real.sqrt_sq hd.le]

/-- `(𝔰^♯√𝔦^♯ + 𝔧^♯ + 𝔟^♯)²` written with the six quantities `𝒬` of (E*)(ii). -/
theorem KN_eq (I : Inputs) {N : ℝ} (hN : 1 < N) :
    KN I N = (sN I N * Real.sqrt (iN I N) + (2 * Real.sqrt (QJZ I N) + 2 * Real.sqrt (QJH I N)) +
      (Real.sqrt (QB1 N) + Real.sqrt (QB2 N))) ^ 2 := by
  unfold KN jN bN QJZ QJH QB1 QB2
  rw [mul_div_assoc, mul_div_assoc, sqrt_div_den hN, sqrt_div_den hN, sqrt_div_den hN,
    sqrt_div_den hN]

/-- **(X6).** For every real `N ≥ N_*`: `(𝔰^♯√𝔦^♯ + 𝔧^♯ + 𝔟^♯)²(N) ≤ K⁺_*`. -/
theorem KN_le {N : ℝ} (hN : Nst ≤ N) : KN Ifin N ≤ Kp Ifin := by
  rw [← KN_Nst Ifin, KN_eq Ifin (one_lt_of_Nst hN), KN_eq Ifin (one_lt_of_Nst le_rfl)]
  have m0 : Nst ∈ Ici Nst := Set.mem_Ici.mpr (le_refl Nst)
  have m1 : N ∈ Ici Nst := Set.mem_Ici.mpr hN
  have hs := anti_sN m0 m1 hN
  have hi := Real.sqrt_le_sqrt (anti_iN m0 m1 hN)
  have hZ := Real.sqrt_le_sqrt (anti_QJZ m0 m1 hN)
  have hH := Real.sqrt_le_sqrt (anti_QJH m0 m1 hN)
  have h1 := Real.sqrt_le_sqrt (anti_QB1 m0 m1 hN)
  have h2 := Real.sqrt_le_sqrt (anti_QB2 m0 m1 hN)
  have hs0 := nonneg_sN hN
  have hs0' := nonneg_sN (le_refl Nst)
  have hsi : sN Ifin N * Real.sqrt (iN Ifin N) ≤ sN Ifin Nst * Real.sqrt (iN Ifin Nst) :=
    mul_le_mul hs hi (Real.sqrt_nonneg _) hs0'
  have hpos : 0 ≤ sN Ifin N * Real.sqrt (iN Ifin N) + (2 * Real.sqrt (QJZ Ifin N) +
      2 * Real.sqrt (QJH Ifin N)) + (Real.sqrt (QB1 N) + Real.sqrt (QB2 N)) := by positivity
  exact pow_le_pow_left₀ hpos (by linarith) 2

/-- **Proposition K̄\* — numerical conditions (C1)–(C4), (C6), (C7) proved (step 2c).** With the final inputs `Ifin`:
(C1)–(C4), (C7); (E\*)(i) for the base forms at `L_* = log N_*`; (E\*)(ii) for the six quantities as
functions of `N` on `[N_*, ∞)`; the (X6) consequence `K(N) ≤ K⁺_*` for all `N ≥ N_*`; and the boxed
constant `C ≤ C_A = 311/100` (Sürüm 1.5; Sürüm 1.3 (geçersiz): `22/5`). The theorem itself has no hypothesis. Not included here: (C5) =
(G_D1), (G_ζ) (`Box.G_D1`, `Box.G_zeta`; packaged with this theorem in
`propKstar_numeric_full`, `Close2d.lean`). `C₂⁻ ≤ C₂` (P5(c)): in Lean,
`Goldbach.Elementary.C2m_le_C2` (`Elementary/SingularSeries.lean`). Not part of this theorem (proved
elsewhere in Lean, M6a): the `P = 10^4` majorant inequalities for `c_{8b}, c_{1/2}, c_T, c_g` (Lemma `lem:A4`(e);
`Goldbach.Elementary.c8b_le_c8bP`, …, `Elementary/EulerMajorants.lean`) used in `K⁺_*`. -/
theorem propKstar_numeric :
    ((0 < lam ∧ 0 < kap ∧ (1 : ℝ) < 207 / 50) ∧ 4 ≤ lam * Nst ∧ 2 ≤ kap * sqN ∧ 0 < kapm ∧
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
      Goldbach.C_A :=
  ⟨⟨cond_C1, cond_C2, cond_C3a, cond_C3b, cond_C4a, cond_C4b.2, cond_C7⟩, cond_Estar_i,
    ⟨anti_sN, anti_iN, anti_QJZ, anti_QJH, anti_QB1, anti_QB2⟩,
    fun _ hN => ⟨nonneg_sN hN, nonneg_iN hN, nonneg_QJZ hN, nonneg_QJH hN, nonneg_QB1 hN,
      nonneg_QB2 hN⟩,
    fun _ hN => KN_le hN, C_le_C_A⟩

end Goldbach.Cert.Estar
