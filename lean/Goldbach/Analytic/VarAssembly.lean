/-
Faz 5 M7a. Paper §8, proof of Proposition `prop:Kstar`, first sentence, and Appendix A, Lemma `lem:sharpmaj`: the assembly skeleton.

Lemma `lem:sharpmaj` has four inequalities for `N ≥ N_*`; all four are proved in Lean:
1. `𝖲⁺(N) ≤ N^{3/4} L 𝔰^♯` — `supE_le_sN` (`|E| ≤ N^{3/4} L 𝔰^♯(N)` pointwise, GRH, D1, D2);
2. `I ≤ N L 𝔦^♯` — the statement `Imaj` (this file), proved as `Imaj_holds` (`VarP4a3.lean`);
3. `2√𝕁 ≤ N^{5/4} L^{3/2} 𝔧^♯` — the statement `Jmaj`, proved as `Jmaj_holds` (`VarP4e3.lean`);
4. `√B ≤ N^{5/4} L^{3/2} 𝔟^♯` — the statement `Bmaj`, proved as `Bmaj_holds` (`VarP4b4.lean`; no hypothesis on zeros,
   as in Lemma `lem:P4b`).
The assembly `propKstar_analytic_of_maj Imaj_holds Jmaj_holds Bmaj_holds` is `propKstar_analytic_holds`
(`Montage.lean`); this file only states the three inequalities and proves the assembly algebra.
`N^{5/4} L^{3/2}` is `Cert.Estar.denN N = (N^{1/4})⁵ L √L`; the ♯-functions are those of `Cert/EstarDefs.lean`
(`sN`, `iN`, `jN`, `bN` at `Ifin`), no new constant.

* `montage_algebra`: from Lemma `lem:P4c` (`√V ≤ S√I + 2√𝕁 + √B`) and the four inequalities,
  `V ≤ (𝔰^♯√𝔦^♯ + 𝔧^♯ + 𝔟^♯)² N^{5/2} L³` (pure algebra; no sign condition on the ♯-functions is needed:
  `0 ≤ S` comes from `|E| ≤ S`, and `√(𝔦^♯NL) = √𝔦^♯ √N √L` holds for every real `𝔦^♯`).
* `propKstar_sharp_of_maj : Imaj → Jmaj → Bmaj → PropKstar_sharp`, `propKstar_analytic_of_maj` (with (X6),
  `propKstar_of_sharp`).
-/
import Goldbach.Analytic.VarP4c

open Complex MeasureTheory

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic

/-- **Lemma `lem:sharpmaj`, second inequality** (statement; proved as `Imaj_holds`, `VarP4a3.lean`): `I ≤ N L 𝔦^♯(N)` for `N ≥ N_*` (GRH, D1, D2). -/
def Imaj : Prop :=
  Goldbach.GRHHyp → Goldbach.D1_used → Goldbach.D2_BW →
    ∀ N : ℝ, Nst ≤ N → Ivar N ≤ Goldbach.Cert.Estar.iN Goldbach.Cert.Estar.Ifin N * N * Real.log N

/-- **Lemma `lem:sharpmaj`, third inequality** (statement; proved as `Jmaj_holds`, `VarP4e3.lean`):
`2√𝕁 ≤ N^{5/4} L^{3/2} 𝔧^♯(N)` for `N ≥ N_*` (GRH, D1, D2). -/
def Jmaj : Prop :=
  Goldbach.GRHHyp → Goldbach.D1_used → Goldbach.D2_BW →
    ∀ N : ℝ, Nst ≤ N →
      2 * √(Jvar N) ≤ Goldbach.Cert.Estar.jN Goldbach.Cert.Estar.Ifin N * Goldbach.Cert.Estar.denN N

/-- **Lemma `lem:sharpmaj`, fourth inequality** (statement; proved as `Bmaj_holds`, `VarP4b4.lean`):
`√B ≤ N^{5/4} L^{3/2} 𝔟^♯(N)` for `N ≥ N_*` (no hypothesis on zeros, Lemma `lem:P4b`). -/
def Bmaj : Prop :=
  ∀ N : ℝ, Nst ≤ N → √(Bvar N) ≤ Goldbach.Cert.Estar.bN N * Goldbach.Cert.Estar.denN N

/-- `(N^{5/4} L^{3/2})² = N^{5/2} L³` for `N ≥ 1`. -/
theorem denN_sq {N : ℝ} (hN : 1 ≤ N) :
    Goldbach.Cert.Estar.denN N ^ 2 = N ^ ((5 : ℝ) / 2) * Real.log N ^ 3 := by
  have hN0 : 0 ≤ N := by linarith
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN
  have hxq2 : Goldbach.Cert.Estar.xq N ^ 2 = √N := by
    unfold Goldbach.Cert.Estar.xq; exact Real.sq_sqrt (Real.sqrt_nonneg N)
  have h1 : (√(Real.log N)) ^ 2 = Real.log N := Real.sq_sqrt hL
  have h2 : (√N) ^ 2 = N := Real.sq_sqrt hN0
  rw [Elementary.rpow_five_halves hN0]
  calc Goldbach.Cert.Estar.denN N ^ 2
      = (Goldbach.Cert.Estar.xq N ^ 2) ^ 5 * Real.log N ^ 2 * (√(Real.log N)) ^ 2 := by
        unfold Goldbach.Cert.Estar.denN; ring
    _ = ((√N) ^ 2) ^ 2 * √N * Real.log N ^ 2 * Real.log N := by rw [hxq2, h1]; ring
    _ = N ^ 2 * √N * Real.log N ^ 3 := by rw [h2]; ring

/-- **Assembly algebra** (proof of Proposition `prop:Kstar` with Lemma `lem:sharpmaj`): from `√V ≤ S√I + 2√𝕁 + √B`,
`0 ≤ S = N^{3/4} L 𝔰`, `I ≤ 𝔦 N L`, `2√𝕁 ≤ 𝔧 N^{5/4}L^{3/2}`, `√B ≤ 𝔟 N^{5/4}L^{3/2}`:
`V ≤ (𝔰√𝔦 + 𝔧 + 𝔟)² N^{5/2} L³` (`N ≥ 1`). -/
theorem montage_algebra {N V I J B s i j b : ℝ} (hN : 1 ≤ N) (hV0 : 0 ≤ V)
    (hP : √V ≤ Goldbach.Cert.Estar.xq N ^ 3 * Real.log N * s * √I + 2 * √J + √B)
    (hS0 : 0 ≤ Goldbach.Cert.Estar.xq N ^ 3 * Real.log N * s)
    (hI : I ≤ i * N * Real.log N) (hJ : 2 * √J ≤ j * Goldbach.Cert.Estar.denN N)
    (hB : √B ≤ b * Goldbach.Cert.Estar.denN N) :
    V ≤ (s * √i + j + b) ^ 2 * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3 := by
  have hN0 : 0 ≤ N := by linarith
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN
  have hxq2 : Goldbach.Cert.Estar.xq N ^ 2 = √N := by
    unfold Goldbach.Cert.Estar.xq; exact Real.sq_sqrt (Real.sqrt_nonneg N)
  have hsI : √I ≤ √i * (√N * √(Real.log N)) := by
    calc √I ≤ √(i * N * Real.log N) := Real.sqrt_le_sqrt hI
      _ = √i * (√N * √(Real.log N)) := by
        rw [mul_assoc, Real.sqrt_mul' _ (mul_nonneg hN0 hL), Real.sqrt_mul hN0]
  have hden : Goldbach.Cert.Estar.denN N =
      Goldbach.Cert.Estar.xq N ^ 3 * Real.log N * (√N * √(Real.log N)) := by
    unfold Goldbach.Cert.Estar.denN; rw [← hxq2]; ring
  have key : √V ≤ (s * √i + j + b) * Goldbach.Cert.Estar.denN N := by
    calc √V ≤ Goldbach.Cert.Estar.xq N ^ 3 * Real.log N * s * √I + 2 * √J + √B := hP
      _ ≤ Goldbach.Cert.Estar.xq N ^ 3 * Real.log N * s * (√i * (√N * √(Real.log N))) +
          j * Goldbach.Cert.Estar.denN N + b * Goldbach.Cert.Estar.denN N :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsI hS0) hJ) hB
      _ = (s * √i + j + b) * Goldbach.Cert.Estar.denN N := by rw [hden]; ring
  calc V = (√V) ^ 2 := (Real.sq_sqrt hV0).symm
    _ ≤ ((s * √i + j + b) * Goldbach.Cert.Estar.denN N) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) key 2
    _ = (s * √i + j + b) ^ 2 * Goldbach.Cert.Estar.denN N ^ 2 := by ring
    _ = (s * √i + j + b) ^ 2 * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3 := by rw [denN_sq hN]; ring

/-- **Proposition `prop:Kstar` (♯ form) from Lemma `lem:sharpmaj`(2)–(4)**: `Imaj → Jmaj → Bmaj → PropKstar_sharp`. The first
inequality of Lemma `lem:sharpmaj` is `supE_le_sN`; Lemma `lem:P4c` is `P4c`. -/
theorem propKstar_sharp_of_maj (hI : Imaj) (hJ : Jmaj) (hB : Bmaj) : Elementary.PropKstar_sharp := by
  intro hG h1 h2 N hN
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hN0 : 0 < N := lt_of_lt_of_le (by unfold Nst; norm_num) hN
  have hN1 : 1 ≤ N := le_trans (by unfold Nst; norm_num) hN
  have hQ := S2 hN
  have hS := supE_le_sN hG h1 h2 hN
  have hP := (P4c hlamp hN0 hQ hS).2
  have hV0 : 0 ≤ Elementary.V (667 / 1250) N := tsum_nonneg (Elementary.Vterm_nonneg _ _)
  have hS0 : 0 ≤ Goldbach.Cert.Estar.xq N ^ 3 * Real.log N * Goldbach.Cert.Estar.sN Goldbach.Cert.Estar.Ifin N :=
    (norm_nonneg _).trans (hS 0)
  exact montage_algebra hN1 hV0 hP hS0 (hI hG h1 h2 N hN) (hJ hG h1 h2 N hN) (hB N hN)

/-- **Proposition `prop:Kstar` (analytic statement) from Lemma `lem:sharpmaj`(2)–(4)**, with (X6) (`propKstar_of_sharp`). -/
theorem propKstar_analytic_of_maj (hI : Imaj) (hJ : Jmaj) (hB : Bmaj) : Elementary.PropKstar_analytic :=
  Elementary.propKstar_of_sharp (propKstar_sharp_of_maj hI hJ hB)

end

end Goldbach.Analytic.LowOrder
