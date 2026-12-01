import Goldbach.Cert.EstarForms
import Goldbach.Cert.BoxEstar

/-!
# (E*)(ii) in Lean: expansion of the six quantities into 46 monomials and their monotonicity
(Phase 5, step 2c)

**Generated file** — produced by `code/numerics/lean_certs/gen_estar_2c.py` (do not edit by hand).

`g…` are the monomials of the expansion rule (X1′)–(X6) of `lemmas_4c_part3.md` §12.1, written with
`y = N^{-1/4}`, `L = log N` and the affine forms of `EstarForms.lean`; the list is the symbolic mirror of
`C_4d.py` `build_Q`; its structure `(a, forms, exponents)` coincides with the 46 monomials of the
step-2b certificate `BoxEstar.lean` (checked by the generator; `g<k>` ↔ `monoData<k>`). Proved here:
* `…_expand`: each `𝒬(N)` (definitions of `EstarDefs.lean`, copies of `SharpDefs.lean`) **equals** the
  sum of its monomials (`field_simp; ring`) — the expansion of §12.1 is verified in Lean;
* `g…_mono`: each monomial equals `Box.mono γ a bc` with the actual shifts `c_j` and `γ ≥ 0`;
* `g…_anti`: each monomial is nonincreasing on `[N_*, ∞)` (`Box.A7_of_lower`, `L₀ = 30`, `c_j ≥ c_j^lo`);
* `anti_…`, `nonneg_…`: each `𝒬` is nonincreasing and nonnegative on `[N_*, ∞)`.
-/

namespace Goldbach.Cert.Estar

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Cert.Box Real Set

theorem Nst_pos : (0 : ℝ) < Nst := by unfold Nst; norm_num

theorem L30 {N : ℝ} (hN : Nst ≤ N) : 30 ≤ Real.log N := by
  have h1 := Box.Lstar_lo_le
  unfold Box.LstarLo at h1
  have h2 : Real.log 64670000000000 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by unfold Nst at hN; exact hN)
  linarith

theorem one_lt_of_Nst {N : ℝ} (hN : Nst ≤ N) : 1 < N := by
  unfold Nst at hN; linarith

theorem exp30_le : Real.exp 30 ≤ Nst := by
  have h := L30 (le_refl Nst)
  calc Real.exp 30 ≤ Real.exp (Real.log Nst) := Real.exp_le_exp.mpr h
    _ = Nst := Real.exp_log Nst_pos

theorem Ici_sub : Ici Nst ⊆ Ici (Real.exp 30) := Set.Ici_subset_Ici.mpr exp30_le

theorem xq_eq_rpow {N : ℝ} (hN : 0 ≤ N) : xq N = N ^ (1 / 4 : ℝ) := by
  unfold xq
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN]
  norm_num

theorem Npow_quarter {N : ℝ} (hN : 0 < N) (p : ℕ) : N ^ (-((p : ℝ) / 4)) = (xq N)⁻¹ ^ p := by
  rw [xq_eq_rpow hN.le, show -((p : ℝ) / 4) = (1 / 4 : ℝ) * (-(p : ℝ)) by ring, Real.rpow_mul hN.le,
    Real.rpow_neg (Real.rpow_nonneg hN.le _), Real.rpow_natCast, inv_pow]

theorem rpow_negnat {u : ℝ} (hu : 0 < u) (n : ℕ) : u ^ (-((n : ℕ) : ℝ)) = (u ^ n)⁻¹ := by
  rw [Real.rpow_neg hu.le, Real.rpow_natCast]

theorem rpow_half {u : ℝ} (hu : 0 ≤ u) : u ^ (1 / 2 : ℝ) = Real.sqrt u := (Real.sqrt_eq_rpow u).symm

theorem cB1_zero : cB1 = 0 := by unfold cB1 numB1 sB1; norm_num

theorem Nfacts {N : ℝ} (hN : 1 < N) : 0 < N ∧ 0 < xq N ∧ 0 < Real.log N ∧ Real.sqrt N = xq N ^ 2 ∧
    N = xq N ^ 4 ∧ Real.sqrt (lam * N / 2) = Real.sqrt (lam / 2) * xq N ^ 2 ∧
    Real.sqrt (2 / (lam * N)) = Real.sqrt (2 / lam) * (xq N)⁻¹ ^ 2 ∧
    Real.sqrt (lam * N) = Real.sqrt lam * xq N ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hx : 0 < xq N := by unfold xq; exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN0)
  have h1 : Real.sqrt N = xq N ^ 2 := by unfold xq; rw [Real.sq_sqrt (Real.sqrt_nonneg N)]
  have hl : (0 : ℝ) ≤ lam := by unfold lam; norm_num
  refine ⟨hN0, hx, Real.log_pos hN, h1, ?_, ?_, ?_, ?_⟩
  · rw [show xq N ^ 4 = (xq N ^ 2) ^ 2 by ring, ← h1, Real.sq_sqrt hN0.le]
  · rw [show lam * N / 2 = lam / 2 * N by ring, Real.sqrt_mul (by positivity) N, h1]
  · rw [← div_div, Real.sqrt_div' _ hN0.le, h1]; ring
  · rw [Real.sqrt_mul hl N, h1]

theorem ne_facts : log2 ≠ 0 ∧ Real.exp 1 ≠ 0 ∧ Real.pi ≠ 0 ∧ kapm ≠ 0 ∧ Real.sqrt kapm ≠ 0 := by
  have hk := enc_kapm.pos (by norm_num)
  exact ⟨(enc_log2.pos (by norm_num)).ne', (Real.exp_pos 1).ne', Real.pi_ne_zero, hk.ne',
    (Real.sqrt_pos.mpr hk).ne'⟩

theorem hc_of {bcl : List (ℝ × ℝ × ℝ)} {N : ℝ} (hN : Nst ≤ N) (hlo : ∀ p ∈ bcl, p.2.2 ≤ p.2.1)
    (hpos : ∀ p ∈ bcl, 0 < 30 + p.2.2) :
    ∀ p ∈ bcl.map (fun p => (p.1, p.2.1)), 0 < Real.log N + p.2 := by
  intro q hq
  simp only [List.mem_map] at hq
  obtain ⟨p, hp, rfl⟩ := hq
  have := hlo p hp; have := hpos p hp; have := L30 hN
  simp only; linarith

/-- Positivity facts for the atoms of the coefficients (final inputs). -/
theorem atom_facts : 0 < lam ∧ 0 < kap ∧ 0 < invs2pi ∧ 0 < log2 ∧ 0 < cTheta ∧ 0 ≤ Ifin.a1 ∧ 0 ≤ Ifin.a0 ∧
    0 < d0 Ifin ∧ 0 ≤ a1z Ifin ∧ 0 ≤ c8bP 10000 ∧ 0 ≤ chalfP 10000 ∧ 0 < kapm ∧ 0 < sqpi ∧ 0 ≤ cTg := by
  have hb := Ifin_bounds
  refine ⟨enc_lam.pos (by norm_num), enc_kap.pos (by norm_num), enc_invs2pi.pos (by norm_num),
    enc_log2.pos (by norm_num), enc_cTheta2.pos (by norm_num), hb.a1.1, hb.a0.1, d0_fin_pos,
    le_trans (by norm_num) (enc_a1z Ifin hb).1, c8bP_nonneg, chalfP_nonneg, enc_kapm.pos (by norm_num),
    enc_sqpi.pos (by norm_num), enc_cTg.1⟩

/-! ## `s` -/
/-- Coefficient of monomial 0 of `s`. -/
noncomputable def gco0 (I : Inputs) : ℝ := I.a1
/-- Monomial 0 of `s` (`BoxEstar.monoData0`). -/
noncomputable def g0 (I : Inputs) (y L : ℝ) : ℝ := gco0 I
/-- Coefficient of monomial 1 of `s`. -/
noncomputable def gco1 (I : Inputs) : ℝ := I.a0
/-- Monomial 1 of `s` (`BoxEstar.monoData1`). -/
noncomputable def g1 (I : Inputs) (y L : ℝ) : ℝ := gco1 I * L⁻¹
/-- Coefficient of monomial 2 of `s`. -/
noncomputable def gco2 (I : Inputs) : ℝ := Real.sqrt kap
/-- Monomial 2 of `s` (`BoxEstar.monoData2`). -/
noncomputable def g2 (I : Inputs) (y L : ℝ) : ℝ := gco2 I * y ^ 2 * L⁻¹ * (fM5 I L)
/-- Coefficient of monomial 3 of `s`. -/
noncomputable def gco3 (I : Inputs) : ℝ := (1 / log2) * Real.sqrt kap
/-- Monomial 3 of `s` (`BoxEstar.monoData3`). -/
noncomputable def g3 (I : Inputs) (y L : ℝ) : ℝ := gco3 I * y ^ 2 * L⁻¹ * (fll L) * (fLk L)
/-- Coefficient of monomial 4 of `s`. -/
noncomputable def gco4 (I : Inputs) : ℝ := invs2pi * Real.sqrt ((kap / lam) + (((2 : ℝ) * Real.pi) / kap))
/-- Monomial 4 of `s` (`BoxEstar.monoData4`). -/
noncomputable def g4 (I : Inputs) (y L : ℝ) : ℝ := gco4 I * y ^ 4 * L⁻¹ * (fM2 L) * (fM3 L)
/-- Coefficient of monomial 5 of `s`. -/
noncomputable def gco5 (I : Inputs) : ℝ := (1 / 2 : ℝ) * invs2pi * Real.sqrt ((kap / lam) + (((2 : ℝ) * Real.pi) / kap))
/-- Monomial 5 of `s` (`BoxEstar.monoData5`). -/
noncomputable def g5 (I : Inputs) (y L : ℝ) : ℝ := gco5 I * y ^ 4 * L⁻¹ * (fPa L) ^ 2
/-- Coefficient of monomial 6 of `s`. -/
noncomputable def gco6 (I : Inputs) : ℝ := invs2pi * Real.sqrt ((kap / lam) + (((2 : ℝ) * Real.pi) / kap))
/-- Monomial 6 of `s` (`BoxEstar.monoData6`). -/
noncomputable def g6 (I : Inputs) (y L : ℝ) : ℝ := gco6 I * y ^ 4 * L⁻¹ * (fM4 L)
/-- Coefficient of monomial 7 of `s`. -/
noncomputable def gco7 (I : Inputs) : ℝ := (1 / log2)
/-- Monomial 7 of `s` (`BoxEstar.monoData7`). -/
noncomputable def g7 (I : Inputs) (y L : ℝ) : ℝ := gco7 I * y ^ 3 * L⁻¹ * (fll L) * (fLk L)
/-- Coefficient of monomial 8 of `s`. -/
noncomputable def gco8 (I : Inputs) : ℝ := cTheta
/-- Monomial 8 of `s` (`BoxEstar.monoData8`). -/
noncomputable def g8 (I : Inputs) (y L : ℝ) : ℝ := gco8 I * y ^ 3 * L⁻¹ * (fLk L)
/-- Coefficient of monomial 9 of `s`. -/
noncomputable def gco9 (I : Inputs) : ℝ := (kap / Real.pi)
/-- Monomial 9 of `s` (`BoxEstar.monoData9`). -/
noncomputable def g9 (I : Inputs) (y L : ℝ) : ℝ := gco9 I * y * L⁻¹ * (fM1 L)

/-- **Expansion** of `s` into its 10 monomials (verified, not assumed). -/
theorem sN_expand (I : Inputs) {N : ℝ} (hN : 1 < N) :
    sN I N = g0 I (xq N)⁻¹ (Real.log N) + g1 I (xq N)⁻¹ (Real.log N) + g2 I (xq N)⁻¹ (Real.log N) + g3 I (xq N)⁻¹ (Real.log N) + g4 I (xq N)⁻¹ (Real.log N) + g5 I (xq N)⁻¹ (Real.log N) + g6 I (xq N)⁻¹ (Real.log N) + g7 I (xq N)⁻¹ (Real.log N) + g8 I (xq N)⁻¹ (Real.log N) + g9 I (xq N)⁻¹ (Real.log N) := by
  obtain ⟨hN0, hx, hL, h1, h4, h5, h6, h7⟩ := Nfacts hN
  simp only [sN, sigSN, sig_brN, sig_JN, sig_gapN, Rsh, Jsh, fTh, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, gco0, gco1, gco2, gco3, gco4, gco5, gco6, gco7, gco8, gco9]
  simp only [fM1, fM2, fM3, fM4, fM5, fM6, fM7, fM8, fM9, fM10, fM11, fM12, fM13, fM14, fM15, fM16, fM17, fM18, fM19, f42]
  simp only [h1, h5, h6, h7]
  generalize xq N = x at hx h4 ⊢
  generalize Real.log N = L at hL ⊢
  subst h4
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := ne_facts
  have hn6 := hx.ne'
  have hn7 := hL.ne'
  field_simp
  try ring

noncomputable def bcl0 : List (ℝ × ℝ × ℝ) := []
noncomputable def gam0 : ℝ := gco0 Ifin
theorem bcl0_lo : ∀ p ∈ bcl0, p.2.2 ≤ p.2.1 := by
  intro p hp; simp [bcl0] at hp
theorem bcl0_pos : ∀ p ∈ bcl0, 0 < 30 + p.2.2 := by
  intro p hp; simp [bcl0] at hp
theorem bcl0_A7 : a7sum (bcl0.map fun p => (p.1, p.2.2)) 30 ≤ (((0 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam0_nonneg : 0 ≤ gam0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  unfold gam0 gco0
  positivity
theorem g0_mono {N : ℝ} (hN : Nst ≤ N) : g0 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam0 (((0 : ℕ) : ℝ) / 4) (bcl0.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl0, List.map_nil, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 0]
  try simp only [Real.rpow_natCast]
  unfold g0 gam0
  ring
theorem g0_anti : AntitoneOn (fun N => g0 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam0_nonneg bcl0 bcl0_lo bcl0_pos bcl0_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g0_mono hN).symm)
theorem g0_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g0 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g0_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl0_lo bcl0_pos)]
  exact mul_nonneg gam0_nonneg (Real.exp_pos _).le

noncomputable def bcl1 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ))]
noncomputable def gam1 : ℝ := gco1 Ifin
theorem bcl1_lo : ∀ p ∈ bcl1, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> dsimp only <;> linarith [B1_clo]
theorem bcl1_pos : ∀ p ∈ bcl1, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> norm_num
theorem bcl1_A7 : a7sum (bcl1.map fun p => (p.1, p.2.2)) 30 ≤ (((0 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam1_nonneg : 0 ≤ gam1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  unfold gam1 gco1
  positivity
theorem g1_mono {N : ℝ} (hN : Nst ≤ N) : g1 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam1 (((0 : ℕ) : ℝ) / 4) (bcl1.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 0]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g1 gam1
  rw [cB1_zero, add_zero]
  ring
theorem g1_anti : AntitoneOn (fun N => g1 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam1_nonneg bcl1 bcl1_lo bcl1_pos bcl1_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g1_mono hN).symm)
theorem g1_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g1 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g1_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl1_lo bcl1_pos)]
  exact mul_nonneg gam1_nonneg (Real.exp_pos _).le

noncomputable def bcl2 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM5 Ifin, ((843 / 100 : ℝ) : ℝ))]
noncomputable def gam2 : ℝ := gco2 Ifin * (sM5 Ifin) ^ 1
theorem bcl2_lo : ∀ p ∈ bcl2, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, M5_clo]
theorem bcl2_pos : ∀ p ∈ bcl2, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl2_A7 : a7sum (bcl2.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam2_nonneg : 0 ≤ gam2 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M5_spos
  unfold gam2 gco2
  positivity
theorem g2_mono {N : ℝ} (hN : Nst ≤ N) : g2 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam2 (((2 : ℕ) : ℝ) / 4) (bcl2.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g2 gam2
  rw [M5_norm Ifin (Real.log N) M5_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g2_anti : AntitoneOn (fun N => g2 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam2_nonneg bcl2 bcl2_lo bcl2_pos bcl2_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g2_mono hN).symm)
theorem g2_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g2 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g2_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl2_lo bcl2_pos)]
  exact mul_nonneg gam2_nonneg (Real.exp_pos _).le

noncomputable def bcl3 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB3, ((-16 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ))]
noncomputable def gam3 : ℝ := gco3 Ifin * (sB3) ^ 1 * (sB4) ^ 1
theorem bcl3_lo : ∀ p ∈ bcl3, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B3_clo, B4_clo]
theorem bcl3_pos : ∀ p ∈ bcl3, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl3_A7 : a7sum (bcl3.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam3_nonneg : 0 ≤ gam3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B3_spos
  have s1 := B4_spos
  unfold gam3 gco3
  positivity
theorem g3_mono {N : ℝ} (hN : Nst ≤ N) : g3 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam3 (((2 : ℕ) : ℝ) / 4) (bcl3.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g3 gam3
  rw [B3_norm (Real.log N) B3_spos.ne', B4_norm (Real.log N) B4_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g3_anti : AntitoneOn (fun N => g3 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam3_nonneg bcl3 bcl3_lo bcl3_pos bcl3_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g3_mono hN).symm)
theorem g3_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g3 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g3_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl3_lo bcl3_pos)]
  exact mul_nonneg gam3_nonneg (Real.exp_pos _).le

noncomputable def bcl4 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM2, ((1129 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM3, ((1383 / 100 : ℝ) : ℝ))]
noncomputable def gam4 : ℝ := gco4 Ifin * (sM2) ^ 1 * (sM3) ^ 1
theorem bcl4_lo : ∀ p ∈ bcl4, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, M2_clo, M3_clo]
theorem bcl4_pos : ∀ p ∈ bcl4, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl4_A7 : a7sum (bcl4.map fun p => (p.1, p.2.2)) 30 ≤ (((4 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam4_nonneg : 0 ≤ gam4 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M2_spos
  have s1 := M3_spos
  unfold gam4 gco4
  positivity
theorem g4_mono {N : ℝ} (hN : Nst ≤ N) : g4 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam4 (((4 : ℕ) : ℝ) / 4) (bcl4.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl4, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 4]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g4 gam4
  rw [M2_norm (Real.log N) M2_spos.ne', M3_norm (Real.log N) M3_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g4_anti : AntitoneOn (fun N => g4 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam4_nonneg bcl4 bcl4_lo bcl4_pos bcl4_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g4_mono hN).symm)
theorem g4_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g4 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g4_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl4_lo bcl4_pos)]
  exact mul_nonneg gam4_nonneg (Real.exp_pos _).le

noncomputable def bcl5 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB11, ((87 / 20 : ℝ) : ℝ))]
noncomputable def gam5 : ℝ := gco5 Ifin * (sB11) ^ 2
theorem bcl5_lo : ∀ p ∈ bcl5, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B11_clo, B1_clo]
theorem bcl5_pos : ∀ p ∈ bcl5, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl5_A7 : a7sum (bcl5.map fun p => (p.1, p.2.2)) 30 ≤ (((4 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam5_nonneg : 0 ≤ gam5 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B11_spos
  unfold gam5 gco5
  positivity
theorem g5_mono {N : ℝ} (hN : Nst ≤ N) : g5 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam5 (((4 : ℕ) : ℝ) / 4) (bcl5.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl5, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 4]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g5 gam5
  rw [B11_norm (Real.log N) B11_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g5_anti : AntitoneOn (fun N => g5 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam5_nonneg bcl5 bcl5_lo bcl5_pos bcl5_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g5_mono hN).symm)
theorem g5_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g5 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g5_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl5_lo bcl5_pos)]
  exact mul_nonneg gam5_nonneg (Real.exp_pos _).le

noncomputable def bcl6 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM4, ((167 / 20 : ℝ) : ℝ))]
noncomputable def gam6 : ℝ := gco6 Ifin * (sM4) ^ 1
theorem bcl6_lo : ∀ p ∈ bcl6, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, M4_clo]
theorem bcl6_pos : ∀ p ∈ bcl6, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl6_A7 : a7sum (bcl6.map fun p => (p.1, p.2.2)) 30 ≤ (((4 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam6_nonneg : 0 ≤ gam6 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M4_spos
  unfold gam6 gco6
  positivity
theorem g6_mono {N : ℝ} (hN : Nst ≤ N) : g6 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam6 (((4 : ℕ) : ℝ) / 4) (bcl6.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl6, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 4]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g6 gam6
  rw [M4_norm (Real.log N) M4_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g6_anti : AntitoneOn (fun N => g6 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam6_nonneg bcl6 bcl6_lo bcl6_pos bcl6_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g6_mono hN).symm)
theorem g6_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g6 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g6_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl6_lo bcl6_pos)]
  exact mul_nonneg gam6_nonneg (Real.exp_pos _).le

noncomputable def bcl7 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB3, ((-16 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ))]
noncomputable def gam7 : ℝ := gco7 Ifin * (sB3) ^ 1 * (sB4) ^ 1
theorem bcl7_lo : ∀ p ∈ bcl7, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B3_clo, B4_clo]
theorem bcl7_pos : ∀ p ∈ bcl7, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl7_A7 : a7sum (bcl7.map fun p => (p.1, p.2.2)) 30 ≤ (((3 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam7_nonneg : 0 ≤ gam7 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B3_spos
  have s1 := B4_spos
  unfold gam7 gco7
  positivity
theorem g7_mono {N : ℝ} (hN : Nst ≤ N) : g7 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam7 (((3 : ℕ) : ℝ) / 4) (bcl7.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl7, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 3]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g7 gam7
  rw [B3_norm (Real.log N) B3_spos.ne', B4_norm (Real.log N) B4_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g7_anti : AntitoneOn (fun N => g7 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam7_nonneg bcl7 bcl7_lo bcl7_pos bcl7_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g7_mono hN).symm)
theorem g7_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g7 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g7_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl7_lo bcl7_pos)]
  exact mul_nonneg gam7_nonneg (Real.exp_pos _).le

noncomputable def bcl8 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ))]
noncomputable def gam8 : ℝ := gco8 Ifin * (sB4) ^ 1
theorem bcl8_lo : ∀ p ∈ bcl8, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, B4_clo]
theorem bcl8_pos : ∀ p ∈ bcl8, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl8_A7 : a7sum (bcl8.map fun p => (p.1, p.2.2)) 30 ≤ (((3 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl8, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam8_nonneg : 0 ≤ gam8 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B4_spos
  unfold gam8 gco8
  positivity
theorem g8_mono {N : ℝ} (hN : Nst ≤ N) : g8 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam8 (((3 : ℕ) : ℝ) / 4) (bcl8.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl8, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 3]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g8 gam8
  rw [B4_norm (Real.log N) B4_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g8_anti : AntitoneOn (fun N => g8 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam8_nonneg bcl8 bcl8_lo bcl8_pos bcl8_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g8_mono hN).symm)
theorem g8_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g8 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g8_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl8_lo bcl8_pos)]
  exact mul_nonneg gam8_nonneg (Real.exp_pos _).le

noncomputable def bcl9 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM1, ((-29 / 50 : ℝ) : ℝ))]
noncomputable def gam9 : ℝ := gco9 Ifin * (sM1) ^ 1
theorem bcl9_lo : ∀ p ∈ bcl9, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, M1_clo]
theorem bcl9_pos : ∀ p ∈ bcl9, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl9_A7 : a7sum (bcl9.map fun p => (p.1, p.2.2)) 30 ≤ (((1 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam9_nonneg : 0 ≤ gam9 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M1_spos
  unfold gam9 gco9
  positivity
theorem g9_mono {N : ℝ} (hN : Nst ≤ N) : g9 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam9 (((1 : ℕ) : ℝ) / 4) (bcl9.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl9, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 1]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g9 gam9
  rw [M1_norm (Real.log N) M1_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g9_anti : AntitoneOn (fun N => g9 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam9_nonneg bcl9 bcl9_lo bcl9_pos bcl9_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g9_mono hN).symm)
theorem g9_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g9 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g9_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl9_lo bcl9_pos)]
  exact mul_nonneg gam9_nonneg (Real.exp_pos _).le

theorem anti_sN : AntitoneOn (sN Ifin) (Ici Nst) := by
  have hsum : AntitoneOn (fun N => g0 Ifin (xq N)⁻¹ (Real.log N) + g1 Ifin (xq N)⁻¹ (Real.log N) + g2 Ifin (xq N)⁻¹ (Real.log N) + g3 Ifin (xq N)⁻¹ (Real.log N) + g4 Ifin (xq N)⁻¹ (Real.log N) + g5 Ifin (xq N)⁻¹ (Real.log N) + g6 Ifin (xq N)⁻¹ (Real.log N) + g7 Ifin (xq N)⁻¹ (Real.log N) + g8 Ifin (xq N)⁻¹ (Real.log N) + g9 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
    exact (((((((((g0_anti).add g1_anti).add g2_anti).add g3_anti).add g4_anti).add g5_anti).add g6_anti).add g7_anti).add g8_anti).add g9_anti
  exact hsum.congr (fun N hN => (sN_expand Ifin (one_lt_of_Nst hN)).symm)
theorem nonneg_sN {N : ℝ} (hN : Nst ≤ N) : 0 ≤ sN Ifin N := by
  rw [sN_expand Ifin (one_lt_of_Nst hN)]
  have h0 := g0_nonneg hN
  have h1 := g1_nonneg hN
  have h2 := g2_nonneg hN
  have h3 := g3_nonneg hN
  have h4 := g4_nonneg hN
  have h5 := g5_nonneg hN
  have h6 := g6_nonneg hN
  have h7 := g7_nonneg hN
  have h8 := g8_nonneg hN
  have h9 := g9_nonneg hN
  linarith

/-! ## `i` -/
/-- Coefficient of monomial 10 of `i`. -/
noncomputable def gco10 (I : Inputs) : ℝ := (lam / 4)
/-- Monomial 10 of `i` (`BoxEstar.monoData10`). -/
noncomputable def g10 (I : Inputs) (y L : ℝ) : ℝ := gco10 I
/-- Coefficient of monomial 11 of `i`. -/
noncomputable def gco11 (I : Inputs) : ℝ := max 0 i0
/-- Monomial 11 of `i` (`BoxEstar.monoData11`). -/
noncomputable def g11 (I : Inputs) (y L : ℝ) : ℝ := gco11 I * L⁻¹
/-- Coefficient of monomial 12 of `i`. -/
noncomputable def gco12 (I : Inputs) : ℝ := Real.sqrt (lam / 2)
/-- Monomial 12 of `i` (`BoxEstar.monoData12`). -/
noncomputable def g12 (I : Inputs) (y L : ℝ) : ℝ := gco12 I * y ^ 2 * L⁻¹ * (fM6 I L)
/-- Coefficient of monomial 13 of `i`. -/
noncomputable def gco13 (I : Inputs) : ℝ := (1 : ℝ)
/-- Monomial 13 of `i` (`BoxEstar.monoData13`). -/
noncomputable def g13 (I : Inputs) (y L : ℝ) : ℝ := gco13 I * y ^ 4 * L⁻¹ * (fM7 I L)
/-- Coefficient of monomial 14 of `i`. -/
noncomputable def gco14 (I : Inputs) : ℝ := (2 * d0 I / Real.exp 1 * Real.sqrt (2 / lam))
/-- Monomial 14 of `i` (`BoxEstar.monoData14`). -/
noncomputable def g14 (I : Inputs) (y L : ℝ) : ℝ := gco14 I * y ^ 6 * L⁻¹
/-- Coefficient of monomial 15 of `i`. -/
noncomputable def gco15 (I : Inputs) : ℝ := (lam / (8 * kapm))
/-- Monomial 15 of `i` (`BoxEstar.monoData15`). -/
noncomputable def g15 (I : Inputs) (y L : ℝ) : ℝ := gco15 I * y ^ 2 * L⁻¹
/-- Coefficient of monomial 16 of `i`. -/
noncomputable def gco16 (I : Inputs) : ℝ := (3 * a1z I * c8bP 10000 / Real.pi * Real.sqrt lam) * 2
/-- Monomial 16 of `i` (`BoxEstar.monoData16`). -/
noncomputable def g16 (I : Inputs) (y L : ℝ) : ℝ := gco16 I * y ^ 2 * L⁻¹ * (fM8 L)
/-- Coefficient of monomial 17 of `i`. -/
noncomputable def gco17 (I : Inputs) : ℝ := (2 * chalfP 10000 * lam / Real.sqrt kapm) * 2
/-- Monomial 17 of `i` (`BoxEstar.monoData17`). -/
noncomputable def g17 (I : Inputs) (y L : ℝ) : ℝ := gco17 I * y * L⁻¹ * (fM9 I L)
/-- Coefficient of monomial 18 of `i`. -/
noncomputable def gco18 (I : Inputs) : ℝ := (1 / log2) * (c8bP 10000 / Real.pi) * 2
/-- Monomial 18 of `i` (`BoxEstar.monoData18`). -/
noncomputable def g18 (I : Inputs) (y L : ℝ) : ℝ := gco18 I * y ^ 4 * L⁻¹ * (fll L) * (fLk L) * (fAsh L) * (fM8 L)
/-- Coefficient of monomial 19 of `i`. -/
noncomputable def gco19 (I : Inputs) : ℝ := (c8bP 10000 / Real.pi) * 2
/-- Monomial 19 of `i` (`BoxEstar.monoData19`). -/
noncomputable def g19 (I : Inputs) (y L : ℝ) : ℝ := gco19 I * y ^ 4 * L⁻¹ * (fAsh L) * (fM10 I L) * (fM8 L)
/-- Coefficient of monomial 20 of `i`. -/
noncomputable def gco20 (I : Inputs) : ℝ := invs2pi * Real.sqrt w * (c8bP 10000 / Real.pi) * 2
/-- Monomial 20 of `i` (`BoxEstar.monoData20`). -/
noncomputable def g20 (I : Inputs) (y L : ℝ) : ℝ := gco20 I * y ^ 5 * L⁻¹ * (fAsh L) * (fM11 L) * (fM8 L)
/-- Coefficient of monomial 21 of `i`. -/
noncomputable def gco21 (I : Inputs) : ℝ := (1 / 2 : ℝ) * invs2pi * Real.sqrt w * (c8bP 10000 / Real.pi) * 2
/-- Monomial 21 of `i` (`BoxEstar.monoData21`). -/
noncomputable def g21 (I : Inputs) (y L : ℝ) : ℝ := gco21 I * y ^ 5 * L⁻¹ * (fAsh L) * (fPsh L) ^ 2 * (fM8 L)
/-- Coefficient of monomial 22 of `i`. -/
noncomputable def gco22 (I : Inputs) : ℝ := (c8bP 10000 / Real.pi * kap) * 2
/-- Monomial 22 of `i` (`BoxEstar.monoData22`). -/
noncomputable def g22 (I : Inputs) (y L : ℝ) : ℝ := gco22 I * y ^ 2 * L⁻¹ * (fAsh L) * (fM12 L)

/-- **Expansion** of `i` into its 13 monomials (verified, not assumed). -/
theorem iN_expand (I : Inputs) {N : ℝ} (hN : 1 < N) :
    iN I N = g10 I (xq N)⁻¹ (Real.log N) + g11 I (xq N)⁻¹ (Real.log N) + g12 I (xq N)⁻¹ (Real.log N) + g13 I (xq N)⁻¹ (Real.log N) + g14 I (xq N)⁻¹ (Real.log N) + g15 I (xq N)⁻¹ (Real.log N) + g16 I (xq N)⁻¹ (Real.log N) + g17 I (xq N)⁻¹ (Real.log N) + g18 I (xq N)⁻¹ (Real.log N) + g19 I (xq N)⁻¹ (Real.log N) + g20 I (xq N)⁻¹ (Real.log N) + g21 I (xq N)⁻¹ (Real.log N) + g22 I (xq N)⁻¹ (Real.log N) := by
  obtain ⟨hN0, hx, hL, h1, h4, h5, h6, h7⟩ := Nfacts hN
  simp only [iN, eIN, eA1N, XZN, XhN, h1shN, XTN, Jsh, fTh, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, gco10, gco11, gco12, gco13, gco14, gco15, gco16, gco17, gco18, gco19, gco20, gco21, gco22]
  simp only [fM1, fM2, fM3, fM4, fM5, fM6, fM7, fM8, fM9, fM10, fM11, fM12, fM13, fM14, fM15, fM16, fM17, fM18, fM19, f42]
  simp only [h1, h5, h6, h7]
  generalize xq N = x at hx h4 ⊢
  generalize Real.log N = L at hL ⊢
  subst h4
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := ne_facts
  have hn6 := hx.ne'
  have hn7 := hL.ne'
  field_simp
  try ring

noncomputable def bcl10 : List (ℝ × ℝ × ℝ) := []
noncomputable def gam10 : ℝ := gco10 Ifin
theorem bcl10_lo : ∀ p ∈ bcl10, p.2.2 ≤ p.2.1 := by
  intro p hp; simp [bcl10] at hp
theorem bcl10_pos : ∀ p ∈ bcl10, 0 < 30 + p.2.2 := by
  intro p hp; simp [bcl10] at hp
theorem bcl10_A7 : a7sum (bcl10.map fun p => (p.1, p.2.2)) 30 ≤ (((0 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam10_nonneg : 0 ≤ gam10 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  unfold gam10 gco10
  positivity
theorem g10_mono {N : ℝ} (hN : Nst ≤ N) : g10 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam10 (((0 : ℕ) : ℝ) / 4) (bcl10.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl10, List.map_nil, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 0]
  try simp only [Real.rpow_natCast]
  unfold g10 gam10
  ring
theorem g10_anti : AntitoneOn (fun N => g10 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam10_nonneg bcl10 bcl10_lo bcl10_pos bcl10_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g10_mono hN).symm)
theorem g10_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g10 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g10_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl10_lo bcl10_pos)]
  exact mul_nonneg gam10_nonneg (Real.exp_pos _).le

noncomputable def bcl11 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ))]
noncomputable def gam11 : ℝ := gco11 Ifin
theorem bcl11_lo : ∀ p ∈ bcl11, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> dsimp only <;> linarith [B1_clo]
theorem bcl11_pos : ∀ p ∈ bcl11, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> norm_num
theorem bcl11_A7 : a7sum (bcl11.map fun p => (p.1, p.2.2)) 30 ≤ (((0 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam11_nonneg : 0 ≤ gam11 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  unfold gam11 gco11
  positivity
theorem g11_mono {N : ℝ} (hN : Nst ≤ N) : g11 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam11 (((0 : ℕ) : ℝ) / 4) (bcl11.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl11, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 0]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g11 gam11
  rw [cB1_zero, add_zero]
  ring
theorem g11_anti : AntitoneOn (fun N => g11 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam11_nonneg bcl11 bcl11_lo bcl11_pos bcl11_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g11_mono hN).symm)
theorem g11_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g11 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g11_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl11_lo bcl11_pos)]
  exact mul_nonneg gam11_nonneg (Real.exp_pos _).le

noncomputable def bcl12 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM6 Ifin, ((-6 / 5 : ℝ) : ℝ))]
noncomputable def gam12 : ℝ := gco12 Ifin * (sM6 Ifin) ^ 1
theorem bcl12_lo : ∀ p ∈ bcl12, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, M6_clo]
theorem bcl12_pos : ∀ p ∈ bcl12, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl12_A7 : a7sum (bcl12.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl12, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam12_nonneg : 0 ≤ gam12 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M6_spos
  unfold gam12 gco12
  positivity
theorem g12_mono {N : ℝ} (hN : Nst ≤ N) : g12 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam12 (((2 : ℕ) : ℝ) / 4) (bcl12.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl12, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g12 gam12
  rw [M6_norm Ifin (Real.log N) M6_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g12_anti : AntitoneOn (fun N => g12 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam12_nonneg bcl12 bcl12_lo bcl12_pos bcl12_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g12_mono hN).symm)
theorem g12_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g12 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g12_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl12_lo bcl12_pos)]
  exact mul_nonneg gam12_nonneg (Real.exp_pos _).le

noncomputable def bcl13 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM7 Ifin, ((-6 / 5 : ℝ) : ℝ))]
noncomputable def gam13 : ℝ := gco13 Ifin * (sM7 Ifin) ^ 1
theorem bcl13_lo : ∀ p ∈ bcl13, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, M7_clo]
theorem bcl13_pos : ∀ p ∈ bcl13, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl13_A7 : a7sum (bcl13.map fun p => (p.1, p.2.2)) 30 ≤ (((4 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam13_nonneg : 0 ≤ gam13 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M7_spos
  unfold gam13 gco13
  positivity
theorem g13_mono {N : ℝ} (hN : Nst ≤ N) : g13 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam13 (((4 : ℕ) : ℝ) / 4) (bcl13.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl13, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 4]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g13 gam13
  rw [M7_norm Ifin (Real.log N) M7_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g13_anti : AntitoneOn (fun N => g13 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam13_nonneg bcl13 bcl13_lo bcl13_pos bcl13_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g13_mono hN).symm)
theorem g13_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g13 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g13_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl13_lo bcl13_pos)]
  exact mul_nonneg gam13_nonneg (Real.exp_pos _).le

noncomputable def bcl14 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ))]
noncomputable def gam14 : ℝ := gco14 Ifin
theorem bcl14_lo : ∀ p ∈ bcl14, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> dsimp only <;> linarith [B1_clo]
theorem bcl14_pos : ∀ p ∈ bcl14, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> norm_num
theorem bcl14_A7 : a7sum (bcl14.map fun p => (p.1, p.2.2)) 30 ≤ (((6 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl14, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam14_nonneg : 0 ≤ gam14 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  unfold gam14 gco14
  positivity
theorem g14_mono {N : ℝ} (hN : Nst ≤ N) : g14 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam14 (((6 : ℕ) : ℝ) / 4) (bcl14.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl14, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 6]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g14 gam14
  rw [cB1_zero, add_zero]
  ring
theorem g14_anti : AntitoneOn (fun N => g14 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam14_nonneg bcl14 bcl14_lo bcl14_pos bcl14_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g14_mono hN).symm)
theorem g14_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g14 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g14_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl14_lo bcl14_pos)]
  exact mul_nonneg gam14_nonneg (Real.exp_pos _).le

noncomputable def bcl15 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ))]
noncomputable def gam15 : ℝ := gco15 Ifin
theorem bcl15_lo : ∀ p ∈ bcl15, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> dsimp only <;> linarith [B1_clo]
theorem bcl15_pos : ∀ p ∈ bcl15, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> norm_num
theorem bcl15_A7 : a7sum (bcl15.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl15, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam15_nonneg : 0 ≤ gam15 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  unfold gam15 gco15
  positivity
theorem g15_mono {N : ℝ} (hN : Nst ≤ N) : g15 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam15 (((2 : ℕ) : ℝ) / 4) (bcl15.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl15, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g15 gam15
  rw [cB1_zero, add_zero]
  ring
theorem g15_anti : AntitoneOn (fun N => g15 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam15_nonneg bcl15 bcl15_lo bcl15_pos bcl15_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g15_mono hN).symm)
theorem g15_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g15 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g15_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl15_lo bcl15_pos)]
  exact mul_nonneg gam15_nonneg (Real.exp_pos _).le

noncomputable def bcl16 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam16 : ℝ := gco16 Ifin * (sM8) ^ 1
theorem bcl16_lo : ∀ p ∈ bcl16, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, M8_clo]
theorem bcl16_pos : ∀ p ∈ bcl16, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl16_A7 : a7sum (bcl16.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl16, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam16_nonneg : 0 ≤ gam16 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M8_spos
  unfold gam16 gco16
  positivity
theorem g16_mono {N : ℝ} (hN : Nst ≤ N) : g16 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam16 (((2 : ℕ) : ℝ) / 4) (bcl16.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl16, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g16 gam16
  rw [M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g16_anti : AntitoneOn (fun N => g16 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam16_nonneg bcl16 bcl16_lo bcl16_pos bcl16_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g16_mono hN).symm)
theorem g16_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g16 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g16_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl16_lo bcl16_pos)]
  exact mul_nonneg gam16_nonneg (Real.exp_pos _).le

noncomputable def bcl17 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM9 Ifin, ((963 / 50 : ℝ) : ℝ))]
noncomputable def gam17 : ℝ := gco17 Ifin * (sM9 Ifin) ^ 1
theorem bcl17_lo : ∀ p ∈ bcl17, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl17, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, M9_clo]
theorem bcl17_pos : ∀ p ∈ bcl17, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl17, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl17_A7 : a7sum (bcl17.map fun p => (p.1, p.2.2)) 30 ≤ (((1 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl17, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam17_nonneg : 0 ≤ gam17 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M9_spos
  unfold gam17 gco17
  positivity
theorem g17_mono {N : ℝ} (hN : Nst ≤ N) : g17 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam17 (((1 : ℕ) : ℝ) / 4) (bcl17.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl17, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 1]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g17 gam17
  rw [M9_norm Ifin (Real.log N) M9_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g17_anti : AntitoneOn (fun N => g17 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam17_nonneg bcl17 bcl17_lo bcl17_pos bcl17_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g17_mono hN).symm)
theorem g17_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g17 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g17_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl17_lo bcl17_pos)]
  exact mul_nonneg gam17_nonneg (Real.exp_pos _).le

noncomputable def bcl18 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB3, ((-16 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB7, ((87 / 20 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam18 : ℝ := gco18 Ifin * (sB3) ^ 1 * (sB4) ^ 1 * (sB7) ^ 1 * (sM8) ^ 1
theorem bcl18_lo : ∀ p ∈ bcl18, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl18, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B3_clo, B4_clo, B7_clo, M8_clo]
theorem bcl18_pos : ∀ p ∈ bcl18, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl18, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl18_A7 : a7sum (bcl18.map fun p => (p.1, p.2.2)) 30 ≤ (((4 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl18, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam18_nonneg : 0 ≤ gam18 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B3_spos
  have s1 := B4_spos
  have s2 := B7_spos
  have s3 := M8_spos
  unfold gam18 gco18
  positivity
theorem g18_mono {N : ℝ} (hN : Nst ≤ N) : g18 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam18 (((4 : ℕ) : ℝ) / 4) (bcl18.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl18, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 4]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g18 gam18
  rw [B3_norm (Real.log N) B3_spos.ne', B4_norm (Real.log N) B4_spos.ne', B7_norm (Real.log N) B7_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g18_anti : AntitoneOn (fun N => g18 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam18_nonneg bcl18 bcl18_lo bcl18_pos bcl18_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g18_mono hN).symm)
theorem g18_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g18 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g18_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl18_lo bcl18_pos)]
  exact mul_nonneg gam18_nonneg (Real.exp_pos _).le

noncomputable def bcl19 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB7, ((87 / 20 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM10 Ifin, ((-39 / 20 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam19 : ℝ := gco19 Ifin * (sB7) ^ 1 * (sM10) ^ 1 * (sM8) ^ 1
theorem bcl19_lo : ∀ p ∈ bcl19, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B7_clo, M10_clo, M8_clo]
theorem bcl19_pos : ∀ p ∈ bcl19, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl19_A7 : a7sum (bcl19.map fun p => (p.1, p.2.2)) 30 ≤ (((4 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl19, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam19_nonneg : 0 ≤ gam19 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B7_spos
  have s1 := M10_spos
  have s2 := M8_spos
  unfold gam19 gco19
  positivity
theorem g19_mono {N : ℝ} (hN : Nst ≤ N) : g19 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam19 (((4 : ℕ) : ℝ) / 4) (bcl19.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl19, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 4]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g19 gam19
  rw [B7_norm (Real.log N) B7_spos.ne', M10_norm Ifin (Real.log N) M10_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g19_anti : AntitoneOn (fun N => g19 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam19_nonneg bcl19 bcl19_lo bcl19_pos bcl19_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g19_mono hN).symm)
theorem g19_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g19 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g19_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl19_lo bcl19_pos)]
  exact mul_nonneg gam19_nonneg (Real.exp_pos _).le

noncomputable def bcl20 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB7, ((87 / 20 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM11, ((369 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam20 : ℝ := gco20 Ifin * (sB7) ^ 1 * (sM11) ^ 1 * (sM8) ^ 1
theorem bcl20_lo : ∀ p ∈ bcl20, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl20, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B7_clo, M11_clo, M8_clo]
theorem bcl20_pos : ∀ p ∈ bcl20, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl20, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl20_A7 : a7sum (bcl20.map fun p => (p.1, p.2.2)) 30 ≤ (((5 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl20, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam20_nonneg : 0 ≤ gam20 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B7_spos
  have s1 := M11_spos
  have s2 := M8_spos
  unfold gam20 gco20
  positivity
theorem g20_mono {N : ℝ} (hN : Nst ≤ N) : g20 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam20 (((5 : ℕ) : ℝ) / 4) (bcl20.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl20, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 5]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g20 gam20
  rw [B7_norm (Real.log N) B7_spos.ne', M11_norm (Real.log N) M11_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g20_anti : AntitoneOn (fun N => g20 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam20_nonneg bcl20 bcl20_lo bcl20_pos bcl20_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g20_mono hN).symm)
theorem g20_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g20 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g20_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl20_lo bcl20_pos)]
  exact mul_nonneg gam20_nonneg (Real.exp_pos _).le

noncomputable def bcl21 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB7, ((87 / 20 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB9, ((297 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam21 : ℝ := gco21 Ifin * (sB7) ^ 1 * (sB9) ^ 2 * (sM8) ^ 1
theorem bcl21_lo : ∀ p ∈ bcl21, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl21, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B7_clo, B9_clo, M8_clo]
theorem bcl21_pos : ∀ p ∈ bcl21, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl21, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl21_A7 : a7sum (bcl21.map fun p => (p.1, p.2.2)) 30 ≤ (((5 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl21, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam21_nonneg : 0 ≤ gam21 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B7_spos
  have s1 := B9_spos
  have s2 := M8_spos
  unfold gam21 gco21
  positivity
theorem g21_mono {N : ℝ} (hN : Nst ≤ N) : g21 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam21 (((5 : ℕ) : ℝ) / 4) (bcl21.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl21, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 5]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g21 gam21
  rw [B7_norm (Real.log N) B7_spos.ne', B9_norm (Real.log N) B9_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g21_anti : AntitoneOn (fun N => g21 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam21_nonneg bcl21 bcl21_lo bcl21_pos bcl21_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g21_mono hN).symm)
theorem g21_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g21 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g21_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl21_lo bcl21_pos)]
  exact mul_nonneg gam21_nonneg (Real.exp_pos _).le

noncomputable def bcl22 : List (ℝ × ℝ × ℝ) := [((-((1 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB7, ((87 / 20 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM12, ((-23 / 25 : ℝ) : ℝ))]
noncomputable def gam22 : ℝ := gco22 Ifin * (sB7) ^ 1 * (sM12) ^ 1
theorem bcl22_lo : ∀ p ∈ bcl22, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl22, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B7_clo, M12_clo]
theorem bcl22_pos : ∀ p ∈ bcl22, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl22, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl22_A7 : a7sum (bcl22.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl22, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam22_nonneg : 0 ≤ gam22 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B7_spos
  have s1 := M12_spos
  unfold gam22 gco22
  positivity
theorem g22_mono {N : ℝ} (hN : Nst ≤ N) : g22 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam22 (((2 : ℕ) : ℝ) / 4) (bcl22.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl22, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 1]
  try simp only [Real.rpow_natCast]
  unfold g22 gam22
  rw [B7_norm (Real.log N) B7_spos.ne', M12_norm (Real.log N) M12_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g22_anti : AntitoneOn (fun N => g22 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam22_nonneg bcl22 bcl22_lo bcl22_pos bcl22_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g22_mono hN).symm)
theorem g22_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g22 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g22_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl22_lo bcl22_pos)]
  exact mul_nonneg gam22_nonneg (Real.exp_pos _).le

theorem anti_iN : AntitoneOn (iN Ifin) (Ici Nst) := by
  have hsum : AntitoneOn (fun N => g10 Ifin (xq N)⁻¹ (Real.log N) + g11 Ifin (xq N)⁻¹ (Real.log N) + g12 Ifin (xq N)⁻¹ (Real.log N) + g13 Ifin (xq N)⁻¹ (Real.log N) + g14 Ifin (xq N)⁻¹ (Real.log N) + g15 Ifin (xq N)⁻¹ (Real.log N) + g16 Ifin (xq N)⁻¹ (Real.log N) + g17 Ifin (xq N)⁻¹ (Real.log N) + g18 Ifin (xq N)⁻¹ (Real.log N) + g19 Ifin (xq N)⁻¹ (Real.log N) + g20 Ifin (xq N)⁻¹ (Real.log N) + g21 Ifin (xq N)⁻¹ (Real.log N) + g22 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
    exact ((((((((((((g10_anti).add g11_anti).add g12_anti).add g13_anti).add g14_anti).add g15_anti).add g16_anti).add g17_anti).add g18_anti).add g19_anti).add g20_anti).add g21_anti).add g22_anti
  exact hsum.congr (fun N hN => (iN_expand Ifin (one_lt_of_Nst hN)).symm)
theorem nonneg_iN {N : ℝ} (hN : Nst ≤ N) : 0 ≤ iN Ifin N := by
  rw [iN_expand Ifin (one_lt_of_Nst hN)]
  have h0 := g10_nonneg hN
  have h1 := g11_nonneg hN
  have h2 := g12_nonneg hN
  have h3 := g13_nonneg hN
  have h4 := g14_nonneg hN
  have h5 := g15_nonneg hN
  have h6 := g16_nonneg hN
  have h7 := g17_nonneg hN
  have h8 := g18_nonneg hN
  have h9 := g19_nonneg hN
  have h10 := g20_nonneg hN
  have h11 := g21_nonneg hN
  have h12 := g22_nonneg hN
  linarith

/-! ## `JZn` -/
/-- Coefficient of monomial 23 of `JZn`. -/
noncomputable def gco23 (I : Inputs) : ℝ := (2 * lam ^ 2 / Real.pi * c8bP 10000)
/-- Monomial 23 of `JZn` (`BoxEstar.monoData23`). -/
noncomputable def g23 (I : Inputs) (y L : ℝ) : ℝ := gco23 I * y ^ 2 * L⁻¹ ^ 3 * (fM13 I L) ^ 2 * (fM8 L)
/-- Coefficient of monomial 24 of `JZn`. -/
noncomputable def gco24 (I : Inputs) : ℝ := (sqpi * (2 * lam ^ 2 / Real.pi * c8bP 10000)) + (sqpi * (2 * lam ^ 2 / Real.pi * c8bP 10000))
/-- Monomial 24 of `JZn` (`BoxEstar.monoData24`). -/
noncomputable def g24 (I : Inputs) (y L : ℝ) : ℝ := gco24 I * y ^ 2 * L⁻¹ ^ 3 * (fM13 I L) * (fM14 I L) * (fM8 L) * (Real.sqrt (fAsh L))
/-- Coefficient of monomial 25 of `JZn`. -/
noncomputable def gco25 (I : Inputs) : ℝ := sqpi * sqpi * (2 * lam ^ 2 / Real.pi * c8bP 10000)
/-- Monomial 25 of `JZn` (`BoxEstar.monoData25`). -/
noncomputable def g25 (I : Inputs) (y L : ℝ) : ℝ := gco25 I * y ^ 2 * L⁻¹ ^ 3 * (fM14 I L) ^ 2 * (fM8 L) * (Real.sqrt (fAsh L)) ^ 2

/-- **Expansion** of `JZn` into its 3 monomials (verified, not assumed). -/
theorem QJZ_expand (I : Inputs) {N : ℝ} (hN : 1 < N) :
    QJZ I N = g23 I (xq N)⁻¹ (Real.log N) + g24 I (xq N)⁻¹ (Real.log N) + g25 I (xq N)⁻¹ (Real.log N) := by
  obtain ⟨hN0, hx, hL, h1, h4, h5, h6, h7⟩ := Nfacts hN
  simp only [QJZ, JZN, ashN, lshN, g23, g24, g25, gco23, gco24, gco25]
  simp only [fM1, fM2, fM3, fM4, fM5, fM6, fM7, fM8, fM9, fM10, fM11, fM12, fM13, fM14, fM15, fM16, fM17, fM18, fM19, f42]
  simp only [h1, h5, h6, h7]
  generalize xq N = x at hx h4 ⊢
  generalize Real.log N = L at hL ⊢
  subst h4
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := ne_facts
  have hn6 := hx.ne'
  have hn7 := hL.ne'
  field_simp
  try ring

noncomputable def bcl23 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cM13 Ifin, ((1497 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam23 : ℝ := gco23 Ifin * (sM13 Ifin) ^ 2 * (sM8) ^ 1
theorem bcl23_lo : ∀ p ∈ bcl23, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl23, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, M13_clo, M8_clo]
theorem bcl23_pos : ∀ p ∈ bcl23, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl23, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl23_A7 : a7sum (bcl23.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl23, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam23_nonneg : 0 ≤ gam23 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M13_spos
  have s1 := M8_spos
  unfold gam23 gco23
  positivity
theorem g23_mono {N : ℝ} (hN : Nst ≤ N) : g23 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam23 (((2 : ℕ) : ℝ) / 4) (bcl23.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl23, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g23 gam23
  rw [M13_norm Ifin (Real.log N) M13_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g23_anti : AntitoneOn (fun N => g23 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam23_nonneg bcl23 bcl23_lo bcl23_pos bcl23_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g23_mono hN).symm)
theorem g23_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g23 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g23_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl23_lo bcl23_pos)]
  exact mul_nonneg gam23_nonneg (Real.exp_pos _).le

noncomputable def bcl24 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), ((1 / 2 : ℝ), cB7, ((87 / 20 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM13 Ifin, ((1497 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM14 Ifin, ((1981 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam24 : ℝ := gco24 Ifin * (sM13 Ifin) ^ 1 * (sM14 Ifin) ^ 1 * (sM8) ^ 1 * Real.sqrt sB7 ^ 1
theorem bcl24_lo : ∀ p ∈ bcl24, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl24, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B7_clo, M13_clo, M14_clo, M8_clo]
theorem bcl24_pos : ∀ p ∈ bcl24, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl24, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl24_A7 : a7sum (bcl24.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl24, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam24_nonneg : 0 ≤ gam24 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B7_spos
  have s1 := M13_spos
  have s2 := M14_spos
  have s3 := M8_spos
  unfold gam24 gco24
  positivity
theorem g24_mono {N : ℝ} (hN : Nst ≤ N) : g24 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam24 (((2 : ℕ) : ℝ) / 4) (bcl24.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl24, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3, rpow_half (u := Real.log N + cB7) (by linarith [B7_clo])]
  try simp only [Real.rpow_natCast]
  unfold g24 gam24
  rw [M13_norm Ifin (Real.log N) M13_spos.ne', M14_norm Ifin (Real.log N) M14_spos.ne', M8_norm (Real.log N) M8_spos.ne', B7_norm (Real.log N) B7_spos.ne', Real.sqrt_mul B7_spos.le]
  rw [cB1_zero, add_zero]
  ring
theorem g24_anti : AntitoneOn (fun N => g24 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam24_nonneg bcl24 bcl24_lo bcl24_pos bcl24_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g24_mono hN).symm)
theorem g24_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g24 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g24_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl24_lo bcl24_pos)]
  exact mul_nonneg gam24_nonneg (Real.exp_pos _).le

noncomputable def bcl25 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB7, ((87 / 20 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cM14 Ifin, ((1981 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam25 : ℝ := gco25 Ifin * (sM14 Ifin) ^ 2 * (sM8) ^ 1 * sB7
theorem bcl25_lo : ∀ p ∈ bcl25, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl25, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B7_clo, M14_clo, M8_clo]
theorem bcl25_pos : ∀ p ∈ bcl25, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl25, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl25_A7 : a7sum (bcl25.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl25, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam25_nonneg : 0 ≤ gam25 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B7_spos
  have s1 := M14_spos
  have s2 := M8_spos
  unfold gam25 gco25
  positivity
theorem g25_mono {N : ℝ} (hN : Nst ≤ N) : g25 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam25 (((2 : ℕ) : ℝ) / 4) (bcl25.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl25, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g25 gam25
  rw [Real.sq_sqrt (by rw [B7_norm (Real.log N) B7_spos.ne']; have := B7_spos; nlinarith [B7_clo])]
  rw [M14_norm Ifin (Real.log N) M14_spos.ne', M8_norm (Real.log N) M8_spos.ne', B7_norm (Real.log N) B7_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g25_anti : AntitoneOn (fun N => g25 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam25_nonneg bcl25 bcl25_lo bcl25_pos bcl25_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g25_mono hN).symm)
theorem g25_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g25 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g25_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl25_lo bcl25_pos)]
  exact mul_nonneg gam25_nonneg (Real.exp_pos _).le

theorem anti_QJZ : AntitoneOn (QJZ Ifin) (Ici Nst) := by
  have hsum : AntitoneOn (fun N => g23 Ifin (xq N)⁻¹ (Real.log N) + g24 Ifin (xq N)⁻¹ (Real.log N) + g25 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
    exact ((g23_anti).add g24_anti).add g25_anti
  exact hsum.congr (fun N hN => (QJZ_expand Ifin (one_lt_of_Nst hN)).symm)
theorem nonneg_QJZ {N : ℝ} (hN : Nst ≤ N) : 0 ≤ QJZ Ifin N := by
  rw [QJZ_expand Ifin (one_lt_of_Nst hN)]
  have h0 := g23_nonneg hN
  have h1 := g24_nonneg hN
  have h2 := g25_nonneg hN
  linarith

/-! ## `JHn` -/
/-- Coefficient of monomial 26 of `JHn`. -/
noncomputable def gco26 (I : Inputs) : ℝ := (lam / 2 * c8bP 10000)
/-- Monomial 26 of `JHn` (`BoxEstar.monoData26`). -/
noncomputable def g26 (I : Inputs) (y L : ℝ) : ℝ := gco26 I * y ^ 6 * L⁻¹ ^ 3 * (fM15 I L) ^ 2 * (fM8 L)
/-- Coefficient of monomial 27 of `JHn`. -/
noncomputable def gco27 (I : Inputs) : ℝ := ((1 / log2) * 2 * (lam / 2 * c8bP 10000)) + ((1 / log2) * 2 * (lam / 2 * c8bP 10000))
/-- Monomial 27 of `JHn` (`BoxEstar.monoData27`). -/
noncomputable def g27 (I : Inputs) (y L : ℝ) : ℝ := gco27 I * y ^ 6 * L⁻¹ ^ 3 * (fll L) * (fLk L) * (fM15 I L) * (fM8 L)
/-- Coefficient of monomial 28 of `JHn`. -/
noncomputable def gco28 (I : Inputs) : ℝ := (invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + (invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000))
/-- Monomial 28 of `JHn` (`BoxEstar.monoData28`). -/
noncomputable def g28 (I : Inputs) (y L : ℝ) : ℝ := gco28 I * y ^ 7 * L⁻¹ ^ 3 * (fM15 I L) * (fM16 L) * (fM2 L) * (fM8 L)
/-- Coefficient of monomial 29 of `JHn`. -/
noncomputable def gco29 (I : Inputs) : ℝ := ((1 / 2 : ℝ) * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + ((1 / 2 : ℝ) * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000))
/-- Monomial 29 of `JHn` (`BoxEstar.monoData29`). -/
noncomputable def g29 (I : Inputs) (y L : ℝ) : ℝ := gco29 I * y ^ 7 * L⁻¹ ^ 3 * (fPsh L) ^ 2 * (fM15 I L) * (fM8 L)
/-- Coefficient of monomial 30 of `JHn`. -/
noncomputable def gco30 (I : Inputs) : ℝ := (invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + (invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000))
/-- Monomial 30 of `JHn` (`BoxEstar.monoData30`). -/
noncomputable def g30 (I : Inputs) (y L : ℝ) : ℝ := gco30 I * y ^ 7 * L⁻¹ ^ 3 * (fM15 I L) * (fM17 L) * (fM8 L)
/-- Coefficient of monomial 31 of `JHn`. -/
noncomputable def gco31 (I : Inputs) : ℝ := (1 / log2) * 2 * (1 / log2) * 2 * (lam / 2 * c8bP 10000)
/-- Monomial 31 of `JHn` (`BoxEstar.monoData31`). -/
noncomputable def g31 (I : Inputs) (y L : ℝ) : ℝ := gco31 I * y ^ 6 * L⁻¹ ^ 3 * (fll L) ^ 2 * (fLk L) ^ 2 * (fM8 L)
/-- Coefficient of monomial 32 of `JHn`. -/
noncomputable def gco32 (I : Inputs) : ℝ := ((1 / log2) * 2 * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + (invs2pi * Real.sqrt w * (1 / log2) * 2 * (lam / 2 * c8bP 10000))
/-- Monomial 32 of `JHn` (`BoxEstar.monoData32`). -/
noncomputable def g32 (I : Inputs) (y L : ℝ) : ℝ := gco32 I * y ^ 7 * L⁻¹ ^ 3 * (fll L) * (fLk L) * (fM16 L) * (fM2 L) * (fM8 L)
/-- Coefficient of monomial 33 of `JHn`. -/
noncomputable def gco33 (I : Inputs) : ℝ := ((1 / log2) * 2 * (1 / 2 : ℝ) * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + ((1 / 2 : ℝ) * invs2pi * Real.sqrt w * (1 / log2) * 2 * (lam / 2 * c8bP 10000))
/-- Monomial 33 of `JHn` (`BoxEstar.monoData33`). -/
noncomputable def g33 (I : Inputs) (y L : ℝ) : ℝ := gco33 I * y ^ 7 * L⁻¹ ^ 3 * (fll L) * (fLk L) * (fPsh L) ^ 2 * (fM8 L)
/-- Coefficient of monomial 34 of `JHn`. -/
noncomputable def gco34 (I : Inputs) : ℝ := ((1 / log2) * 2 * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + (invs2pi * Real.sqrt w * (1 / log2) * 2 * (lam / 2 * c8bP 10000))
/-- Monomial 34 of `JHn` (`BoxEstar.monoData34`). -/
noncomputable def g34 (I : Inputs) (y L : ℝ) : ℝ := gco34 I * y ^ 7 * L⁻¹ ^ 3 * (fll L) * (fLk L) * (fM17 L) * (fM8 L)
/-- Coefficient of monomial 35 of `JHn`. -/
noncomputable def gco35 (I : Inputs) : ℝ := invs2pi * Real.sqrt w * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)
/-- Monomial 35 of `JHn` (`BoxEstar.monoData35`). -/
noncomputable def g35 (I : Inputs) (y L : ℝ) : ℝ := gco35 I * y ^ 8 * L⁻¹ ^ 3 * (fM16 L) ^ 2 * (fM2 L) ^ 2 * (fM8 L)
/-- Coefficient of monomial 36 of `JHn`. -/
noncomputable def gco36 (I : Inputs) : ℝ := (invs2pi * Real.sqrt w * (1 / 2 : ℝ) * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + ((1 / 2 : ℝ) * invs2pi * Real.sqrt w * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000))
/-- Monomial 36 of `JHn` (`BoxEstar.monoData36`). -/
noncomputable def g36 (I : Inputs) (y L : ℝ) : ℝ := gco36 I * y ^ 8 * L⁻¹ ^ 3 * (fPsh L) ^ 2 * (fM16 L) * (fM2 L) * (fM8 L)
/-- Coefficient of monomial 37 of `JHn`. -/
noncomputable def gco37 (I : Inputs) : ℝ := (invs2pi * Real.sqrt w * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + (invs2pi * Real.sqrt w * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000))
/-- Monomial 37 of `JHn` (`BoxEstar.monoData37`). -/
noncomputable def g37 (I : Inputs) (y L : ℝ) : ℝ := gco37 I * y ^ 8 * L⁻¹ ^ 3 * (fM16 L) * (fM17 L) * (fM2 L) * (fM8 L)
/-- Coefficient of monomial 38 of `JHn`. -/
noncomputable def gco38 (I : Inputs) : ℝ := (1 / 2 : ℝ) * invs2pi * Real.sqrt w * (1 / 2 : ℝ) * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)
/-- Monomial 38 of `JHn` (`BoxEstar.monoData38`). -/
noncomputable def g38 (I : Inputs) (y L : ℝ) : ℝ := gco38 I * y ^ 8 * L⁻¹ ^ 3 * (fPsh L) ^ 4 * (fM8 L)
/-- Coefficient of monomial 39 of `JHn`. -/
noncomputable def gco39 (I : Inputs) : ℝ := ((1 / 2 : ℝ) * invs2pi * Real.sqrt w * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)) + (invs2pi * Real.sqrt w * (1 / 2 : ℝ) * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000))
/-- Monomial 39 of `JHn` (`BoxEstar.monoData39`). -/
noncomputable def g39 (I : Inputs) (y L : ℝ) : ℝ := gco39 I * y ^ 8 * L⁻¹ ^ 3 * (fPsh L) ^ 2 * (fM17 L) * (fM8 L)
/-- Coefficient of monomial 40 of `JHn`. -/
noncomputable def gco40 (I : Inputs) : ℝ := invs2pi * Real.sqrt w * invs2pi * Real.sqrt w * (lam / 2 * c8bP 10000)
/-- Monomial 40 of `JHn` (`BoxEstar.monoData40`). -/
noncomputable def g40 (I : Inputs) (y L : ℝ) : ℝ := gco40 I * y ^ 8 * L⁻¹ ^ 3 * (fM17 L) ^ 2 * (fM8 L)

/-- **Expansion** of `JHn` into its 15 monomials (verified, not assumed). -/
theorem QJH_expand (I : Inputs) {N : ℝ} (hN : 1 < N) :
    QJH I N = g26 I (xq N)⁻¹ (Real.log N) + g27 I (xq N)⁻¹ (Real.log N) + g28 I (xq N)⁻¹ (Real.log N) + g29 I (xq N)⁻¹ (Real.log N) + g30 I (xq N)⁻¹ (Real.log N) + g31 I (xq N)⁻¹ (Real.log N) + g32 I (xq N)⁻¹ (Real.log N) + g33 I (xq N)⁻¹ (Real.log N) + g34 I (xq N)⁻¹ (Real.log N) + g35 I (xq N)⁻¹ (Real.log N) + g36 I (xq N)⁻¹ (Real.log N) + g37 I (xq N)⁻¹ (Real.log N) + g38 I (xq N)⁻¹ (Real.log N) + g39 I (xq N)⁻¹ (Real.log N) + g40 I (xq N)⁻¹ (Real.log N) := by
  obtain ⟨hN0, hx, hL, h1, h4, h5, h6, h7⟩ := Nfacts hN
  simp only [QJH, JHN, hQN, Rsh, Jsh, fTh, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38, g39, g40, gco26, gco27, gco28, gco29, gco30, gco31, gco32, gco33, gco34, gco35, gco36, gco37, gco38, gco39, gco40]
  simp only [fM1, fM2, fM3, fM4, fM5, fM6, fM7, fM8, fM9, fM10, fM11, fM12, fM13, fM14, fM15, fM16, fM17, fM18, fM19, f42]
  simp only [h1, h5, h6, h7]
  generalize xq N = x at hx h4 ⊢
  generalize Real.log N = L at hL ⊢
  subst h4
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := ne_facts
  have hn6 := hx.ne'
  have hn7 := hL.ne'
  field_simp
  try ring

noncomputable def bcl26 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cM15 Ifin, ((763 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam26 : ℝ := gco26 Ifin * (sM15 Ifin) ^ 2 * (sM8) ^ 1
theorem bcl26_lo : ∀ p ∈ bcl26, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl26, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, M15_clo, M8_clo]
theorem bcl26_pos : ∀ p ∈ bcl26, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl26, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl26_A7 : a7sum (bcl26.map fun p => (p.1, p.2.2)) 30 ≤ (((6 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl26, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam26_nonneg : 0 ≤ gam26 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M15_spos
  have s1 := M8_spos
  unfold gam26 gco26
  positivity
theorem g26_mono {N : ℝ} (hN : Nst ≤ N) : g26 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam26 (((6 : ℕ) : ℝ) / 4) (bcl26.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl26, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 6]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g26 gam26
  rw [M15_norm Ifin (Real.log N) M15_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g26_anti : AntitoneOn (fun N => g26 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam26_nonneg bcl26 bcl26_lo bcl26_pos bcl26_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g26_mono hN).symm)
theorem g26_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g26 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g26_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl26_lo bcl26_pos)]
  exact mul_nonneg gam26_nonneg (Real.exp_pos _).le

noncomputable def bcl27 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB3, ((-16 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM15 Ifin, ((763 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam27 : ℝ := gco27 Ifin * (sB3) ^ 1 * (sB4) ^ 1 * (sM15 Ifin) ^ 1 * (sM8) ^ 1
theorem bcl27_lo : ∀ p ∈ bcl27, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B3_clo, B4_clo, M15_clo, M8_clo]
theorem bcl27_pos : ∀ p ∈ bcl27, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl27_A7 : a7sum (bcl27.map fun p => (p.1, p.2.2)) 30 ≤ (((6 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl27, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam27_nonneg : 0 ≤ gam27 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B3_spos
  have s1 := B4_spos
  have s2 := M15_spos
  have s3 := M8_spos
  unfold gam27 gco27
  positivity
theorem g27_mono {N : ℝ} (hN : Nst ≤ N) : g27 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam27 (((6 : ℕ) : ℝ) / 4) (bcl27.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl27, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 6]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g27 gam27
  rw [B3_norm (Real.log N) B3_spos.ne', B4_norm (Real.log N) B4_spos.ne', M15_norm Ifin (Real.log N) M15_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g27_anti : AntitoneOn (fun N => g27 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam27_nonneg bcl27 bcl27_lo bcl27_pos bcl27_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g27_mono hN).symm)
theorem g27_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g27 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g27_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl27_lo bcl27_pos)]
  exact mul_nonneg gam27_nonneg (Real.exp_pos _).le

noncomputable def bcl28 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM15 Ifin, ((763 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM16, ((311 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM2, ((1129 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam28 : ℝ := gco28 Ifin * (sM15 Ifin) ^ 1 * (sM16) ^ 1 * (sM2) ^ 1 * (sM8) ^ 1
theorem bcl28_lo : ∀ p ∈ bcl28, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl28, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, M15_clo, M16_clo, M2_clo, M8_clo]
theorem bcl28_pos : ∀ p ∈ bcl28, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl28, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl28_A7 : a7sum (bcl28.map fun p => (p.1, p.2.2)) 30 ≤ (((7 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl28, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam28_nonneg : 0 ≤ gam28 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M15_spos
  have s1 := M16_spos
  have s2 := M2_spos
  have s3 := M8_spos
  unfold gam28 gco28
  positivity
theorem g28_mono {N : ℝ} (hN : Nst ≤ N) : g28 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam28 (((7 : ℕ) : ℝ) / 4) (bcl28.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl28, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 7]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g28 gam28
  rw [M15_norm Ifin (Real.log N) M15_spos.ne', M16_norm (Real.log N) M16_spos.ne', M2_norm (Real.log N) M2_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g28_anti : AntitoneOn (fun N => g28 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam28_nonneg bcl28 bcl28_lo bcl28_pos bcl28_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g28_mono hN).symm)
theorem g28_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g28 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g28_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl28_lo bcl28_pos)]
  exact mul_nonneg gam28_nonneg (Real.exp_pos _).le

noncomputable def bcl29 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB9, ((297 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM15 Ifin, ((763 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam29 : ℝ := gco29 Ifin * (sB9) ^ 2 * (sM15 Ifin) ^ 1 * (sM8) ^ 1
theorem bcl29_lo : ∀ p ∈ bcl29, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl29, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B9_clo, M15_clo, M8_clo]
theorem bcl29_pos : ∀ p ∈ bcl29, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl29, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl29_A7 : a7sum (bcl29.map fun p => (p.1, p.2.2)) 30 ≤ (((7 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl29, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam29_nonneg : 0 ≤ gam29 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B9_spos
  have s1 := M15_spos
  have s2 := M8_spos
  unfold gam29 gco29
  positivity
theorem g29_mono {N : ℝ} (hN : Nst ≤ N) : g29 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam29 (((7 : ℕ) : ℝ) / 4) (bcl29.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl29, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 7]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g29 gam29
  rw [B9_norm (Real.log N) B9_spos.ne', M15_norm Ifin (Real.log N) M15_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g29_anti : AntitoneOn (fun N => g29 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam29_nonneg bcl29 bcl29_lo bcl29_pos bcl29_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g29_mono hN).symm)
theorem g29_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g29 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g29_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl29_lo bcl29_pos)]
  exact mul_nonneg gam29_nonneg (Real.exp_pos _).le

noncomputable def bcl30 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM15 Ifin, ((763 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM17, ((697 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam30 : ℝ := gco30 Ifin * (sM15 Ifin) ^ 1 * (sM17) ^ 1 * (sM8) ^ 1
theorem bcl30_lo : ∀ p ∈ bcl30, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl30, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, M15_clo, M17_clo, M8_clo]
theorem bcl30_pos : ∀ p ∈ bcl30, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl30, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl30_A7 : a7sum (bcl30.map fun p => (p.1, p.2.2)) 30 ≤ (((7 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl30, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam30_nonneg : 0 ≤ gam30 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M15_spos
  have s1 := M17_spos
  have s2 := M8_spos
  unfold gam30 gco30
  positivity
theorem g30_mono {N : ℝ} (hN : Nst ≤ N) : g30 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam30 (((7 : ℕ) : ℝ) / 4) (bcl30.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl30, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 7]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g30 gam30
  rw [M15_norm Ifin (Real.log N) M15_spos.ne', M17_norm (Real.log N) M17_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g30_anti : AntitoneOn (fun N => g30 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam30_nonneg bcl30 bcl30_lo bcl30_pos bcl30_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g30_mono hN).symm)
theorem g30_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g30 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g30_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl30_lo bcl30_pos)]
  exact mul_nonneg gam30_nonneg (Real.exp_pos _).le

noncomputable def bcl31 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB3, ((-16 / 25 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam31 : ℝ := gco31 Ifin * (sB3) ^ 2 * (sB4) ^ 2 * (sM8) ^ 1
theorem bcl31_lo : ∀ p ∈ bcl31, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl31, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B3_clo, B4_clo, M8_clo]
theorem bcl31_pos : ∀ p ∈ bcl31, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl31, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl31_A7 : a7sum (bcl31.map fun p => (p.1, p.2.2)) 30 ≤ (((6 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl31, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam31_nonneg : 0 ≤ gam31 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B3_spos
  have s1 := B4_spos
  have s2 := M8_spos
  unfold gam31 gco31
  positivity
theorem g31_mono {N : ℝ} (hN : Nst ≤ N) : g31 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam31 (((6 : ℕ) : ℝ) / 4) (bcl31.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl31, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 6]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g31 gam31
  rw [B3_norm (Real.log N) B3_spos.ne', B4_norm (Real.log N) B4_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g31_anti : AntitoneOn (fun N => g31 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam31_nonneg bcl31 bcl31_lo bcl31_pos bcl31_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g31_mono hN).symm)
theorem g31_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g31 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g31_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl31_lo bcl31_pos)]
  exact mul_nonneg gam31_nonneg (Real.exp_pos _).le

noncomputable def bcl32 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB3, ((-16 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM16, ((311 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM2, ((1129 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam32 : ℝ := gco32 Ifin * (sB3) ^ 1 * (sB4) ^ 1 * (sM16) ^ 1 * (sM2) ^ 1 * (sM8) ^ 1
theorem bcl32_lo : ∀ p ∈ bcl32, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl32, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B3_clo, B4_clo, M16_clo, M2_clo, M8_clo]
theorem bcl32_pos : ∀ p ∈ bcl32, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl32, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl32_A7 : a7sum (bcl32.map fun p => (p.1, p.2.2)) 30 ≤ (((7 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl32, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam32_nonneg : 0 ≤ gam32 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B3_spos
  have s1 := B4_spos
  have s2 := M16_spos
  have s3 := M2_spos
  have s4 := M8_spos
  unfold gam32 gco32
  positivity
theorem g32_mono {N : ℝ} (hN : Nst ≤ N) : g32 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam32 (((7 : ℕ) : ℝ) / 4) (bcl32.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl32, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 7]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g32 gam32
  rw [B3_norm (Real.log N) B3_spos.ne', B4_norm (Real.log N) B4_spos.ne', M16_norm (Real.log N) M16_spos.ne', M2_norm (Real.log N) M2_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g32_anti : AntitoneOn (fun N => g32 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam32_nonneg bcl32 bcl32_lo bcl32_pos bcl32_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g32_mono hN).symm)
theorem g32_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g32 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g32_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl32_lo bcl32_pos)]
  exact mul_nonneg gam32_nonneg (Real.exp_pos _).le

noncomputable def bcl33 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB3, ((-16 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB9, ((297 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam33 : ℝ := gco33 Ifin * (sB3) ^ 1 * (sB4) ^ 1 * (sB9) ^ 2 * (sM8) ^ 1
theorem bcl33_lo : ∀ p ∈ bcl33, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl33, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B3_clo, B4_clo, B9_clo, M8_clo]
theorem bcl33_pos : ∀ p ∈ bcl33, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl33, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl33_A7 : a7sum (bcl33.map fun p => (p.1, p.2.2)) 30 ≤ (((7 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl33, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam33_nonneg : 0 ≤ gam33 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B3_spos
  have s1 := B4_spos
  have s2 := B9_spos
  have s3 := M8_spos
  unfold gam33 gco33
  positivity
theorem g33_mono {N : ℝ} (hN : Nst ≤ N) : g33 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam33 (((7 : ℕ) : ℝ) / 4) (bcl33.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl33, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 7]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g33 gam33
  rw [B3_norm (Real.log N) B3_spos.ne', B4_norm (Real.log N) B4_spos.ne', B9_norm (Real.log N) B9_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g33_anti : AntitoneOn (fun N => g33 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam33_nonneg bcl33 bcl33_lo bcl33_pos bcl33_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g33_mono hN).symm)
theorem g33_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g33 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g33_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl33_lo bcl33_pos)]
  exact mul_nonneg gam33_nonneg (Real.exp_pos _).le

noncomputable def bcl34 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB3, ((-16 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cB4, ((-49 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM17, ((697 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam34 : ℝ := gco34 Ifin * (sB3) ^ 1 * (sB4) ^ 1 * (sM17) ^ 1 * (sM8) ^ 1
theorem bcl34_lo : ∀ p ∈ bcl34, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl34, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B3_clo, B4_clo, M17_clo, M8_clo]
theorem bcl34_pos : ∀ p ∈ bcl34, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl34, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl34_A7 : a7sum (bcl34.map fun p => (p.1, p.2.2)) 30 ≤ (((7 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl34, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam34_nonneg : 0 ≤ gam34 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B3_spos
  have s1 := B4_spos
  have s2 := M17_spos
  have s3 := M8_spos
  unfold gam34 gco34
  positivity
theorem g34_mono {N : ℝ} (hN : Nst ≤ N) : g34 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam34 (((7 : ℕ) : ℝ) / 4) (bcl34.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl34, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 7]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g34 gam34
  rw [B3_norm (Real.log N) B3_spos.ne', B4_norm (Real.log N) B4_spos.ne', M17_norm (Real.log N) M17_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g34_anti : AntitoneOn (fun N => g34 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam34_nonneg bcl34 bcl34_lo bcl34_pos bcl34_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g34_mono hN).symm)
theorem g34_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g34 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g34_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl34_lo bcl34_pos)]
  exact mul_nonneg gam34_nonneg (Real.exp_pos _).le

noncomputable def bcl35 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cM16, ((311 / 25 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cM2, ((1129 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam35 : ℝ := gco35 Ifin * (sM16) ^ 2 * (sM2) ^ 2 * (sM8) ^ 1
theorem bcl35_lo : ∀ p ∈ bcl35, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl35, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, M16_clo, M2_clo, M8_clo]
theorem bcl35_pos : ∀ p ∈ bcl35, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl35, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl35_A7 : a7sum (bcl35.map fun p => (p.1, p.2.2)) 30 ≤ (((8 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl35, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam35_nonneg : 0 ≤ gam35 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M16_spos
  have s1 := M2_spos
  have s2 := M8_spos
  unfold gam35 gco35
  positivity
theorem g35_mono {N : ℝ} (hN : Nst ≤ N) : g35 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam35 (((8 : ℕ) : ℝ) / 4) (bcl35.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl35, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 8]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g35 gam35
  rw [M16_norm (Real.log N) M16_spos.ne', M2_norm (Real.log N) M2_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g35_anti : AntitoneOn (fun N => g35 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam35_nonneg bcl35 bcl35_lo bcl35_pos bcl35_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g35_mono hN).symm)
theorem g35_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g35 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g35_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl35_lo bcl35_pos)]
  exact mul_nonneg gam35_nonneg (Real.exp_pos _).le

noncomputable def bcl36 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB9, ((297 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM16, ((311 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM2, ((1129 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam36 : ℝ := gco36 Ifin * (sB9) ^ 2 * (sM16) ^ 1 * (sM2) ^ 1 * (sM8) ^ 1
theorem bcl36_lo : ∀ p ∈ bcl36, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl36, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B9_clo, M16_clo, M2_clo, M8_clo]
theorem bcl36_pos : ∀ p ∈ bcl36, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl36, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl36_A7 : a7sum (bcl36.map fun p => (p.1, p.2.2)) 30 ≤ (((8 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl36, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam36_nonneg : 0 ≤ gam36 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B9_spos
  have s1 := M16_spos
  have s2 := M2_spos
  have s3 := M8_spos
  unfold gam36 gco36
  positivity
theorem g36_mono {N : ℝ} (hN : Nst ≤ N) : g36 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam36 (((8 : ℕ) : ℝ) / 4) (bcl36.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl36, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 8]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g36 gam36
  rw [B9_norm (Real.log N) B9_spos.ne', M16_norm (Real.log N) M16_spos.ne', M2_norm (Real.log N) M2_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g36_anti : AntitoneOn (fun N => g36 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam36_nonneg bcl36 bcl36_lo bcl36_pos bcl36_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g36_mono hN).symm)
theorem g36_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g36 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g36_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl36_lo bcl36_pos)]
  exact mul_nonneg gam36_nonneg (Real.exp_pos _).le

noncomputable def bcl37 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM16, ((311 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM17, ((697 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM2, ((1129 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam37 : ℝ := gco37 Ifin * (sM16) ^ 1 * (sM17) ^ 1 * (sM2) ^ 1 * (sM8) ^ 1
theorem bcl37_lo : ∀ p ∈ bcl37, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl37, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, M16_clo, M17_clo, M2_clo, M8_clo]
theorem bcl37_pos : ∀ p ∈ bcl37, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl37, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num
theorem bcl37_A7 : a7sum (bcl37.map fun p => (p.1, p.2.2)) 30 ≤ (((8 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl37, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam37_nonneg : 0 ≤ gam37 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M16_spos
  have s1 := M17_spos
  have s2 := M2_spos
  have s3 := M8_spos
  unfold gam37 gco37
  positivity
theorem g37_mono {N : ℝ} (hN : Nst ≤ N) : g37 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam37 (((8 : ℕ) : ℝ) / 4) (bcl37.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl37, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 8]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g37 gam37
  rw [M16_norm (Real.log N) M16_spos.ne', M17_norm (Real.log N) M17_spos.ne', M2_norm (Real.log N) M2_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g37_anti : AntitoneOn (fun N => g37 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam37_nonneg bcl37 bcl37_lo bcl37_pos bcl37_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g37_mono hN).symm)
theorem g37_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g37 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g37_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl37_lo bcl37_pos)]
  exact mul_nonneg gam37_nonneg (Real.exp_pos _).le

noncomputable def bcl38 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((4 : ℕ) : ℝ), cB9, ((297 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam38 : ℝ := gco38 Ifin * (sB9) ^ 4 * (sM8) ^ 1
theorem bcl38_lo : ∀ p ∈ bcl38, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl38, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B9_clo, M8_clo]
theorem bcl38_pos : ∀ p ∈ bcl38, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl38, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl38_A7 : a7sum (bcl38.map fun p => (p.1, p.2.2)) 30 ≤ (((8 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl38, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam38_nonneg : 0 ≤ gam38 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B9_spos
  have s1 := M8_spos
  unfold gam38 gco38
  positivity
theorem g38_mono {N : ℝ} (hN : Nst ≤ N) : g38 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam38 (((8 : ℕ) : ℝ) / 4) (bcl38.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl38, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 8]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g38 gam38
  rw [B9_norm (Real.log N) B9_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g38_anti : AntitoneOn (fun N => g38 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam38_nonneg bcl38 bcl38_lo bcl38_pos bcl38_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g38_mono hN).symm)
theorem g38_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g38 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g38_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl38_lo bcl38_pos)]
  exact mul_nonneg gam38_nonneg (Real.exp_pos _).le

noncomputable def bcl39 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB9, ((297 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM17, ((697 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam39 : ℝ := gco39 Ifin * (sB9) ^ 2 * (sM17) ^ 1 * (sM8) ^ 1
theorem bcl39_lo : ∀ p ∈ bcl39, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl39, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B9_clo, M17_clo, M8_clo]
theorem bcl39_pos : ∀ p ∈ bcl39, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl39, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num
theorem bcl39_A7 : a7sum (bcl39.map fun p => (p.1, p.2.2)) 30 ≤ (((8 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl39, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam39_nonneg : 0 ≤ gam39 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B9_spos
  have s1 := M17_spos
  have s2 := M8_spos
  unfold gam39 gco39
  positivity
theorem g39_mono {N : ℝ} (hN : Nst ≤ N) : g39 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam39 (((8 : ℕ) : ℝ) / 4) (bcl39.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl39, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 8]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g39 gam39
  rw [B9_norm (Real.log N) B9_spos.ne', M17_norm (Real.log N) M17_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g39_anti : AntitoneOn (fun N => g39 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam39_nonneg bcl39 bcl39_lo bcl39_pos bcl39_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g39_mono hN).symm)
theorem g39_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g39 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g39_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl39_lo bcl39_pos)]
  exact mul_nonneg gam39_nonneg (Real.exp_pos _).le

noncomputable def bcl40 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cM17, ((697 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM8, ((1 / 25 : ℝ) : ℝ))]
noncomputable def gam40 : ℝ := gco40 Ifin * (sM17) ^ 2 * (sM8) ^ 1
theorem bcl40_lo : ∀ p ∈ bcl40, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl40, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, M17_clo, M8_clo]
theorem bcl40_pos : ∀ p ∈ bcl40, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl40, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl40_A7 : a7sum (bcl40.map fun p => (p.1, p.2.2)) 30 ≤ (((8 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl40, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam40_nonneg : 0 ≤ gam40 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M17_spos
  have s1 := M8_spos
  unfold gam40 gco40
  positivity
theorem g40_mono {N : ℝ} (hN : Nst ≤ N) : g40 Ifin (xq N)⁻¹ (Real.log N) =
    mono gam40 (((8 : ℕ) : ℝ) / 4) (bcl40.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl40, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 8]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g40 gam40
  rw [M17_norm (Real.log N) M17_spos.ne', M8_norm (Real.log N) M8_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g40_anti : AntitoneOn (fun N => g40 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam40_nonneg bcl40 bcl40_lo bcl40_pos bcl40_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g40_mono hN).symm)
theorem g40_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g40 Ifin (xq N)⁻¹ (Real.log N) := by
  rw [g40_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl40_lo bcl40_pos)]
  exact mul_nonneg gam40_nonneg (Real.exp_pos _).le

theorem anti_QJH : AntitoneOn (QJH Ifin) (Ici Nst) := by
  have hsum : AntitoneOn (fun N => g26 Ifin (xq N)⁻¹ (Real.log N) + g27 Ifin (xq N)⁻¹ (Real.log N) + g28 Ifin (xq N)⁻¹ (Real.log N) + g29 Ifin (xq N)⁻¹ (Real.log N) + g30 Ifin (xq N)⁻¹ (Real.log N) + g31 Ifin (xq N)⁻¹ (Real.log N) + g32 Ifin (xq N)⁻¹ (Real.log N) + g33 Ifin (xq N)⁻¹ (Real.log N) + g34 Ifin (xq N)⁻¹ (Real.log N) + g35 Ifin (xq N)⁻¹ (Real.log N) + g36 Ifin (xq N)⁻¹ (Real.log N) + g37 Ifin (xq N)⁻¹ (Real.log N) + g38 Ifin (xq N)⁻¹ (Real.log N) + g39 Ifin (xq N)⁻¹ (Real.log N) + g40 Ifin (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
    exact ((((((((((((((g26_anti).add g27_anti).add g28_anti).add g29_anti).add g30_anti).add g31_anti).add g32_anti).add g33_anti).add g34_anti).add g35_anti).add g36_anti).add g37_anti).add g38_anti).add g39_anti).add g40_anti
  exact hsum.congr (fun N hN => (QJH_expand Ifin (one_lt_of_Nst hN)).symm)
theorem nonneg_QJH {N : ℝ} (hN : Nst ≤ N) : 0 ≤ QJH Ifin N := by
  rw [QJH_expand Ifin (one_lt_of_Nst hN)]
  have h0 := g26_nonneg hN
  have h1 := g27_nonneg hN
  have h2 := g28_nonneg hN
  have h3 := g29_nonneg hN
  have h4 := g30_nonneg hN
  have h5 := g31_nonneg hN
  have h6 := g32_nonneg hN
  have h7 := g33_nonneg hN
  have h8 := g34_nonneg hN
  have h9 := g35_nonneg hN
  have h10 := g36_nonneg hN
  have h11 := g37_nonneg hN
  have h12 := g38_nonneg hN
  have h13 := g39_nonneg hN
  have h14 := g40_nonneg hN
  linarith

/-! ## `B1n` -/
/-- Coefficient of monomial 41 of `B1n`. -/
noncomputable def gco41 : ℝ := Real.exp (-2) * (4 * cTg * lam ^ 3 / kapm ^ 2)
/-- Monomial 41 of `B1n` (`BoxEstar.monoData41`). -/
noncomputable def g41 (y L : ℝ) : ℝ := gco41 * y ^ 2 * L⁻¹ ^ 3 * (flm L) ^ 3
/-- Coefficient of monomial 42 of `B1n`. -/
noncomputable def gco42 : ℝ := (15 / 8 : ℝ) * (4 * cTg * lam ^ 3 / kapm ^ 2)
/-- Monomial 42 of `B1n` (`BoxEstar.monoData42`). -/
noncomputable def g42 (y L : ℝ) : ℝ := gco42 * y ^ 2 * L⁻¹ ^ 3 * (flm L) ^ 2 * (fM18 L)

/-- **Expansion** of `B1n` into its 2 monomials (verified, not assumed). -/
theorem QB1_expand {N : ℝ} (hN : 1 < N) :
    QB1 N = g41 (xq N)⁻¹ (Real.log N) + g42 (xq N)⁻¹ (Real.log N) := by
  obtain ⟨hN0, hx, hL, h1, h4, h5, h6, h7⟩ := Nfacts hN
  simp only [QB1, B1N, g41, g42, gco41, gco42]
  simp only [fM1, fM2, fM3, fM4, fM5, fM6, fM7, fM8, fM9, fM10, fM11, fM12, fM13, fM14, fM15, fM16, fM17, fM18, fM19, f42]
  simp only [h1, h5, h6, h7]
  generalize xq N = x at hx h4 ⊢
  generalize Real.log N = L at hL ⊢
  subst h4
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := ne_facts
  have hn6 := hx.ne'
  have hn7 := hL.ne'
  field_simp
  try ring

noncomputable def bcl41 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((3 : ℕ) : ℝ), cB5, ((9 / 25 : ℝ) : ℝ))]
noncomputable def gam41 : ℝ := gco41 * (sB5) ^ 3
theorem bcl41_lo : ∀ p ∈ bcl41, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl41, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, B5_clo]
theorem bcl41_pos : ∀ p ∈ bcl41, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl41, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl41_A7 : a7sum (bcl41.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl41, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam41_nonneg : 0 ≤ gam41 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B5_spos
  unfold gam41 gco41
  positivity
theorem g41_mono {N : ℝ} (hN : Nst ≤ N) : g41 (xq N)⁻¹ (Real.log N) =
    mono gam41 (((2 : ℕ) : ℝ) / 4) (bcl41.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl41, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g41 gam41
  rw [B5_norm (Real.log N) B5_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g41_anti : AntitoneOn (fun N => g41 (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam41_nonneg bcl41 bcl41_lo bcl41_pos bcl41_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g41_mono hN).symm)
theorem g41_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g41 (xq N)⁻¹ (Real.log N) := by
  rw [g41_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl41_lo bcl41_pos)]
  exact mul_nonneg gam41_nonneg (Real.exp_pos _).le

noncomputable def bcl42 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB5, ((9 / 25 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM18, ((84 / 25 : ℝ) : ℝ))]
noncomputable def gam42 : ℝ := gco42 * (sB5) ^ 2 * (sM18) ^ 1
theorem bcl42_lo : ∀ p ∈ bcl42, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl42, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> dsimp only <;> linarith [B1_clo, B5_clo, M18_clo]
theorem bcl42_pos : ∀ p ∈ bcl42, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl42, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num
theorem bcl42_A7 : a7sum (bcl42.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl42, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam42_nonneg : 0 ≤ gam42 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B5_spos
  have s1 := M18_spos
  unfold gam42 gco42
  positivity
theorem g42_mono {N : ℝ} (hN : Nst ≤ N) : g42 (xq N)⁻¹ (Real.log N) =
    mono gam42 (((2 : ℕ) : ℝ) / 4) (bcl42.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl42, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g42 gam42
  rw [B5_norm (Real.log N) B5_spos.ne', M18_norm (Real.log N) M18_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g42_anti : AntitoneOn (fun N => g42 (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam42_nonneg bcl42 bcl42_lo bcl42_pos bcl42_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g42_mono hN).symm)
theorem g42_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g42 (xq N)⁻¹ (Real.log N) := by
  rw [g42_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl42_lo bcl42_pos)]
  exact mul_nonneg gam42_nonneg (Real.exp_pos _).le

theorem anti_QB1 : AntitoneOn (QB1) (Ici Nst) := by
  have hsum : AntitoneOn (fun N => g41 (xq N)⁻¹ (Real.log N) + g42 (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
    exact (g41_anti).add g42_anti
  exact hsum.congr (fun N hN => (QB1_expand (one_lt_of_Nst hN)).symm)
theorem nonneg_QB1 {N : ℝ} (hN : Nst ≤ N) : 0 ≤ QB1 N := by
  rw [QB1_expand (one_lt_of_Nst hN)]
  have h0 := g41_nonneg hN
  have h1 := g42_nonneg hN
  linarith

/-! ## `B2n` -/
/-- Coefficient of monomial 43 of `B2n`. -/
noncomputable def gco43 : ℝ := 14 * (2 * cTg * kap ^ 4 / Real.pi ^ 5)
/-- Monomial 43 of `B2n` (`BoxEstar.monoData43`). -/
noncomputable def g43 (y L : ℝ) : ℝ := gco43 * y ^ 2 * L⁻¹ ^ 3 * (fln L) ^ 3
/-- Coefficient of monomial 44 of `B2n`. -/
noncomputable def gco44 : ℝ := 12 * (2 * cTg * kap ^ 4 / Real.pi ^ 5)
/-- Monomial 44 of `B2n` (`BoxEstar.monoData44`). -/
noncomputable def g44 (y L : ℝ) : ℝ := gco44 * y ^ 2 * L⁻¹ ^ 3 * (fln L) ^ 2
/-- Coefficient of monomial 45 of `B2n`. -/
noncomputable def gco45 : ℝ := (2 * cTg * kap ^ 4 / Real.pi ^ 5)
/-- Monomial 45 of `B2n` (`BoxEstar.monoData45`). -/
noncomputable def g45 (y L : ℝ) : ℝ := gco45 * y ^ 2 * L⁻¹ ^ 3 * (fM19 L)

/-- **Expansion** of `B2n` into its 3 monomials (verified, not assumed). -/
theorem QB2_expand {N : ℝ} (hN : 1 < N) :
    QB2 N = g43 (xq N)⁻¹ (Real.log N) + g44 (xq N)⁻¹ (Real.log N) + g45 (xq N)⁻¹ (Real.log N) := by
  obtain ⟨hN0, hx, hL, h1, h4, h5, h6, h7⟩ := Nfacts hN
  simp only [QB2, B2N, g43, g44, g45, gco43, gco44, gco45]
  simp only [fM1, fM2, fM3, fM4, fM5, fM6, fM7, fM8, fM9, fM10, fM11, fM12, fM13, fM14, fM15, fM16, fM17, fM18, fM19, f42]
  simp only [h1, h5, h6, h7]
  generalize xq N = x at hx h4 ⊢
  generalize Real.log N = L at hL ⊢
  subst h4
  obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := ne_facts
  have hn6 := hx.ne'
  have hn7 := hL.ne'
  field_simp
  try ring

noncomputable def bcl43 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((3 : ℕ) : ℝ), cB6, ((-71 / 50 : ℝ) : ℝ))]
noncomputable def gam43 : ℝ := gco43 * (sB6) ^ 3
theorem bcl43_lo : ∀ p ∈ bcl43, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl43, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, B6_clo]
theorem bcl43_pos : ∀ p ∈ bcl43, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl43, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl43_A7 : a7sum (bcl43.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl43, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam43_nonneg : 0 ≤ gam43 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B6_spos
  unfold gam43 gco43
  positivity
theorem g43_mono {N : ℝ} (hN : Nst ≤ N) : g43 (xq N)⁻¹ (Real.log N) =
    mono gam43 (((2 : ℕ) : ℝ) / 4) (bcl43.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl43, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g43 gam43
  rw [B6_norm (Real.log N) B6_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g43_anti : AntitoneOn (fun N => g43 (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam43_nonneg bcl43 bcl43_lo bcl43_pos bcl43_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g43_mono hN).symm)
theorem g43_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g43 (xq N)⁻¹ (Real.log N) := by
  rw [g43_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl43_lo bcl43_pos)]
  exact mul_nonneg gam43_nonneg (Real.exp_pos _).le

noncomputable def bcl44 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((2 : ℕ) : ℝ), cB6, ((-71 / 50 : ℝ) : ℝ))]
noncomputable def gam44 : ℝ := gco44 * (sB6) ^ 2
theorem bcl44_lo : ∀ p ∈ bcl44, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl44, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, B6_clo]
theorem bcl44_pos : ∀ p ∈ bcl44, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl44, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl44_A7 : a7sum (bcl44.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl44, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam44_nonneg : 0 ≤ gam44 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := B6_spos
  unfold gam44 gco44
  positivity
theorem g44_mono {N : ℝ} (hN : Nst ≤ N) : g44 (xq N)⁻¹ (Real.log N) =
    mono gam44 (((2 : ℕ) : ℝ) / 4) (bcl44.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl44, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g44 gam44
  rw [B6_norm (Real.log N) B6_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g44_anti : AntitoneOn (fun N => g44 (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam44_nonneg bcl44 bcl44_lo bcl44_pos bcl44_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g44_mono hN).symm)
theorem g44_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g44 (xq N)⁻¹ (Real.log N) := by
  rw [g44_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl44_lo bcl44_pos)]
  exact mul_nonneg gam44_nonneg (Real.exp_pos _).le

noncomputable def bcl45 : List (ℝ × ℝ × ℝ) := [((-((3 : ℕ) : ℝ)), cB1, ((-1 / 100 : ℝ) : ℝ)), (((1 : ℕ) : ℝ), cM19, ((-21 / 50 : ℝ) : ℝ))]
noncomputable def gam45 : ℝ := gco45 * (sM19) ^ 1
theorem bcl45_lo : ∀ p ∈ bcl45, p.2.2 ≤ p.2.1 := by
  intro p hp
  simp only [bcl45, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> dsimp only <;> linarith [B1_clo, M19_clo]
theorem bcl45_pos : ∀ p ∈ bcl45, 0 < 30 + p.2.2 := by
  intro p hp
  simp only [bcl45, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num
theorem bcl45_A7 : a7sum (bcl45.map fun p => (p.1, p.2.2)) 30 ≤ (((2 : ℕ) : ℝ) / 4) := by
  simp only [a7sum, bcl45, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num
theorem gam45_nonneg : 0 ≤ gam45 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := atom_facts
  have s0 := M19_spos
  unfold gam45 gco45
  positivity
theorem g45_mono {N : ℝ} (hN : Nst ≤ N) : g45 (xq N)⁻¹ (Real.log N) =
    mono gam45 (((2 : ℕ) : ℝ) / 4) (bcl45.map fun p => (p.1, p.2.1)) N := by
  have hN0 : 0 < N := lt_of_lt_of_le Nst_pos hN
  have hL := L30 hN
  simp only [mono, bcl45, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [Npow_quarter hN0 2]
  rw [rpow_negnat (u := Real.log N + cB1) (by rw [cB1_zero]; linarith) 3]
  try simp only [Real.rpow_natCast]
  unfold g45 gam45
  rw [M19_norm (Real.log N) M19_spos.ne']
  rw [cB1_zero, add_zero]
  ring
theorem g45_anti : AntitoneOn (fun N => g45 (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
  have hA := A7_of_lower gam45_nonneg bcl45 bcl45_lo bcl45_pos bcl45_A7
  exact (hA.mono Ici_sub).congr (fun N hN => (g45_mono hN).symm)
theorem g45_nonneg {N : ℝ} (hN : Nst ≤ N) : 0 ≤ g45 (xq N)⁻¹ (Real.log N) := by
  rw [g45_mono hN, Box.mono_eq _ (lt_of_lt_of_le Nst_pos hN) (hc_of hN bcl45_lo bcl45_pos)]
  exact mul_nonneg gam45_nonneg (Real.exp_pos _).le

theorem anti_QB2 : AntitoneOn (QB2) (Ici Nst) := by
  have hsum : AntitoneOn (fun N => g43 (xq N)⁻¹ (Real.log N) + g44 (xq N)⁻¹ (Real.log N) + g45 (xq N)⁻¹ (Real.log N)) (Ici Nst) := by
    exact ((g43_anti).add g44_anti).add g45_anti
  exact hsum.congr (fun N hN => (QB2_expand (one_lt_of_Nst hN)).symm)
theorem nonneg_QB2 {N : ℝ} (hN : Nst ≤ N) : 0 ≤ QB2 N := by
  rw [QB2_expand (one_lt_of_Nst hN)]
  have h0 := g43_nonneg hN
  have h1 := g44_nonneg hN
  have h2 := g45_nonneg hN
  linarith

end Goldbach.Cert.Estar
