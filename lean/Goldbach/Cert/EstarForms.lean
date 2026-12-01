import Goldbach.Cert.EstarDefs

/-!
# Affine forms `B₁ … B₁₁`, `M₁ … M₁₉` of §12.3: slopes, shifts, lower bounds (Phase 5, step 2c)

**Generated file** — produced by `code/numerics/lean_certs/gen_estar_2c.py` (do not edit by hand).

For every form `Φ` (base forms of `EstarDefs.lean`, merged forms `fM…` built as in `C_4d.py`
`build_Q`): `Φ(L) = s·L + num` (`…_eq`, by `ring`), `c := num/s`, `Φ(L) = s·(L + c)` (`…_norm`), and,
with the final inputs `Ifin`, `s > 0` and `c ≥ c^lo` (`…_spos`, `…_clo`; `Enc` certificates).
`c^lo` is the value used by the step-2b certificate `BoxEstar.lean` (`code/numerics/cert_box_2b.py`),
except for `M₆, M₇, M₁₀`, whose `c` depends on `𝗓₀, 𝖽₀, ℛ₁` (only bounded above in Lean); there a
weaker `c^lo` is proved and used.
-/

namespace Goldbach.Cert.Estar

open Goldbach.Cert Goldbach.Cert.Sharp Real

theorem affine_norm {Φ s num L : ℝ} (hs : s ≠ 0) (h : Φ = s * L + num) : Φ = s * (L + num / s) := by
  rw [h, mul_add, mul_div_cancel₀ _ hs]

/-! ## `c_Θ` with a two-sided enclosure -/

theorem exp_neg_one_ge : (10 ^ 10 / 27182818286 : ℝ) ≤ Real.exp (-1) := by
  rw [Real.exp_neg, ← one_div]
  have h := enc_e.2
  calc (10 ^ 10 / 27182818286 : ℝ) = 1 / (27182818286 / 10 ^ 10) := by norm_num
    _ ≤ 1 / Real.exp 1 := one_div_le_one_div_of_le (Real.exp_pos 1) h

theorem cTheta_ge : (∑ j ∈ Finset.range 4, (10 ^ 10 / 27182818286 : ℝ) ^ (2 ^ j)) ≤ cTheta := by
  unfold cTheta
  refine le_trans ?_ (cTheta_summable.sum_le_tsum (Finset.range 4) (fun j _ => (Real.exp_pos _).le))
  apply Finset.sum_le_sum
  intro j _
  rw [cTheta_term_eq]
  exact pow_le_pow_left₀ (by norm_num) exp_neg_one_ge _

theorem enc_cTheta2 : Enc cTheta (52186 / 100000) (5218659386 / 10 ^ 10) := by
  refine ⟨le_trans ?_ cTheta_ge, cTheta_le⟩
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

/-! ## Inputs `Ifin` -/

theorem enc_n0D1_fin : Enc Ifin.n0D1 (372453 / 500000 : ℝ) (372453 / 500000 : ℝ) := by
  simp only [Ifin, inputsOf, Box.n0D1]; exact Enc.lit _
theorem enc_n0z_fin : Enc Ifin.n0z (3091053 / 500000 : ℝ) (3091053 / 500000 : ℝ) := by
  simp only [Ifin, inputsOf, Box.n0Zeta]; exact Enc.lit _
theorem enc_n0v_fin : Enc (n0v Ifin) (3091053 / 500000 : ℝ) (3091053 / 500000 : ℝ) := by
  simp only [n0v, Ifin, inputsOf, Box.n0D1, Box.n0Zeta]
  rw [max_eq_right (by norm_num)]; exact Enc.lit _

theorem Ifin_bounds : Ifin.Bounds := by
  have hc := enc_cL11
  have hc0 : 0 ≤ cL11 := le_trans (by norm_num) hc.1
  apply inputsOf_bounds
  · unfold Box.n0D1; exact ⟨by norm_num, by norm_num⟩
  · unfold Box.n0Zeta; exact ⟨by norm_num, by norm_num⟩
  · exact enc_a0Val
  · exact ⟨z0_nonneg, Box.z0_le.trans (by norm_num)⟩
  · exact ⟨J10_nonneg hc0, (Box.J10_le hc0).trans (by linarith [hc.2])⟩

theorem enc_cZ_fin : Enc (cZ Ifin) (914130297868276033 / 500000000000000000 : ℝ) (182826059573655209 / 100000000000000000 : ℝ) := by
  have h1 : Enc (sqpi * Ifin.n0D1) (132031150826262431 / 100000000000000000 : ℝ) (132031150826262433 / 100000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_sqpi enc_n0D1_fin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h3 : Enc ((2 : ℝ) * s2p) (159576912160573071 / 100000000000000000 : ℝ) (797884560802865357 / 500000000000000000 : ℝ) := Enc.mul_nn h2 Goldbach.Cert.Sharp.enc_s2p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (((2 : ℝ) * s2p) * n1) (126987271868481939 / 250000000000000000 : ℝ) (6349363593424097 / 12500000000000000 : ℝ) := Enc.mul_nn h3 Goldbach.Cert.Sharp.enc_n1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc ((sqpi * Ifin.n0D1) + (((2 : ℝ) * s2p) * n1)) (914130297868276033 / 500000000000000000 : ℝ) (182826059573655209 / 100000000000000000 : ℝ) := Enc.add h1 h4 (by norm_num) (by norm_num)
  exact h5

theorem enc_cA_fin : Enc (cA Ifin) (393571512999897047 / 250000000000000000 : ℝ) (157428605199958821 / 100000000000000000 : ℝ) := by
  have h1 : Enc (sqpi * Ifin.n0D1) (132031150826262431 / 100000000000000000 : ℝ) (132031150826262433 / 100000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_sqpi enc_n0D1_fin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Enc (s2p * n1) (126987271868481939 / 500000000000000000 : ℝ) (6349363593424097 / 25000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_s2p Goldbach.Cert.Sharp.enc_n1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc ((sqpi * Ifin.n0D1) + (s2p * n1)) (393571512999897047 / 250000000000000000 : ℝ) (157428605199958821 / 100000000000000000 : ℝ) := Enc.add h1 h2 (by norm_num) (by norm_num)
  exact h3

theorem enc_zv_fin : Enc (zv Ifin) (157094890101966793 / 10000000000000000 : ℝ) (1570948901084583441 / 100000000000000000 : ℝ) := by
  have h1 : Enc (sqpi * (n0v Ifin)) (684843599150381 / 62500000000000 : ℝ) (109574975864060961 / 10000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_sqpi enc_n0v_fin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h3 : Enc ((2 : ℝ) * s2p) (159576912160573071 / 100000000000000000 : ℝ) (797884560802865357 / 500000000000000000 : ℝ) := Enc.mul_nn h2 Goldbach.Cert.Sharp.enc_s2p (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (n1 * lep) (385289429310894867 / 1000000000000000000 : ℝ) (192644714733347647 / 500000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_n1 Goldbach.Cert.Sharp.enc_lep (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc ((n1 * lep) + n1) (351799657747342769 / 500000000000000000 : ℝ) (351799657825242983 / 500000000000000000 : ℝ) := Enc.add h4 Goldbach.Cert.Sharp.enc_n1 (by norm_num) (by norm_num)
  have h6 : Enc ((n0v Ifin) / (Real.exp 1)) (30910530000 / 13591409143 : ℝ) (61821060000 / 27182818283 : ℝ) := Enc.div_nn enc_n0v_fin Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Enc (((n1 * lep) + n1) + ((n0v Ifin) / (Real.exp 1))) (148893450795968767 / 50000000000000000 : ℝ) (29778690163261729 / 10000000000000000 : ℝ) := Enc.add h5 h6 (by norm_num) (by norm_num)
  have h8 : Enc (((2 : ℝ) * s2p) * (((n1 * lep) + n1) + ((n0v Ifin) / (Real.exp 1)))) (47519914237905833 / 10000000000000000 : ℝ) (475199142443973831 / 100000000000000000 : ℝ) := Enc.mul_nn h3 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Enc ((sqpi * (n0v Ifin)) + (((2 : ℝ) * s2p) * (((n1 * lep) + n1) + ((n0v Ifin) / (Real.exp 1))))) (157094890101966793 / 10000000000000000 : ℝ) (1570948901084583441 / 100000000000000000 : ℝ) := Enc.add h1 h8 (by norm_num) (by norm_num)
  exact h9

theorem enc_a1v_fin : Enc (a1n (n0v Ifin)) (266669865966027753 / 20000000000000000 : ℝ) (666674664931298263 / 50000000000000000 : ℝ) := by
  have h1 : Enc (sqpi * (n0v Ifin)) (684843599150381 / 62500000000000 : ℝ) (109574975864060961 / 10000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_sqpi enc_n0v_fin (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Enc (n1 * lep) (385289429310894867 / 1000000000000000000 : ℝ) (192644714733347647 / 500000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_n1 Goldbach.Cert.Sharp.enc_lep (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc ((n1 * lep) + n1) (351799657747342769 / 500000000000000000 : ℝ) (351799657825242983 / 500000000000000000 : ℝ) := Enc.add h2 Goldbach.Cert.Sharp.enc_n1 (by norm_num) (by norm_num)
  have h4 : Enc ((n0v Ifin) / (Real.exp 1)) (30910530000 / 13591409143 : ℝ) (61821060000 / 27182818283 : ℝ) := Enc.div_nn enc_n0v_fin Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc (((n1 * lep) + n1) + ((n0v Ifin) / (Real.exp 1))) (148893450795968767 / 50000000000000000 : ℝ) (29778690163261729 / 10000000000000000 : ℝ) := Enc.add h3 h4 (by norm_num) (by norm_num)
  have h6 : Enc (s2p * (((n1 * lep) + n1) + ((n0v Ifin) / (Real.exp 1)))) (47519914237905833 / 20000000000000000 : ℝ) (59399892805496729 / 25000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_s2p h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Enc ((sqpi * (n0v Ifin)) + (s2p * (((n1 * lep) + n1) + ((n0v Ifin) / (Real.exp 1))))) (266669865966027753 / 20000000000000000 : ℝ) (666674664931298263 / 50000000000000000 : ℝ) := Enc.add h1 h6 (by norm_num) (by norm_num)
  exact h7

/-! ### Form `B1` -/
noncomputable def sB1 : ℝ := (1 : ℝ)
noncomputable def numB1 : ℝ := (0 : ℝ)
noncomputable def cB1 : ℝ := numB1 / sB1
theorem B1_eq (L : ℝ) : L = sB1 * L + numB1 := by
  simp only [sB1, numB1]; ring
theorem B1_spos : 0 < sB1 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B1_clo : ((-1 / 100 : ℝ)) ≤ cB1 := by
  have h1 : Enc (0 : ℝ) (0 : ℝ) (0 : ℝ) := Enc.lit _
  have h2 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h3 : Enc ((0 : ℝ) / (1 : ℝ)) (0 : ℝ) (0 : ℝ) := Enc.div_nn h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h3.1
theorem B1_norm (L : ℝ) (hs : sB1 ≠ 0) : L = sB1 * (L + cB1) :=
  affine_norm hs (B1_eq L)

/-! ### Form `B2` -/
noncomputable def sB2 : ℝ := (1 : ℝ)
noncomputable def numB2 : ℝ := (Real.log (lam / (2 : ℝ)))
noncomputable def cB2 : ℝ := numB2 / sB2
theorem B2_eq (L : ℝ) : flB2 L = sB2 * L + numB2 := by
  simp only [flB2, f42, sB2, numB2]; ring
theorem B2_spos : 0 < sB2 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B2_clo : ((-67 / 50 : ℝ)) ≤ cB2 := by
  have h1 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h2 : Enc (lam / (2 : ℝ)) (667 / 2500 : ℝ) (667 / 2500 : ℝ) := Enc.div_nn Goldbach.Cert.Sharp.enc_lam h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (Real.log (lam / (2 : ℝ))) (-16515699564203591 / 12500000000000000 : ℝ) (-132125596473623279 / 100000000000000000 : ℝ) := Enc.log h2 (by norm_num) (log_ge_down (x := (-147774362773 / 2199023255552 : ℝ)) 2 12 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (-1182194902185 / 17592186044416 : ℝ)) 2 12 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h4 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h5 : Enc ((Real.log (lam / (2 : ℝ))) / (1 : ℝ)) (-16515699564203591 / 12500000000000000 : ℝ) (-132125596473623279 / 100000000000000000 : ℝ) := Enc.div_np h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h5.1
theorem B2_norm (L : ℝ) (hs : sB2 ≠ 0) : flB2 L = sB2 * (L + cB2) :=
  affine_norm hs (B2_eq L)

/-! ### Form `B3` -/
noncomputable def sB3 : ℝ := (1 : ℝ)
noncomputable def numB3 : ℝ := (Real.log lam)
noncomputable def cB3 : ℝ := numB3 / sB3
theorem B3_eq (L : ℝ) : fll L = sB3 * L + numB3 := by
  simp only [fll, f42, sB3, numB3]; ring
theorem B3_spos : 0 < sB3 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B3_clo : ((-16 / 25 : ℝ)) ≤ cB3 := by
  have h1 : Enc (Real.log lam) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_lam (by norm_num) (log_ge_down (x := (-147774362773 / 2199023255552 : ℝ)) 1 12 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (-1182194902185 / 17592186044416 : ℝ)) 1 12 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h2 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h3 : Enc ((Real.log lam) / (1 : ℝ)) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.div_np h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h3.1
theorem B3_norm (L : ℝ) (hs : sB3 ≠ 0) : fll L = sB3 * (L + cB3) :=
  affine_norm hs (B3_eq L)

/-! ### Form `B4` -/
noncomputable def sB4 : ℝ := (1 / 2 : ℝ)
noncomputable def numB4 : ℝ := (Real.log kap)
noncomputable def cB4 : ℝ := numB4 / sB4
theorem B4_eq (L : ℝ) : fLk L = sB4 * L + numB4 := by
  simp only [fLk, f42, sB4, numB4]; ring
theorem B4_spos : 0 < sB4 := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B4_clo : ((-49 / 25 : ℝ)) ≤ cB4 := by
  have h1 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h2 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h3 : Enc ((Real.log kap) / (1 / 2 : ℝ)) (-243678663027421403 / 125000000000000000 : ℝ) (-487357325954804401 / 250000000000000000 : ℝ) := Enc.div_np h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h3.1
theorem B4_norm (L : ℝ) (hs : sB4 ≠ 0) : fLk L = sB4 * (L + cB4) :=
  affine_norm hs (B4_eq L)

/-! ### Form `B5` -/
noncomputable def sB5 : ℝ := (1 : ℝ)
noncomputable def numB5 : ℝ := ((1 : ℝ) + (Real.log lam))
noncomputable def cB5 : ℝ := numB5 / sB5
theorem B5_eq (L : ℝ) : flm L = sB5 * L + numB5 := by
  simp only [flm, fll, f42, sB5, numB5]; ring
theorem B5_spos : 0 < sB5 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B5_clo : ((9 / 25 : ℝ)) ≤ cB5 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (Real.log lam) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_lam (by norm_num) (log_ge_down (x := (-147774362773 / 2199023255552 : ℝ)) 1 12 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (-1182194902185 / 17592186044416 : ℝ)) 1 12 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h3 : Enc ((1 : ℝ) + (Real.log lam)) (46486401940180879 / 125000000000000000 : ℝ) (371891215721501519 / 1000000000000000000 : ℝ) := Enc.add h1 h2 (by norm_num) (by norm_num)
  have h4 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h5 : Enc (((1 : ℝ) + (Real.log lam)) / (1 : ℝ)) (46486401940180879 / 125000000000000000 : ℝ) (371891215721501519 / 1000000000000000000 : ℝ) := Enc.div_nn h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h5.1
theorem B5_norm (L : ℝ) (hs : sB5 ≠ 0) : flm L = sB5 * (L + cB5) :=
  affine_norm hs (B5_eq L)

/-! ### Form `B6` -/
noncomputable def sB6 : ℝ := (1 : ℝ)
noncomputable def numB6 : ℝ := ((1 : ℝ) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi)))
noncomputable def cB6 : ℝ := numB6 / sB6
theorem B6_eq (L : ℝ) : fln L = sB6 * L + numB6 := by
  simp only [fln, f42, sB6, numB6]; ring
theorem B6_spos : 0 < sB6 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B6_clo : ((-71 / 50 : ℝ)) ≤ cB6 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h3 : Enc ((2 : ℝ) * kap) (3773 / 5000 : ℝ) (3773 / 5000 : ℝ) := Enc.mul_nn h2 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (((2 : ℝ) * kap) * kap) (14235529 / 50000000 : ℝ) (14235529 / 50000000 : ℝ) := Enc.mul_nn h3 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc ((((2 : ℝ) * kap) * kap) / Real.pi) (453130961575605143 / 5000000000000000000 : ℝ) (906261923151210287 / 10000000000000000000 : ℝ) := Enc.div_nn h4 Goldbach.Cert.enc_pi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi)) (-937895316252567 / 390625000000000 : ℝ) (-30012650112581157 / 12500000000000000 : ℝ) := Enc.log h5 (by norm_num) (log_ge_down (x := (4837683358779 / 17592186044416 : ℝ)) 3 27 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (2418841679389 / 8796093022208 : ℝ)) 3 27 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h7 : Enc ((1 : ℝ) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi))) (-547270316252567 / 390625000000000 : ℝ) (-17512650112581157 / 12500000000000000 : ℝ) := Enc.add h1 h6 (by norm_num) (by norm_num)
  have h8 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h9 : Enc (((1 : ℝ) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi))) / (1 : ℝ)) (-547270316252567 / 390625000000000 : ℝ) (-17512650112581157 / 12500000000000000 : ℝ) := Enc.div_np h7 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h9.1
theorem B6_norm (L : ℝ) (hs : sB6 ≠ 0) : fln L = sB6 * (L + cB6) :=
  affine_norm hs (B6_eq L)

/-! ### Form `B7` -/
noncomputable def sB7 : ℝ := (1 / 2 : ℝ)
noncomputable def numB7 : ℝ := (Real.log (((((2 : ℝ) * Real.pi) * lam) / kapm) + iNs))
noncomputable def cB7 : ℝ := numB7 / sB7
theorem B7_eq (L : ℝ) : fAsh L = sB7 * L + numB7 := by
  simp only [fAsh, f42, sB7, numB7]; ring
theorem B7_spos : 0 < sB7 := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B7_clo : ((87 / 20 : ℝ)) ≤ cB7 := by
  have h1 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h2 : Enc ((2 : ℝ) * Real.pi) (628318530717958647 / 100000000000000000 : ℝ) (78539816339744831 / 12500000000000000 : ℝ) := Enc.mul_nn h1 Goldbach.Cert.enc_pi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (((2 : ℝ) * Real.pi) * lam) (167635383995551367 / 50000000000000000 : ℝ) (52386057498609802277 / 15625000000000000000 : ℝ) := Enc.mul_nn h2 Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc ((((2 : ℝ) * Real.pi) * lam) / kapm) (3352707679911027340 / 377299875649204033 : ℝ) (52386057498609802277 / 5895310557018813000 : ℝ) := Enc.div_nn h3 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc (((((2 : ℝ) * Real.pi) * lam) / kapm) + iNs) (888605574295433829 / 100000000000000000 : ℝ) (444302787147716917 / 50000000000000000 : ℝ) := Enc.add h4 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num)
  have h6 : Enc (Real.log (((((2 : ℝ) * Real.pi) * lam) / kapm) + iNs)) (109224163865424187 / 50000000000000000 : ℝ) (27306040973856701 / 12500000000000000 : ℝ) := Enc.log h5 (by norm_num) (log_ge_up (x := (-1948457184471 / 17592186044416 : ℝ)) 3 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-243557148059 / 2199023255552 : ℝ)) 3 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h7 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h8 : Enc ((Real.log (((((2 : ℝ) * Real.pi) * lam) / kapm) + iNs)) / (1 / 2 : ℝ)) (109224163865424187 / 25000000000000000 : ℝ) (27306040973856701 / 6250000000000000 : ℝ) := Enc.div_nn h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h8.1
theorem B7_norm (L : ℝ) (hs : sB7 ≠ 0) : fAsh L = sB7 * (L + cB7) :=
  affine_norm hs (B7_eq L)

/-! ### Form `B8` -/
noncomputable def sB8 : ℝ := (1 / 2 : ℝ)
noncomputable def numB8 : ℝ := (Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs)))
noncomputable def cB8 : ℝ := numB8 / sB8
theorem B8_eq (L : ℝ) : fEsh L = sB8 * L + numB8 := by
  simp only [fEsh, f42, sB8, numB8]; ring
theorem B8_spos : 0 < sB8 := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B8_clo : ((297 / 100 : ℝ)) ≤ cB8 := by
  have h1 : Enc (Real.pi * lam) (167635383995551367 / 100000000000000000 : ℝ) (20954422999443921 / 12500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.enc_pi Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Enc ((Real.pi * lam) / kapm) (1676353839955513670 / 377299875649204033 : ℝ) (34924038332406535 / 7860414076025084 : ℝ) := Enc.div_nn h1 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h4 : Enc ((Real.exp 1) + (1 : ℝ)) (37182818283 / 10000000000 : ℝ) (18591409143 / 5000000000 : ℝ) := Enc.add Goldbach.Cert.enc_e h3 (by norm_num) (by norm_num)
  have h5 : Enc (((Real.exp 1) + (1 : ℝ)) * iNs) (61971363805 / 134029432920119784 : ℝ) (371828182860 / 804176597520718703 : ℝ) := Enc.mul_nn h4 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs)) (222151413583653807 / 50000000000000000 : ℝ) (222151413583653811 / 50000000000000000 : ℝ) := Enc.add h2 h5 (by norm_num) (by norm_num)
  have h7 : Enc (Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs))) (29826723738471471 / 20000000000000000 : ℝ) (149133618732362589 / 100000000000000000 : ℝ) := Enc.log h6 (by norm_num) (log_ge_up (x := (-243557368069 / 2199023255552 : ℝ)) 2 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-1948458944553 / 17592186044416 : ℝ)) 2 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h8 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h9 : Enc ((Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs))) / (1 / 2 : ℝ)) (29826723738471471 / 10000000000000000 : ℝ) (149133618732362589 / 50000000000000000 : ℝ) := Enc.div_nn h7 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h9.1
theorem B8_norm (L : ℝ) (hs : sB8 ≠ 0) : fEsh L = sB8 * (L + cB8) :=
  affine_norm hs (B8_eq L)

/-! ### Form `B9` -/
noncomputable def sB9 : ℝ := (1 / 2 : ℝ)
noncomputable def numB9 : ℝ := (Real.log (((Real.pi * lam) / kapm) + iNs))
noncomputable def cB9 : ℝ := numB9 / sB9
theorem B9_eq (L : ℝ) : fPsh L = sB9 * L + numB9 := by
  simp only [fPsh, f42, sB9, numB9]; ring
theorem B9_spos : 0 < sB9 := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B9_clo : ((297 / 100 : ℝ)) ≤ cB9 := by
  have h1 : Enc (Real.pi * lam) (167635383995551367 / 100000000000000000 : ℝ) (20954422999443921 / 12500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.enc_pi Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Enc ((Real.pi * lam) / kapm) (1676353839955513670 / 377299875649204033 : ℝ) (34924038332406535 / 7860414076025084 : ℝ) := Enc.div_nn h1 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (((Real.pi * lam) / kapm) + iNs) (444302793365256713 / 100000000000000000 : ℝ) (444302793365256717 / 100000000000000000 : ℝ) := Enc.add h2 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num)
  have h4 : Enc (Real.log (((Real.pi * lam) / kapm) + iNs)) (149133611084471037 / 100000000000000000 : ℝ) (149133611124476271 / 100000000000000000 : ℝ) := Enc.log h3 (by norm_num) (log_ge_up (x := (-974228728961 / 8796093022208 : ℝ)) 2 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-1948457457923 / 17592186044416 : ℝ)) 2 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h5 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h6 : Enc ((Real.log (((Real.pi * lam) / kapm) + iNs)) / (1 / 2 : ℝ)) (149133611084471037 / 50000000000000000 : ℝ) (149133611124476271 / 50000000000000000 : ℝ) := Enc.div_nn h4 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h6.1
theorem B9_norm (L : ℝ) (hs : sB9 ≠ 0) : fPsh L = sB9 * (L + cB9) :=
  affine_norm hs (B9_eq L)

/-! ### Form `B10` -/
noncomputable def sB10 : ℝ := (1 / 2 : ℝ)
noncomputable def numB10 : ℝ := (Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm)))
noncomputable def cB10 : ℝ := numB10 / sB10
theorem B10_eq (L : ℝ) : fLsh L = sB10 * L + numB10 := by
  simp only [fLsh, f42, sB10, numB10]; ring
theorem B10_spos : 0 < sB10 := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B10_clo : ((88 / 25 : ℝ)) ≤ cB10 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((Real.exp 1) + (1 : ℝ)) (37182818283 / 10000000000 : ℝ) (18591409143 / 5000000000 : ℝ) := Enc.add Goldbach.Cert.enc_e h1 (by norm_num) (by norm_num)
  have h3 : Enc (((Real.exp 1) + (1 : ℝ)) * kap) (140290773381759 / 100000000000000 : ℝ) (70145386696539 / 50000000000000 : ℝ) := Enc.mul_nn h2 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (Real.pi * lam) (167635383995551367 / 100000000000000000 : ℝ) (20954422999443921 / 12500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.enc_pi Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc ((Real.pi * lam) / kapm) (1676353839955513670 / 377299875649204033 : ℝ) (34924038332406535 / 7860414076025084 : ℝ) := Enc.div_nn h4 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm)) (146148388577984029 / 25000000000000000 : ℝ) (584593554323255121 / 100000000000000000 : ℝ) := Enc.add h3 h5 (by norm_num) (by norm_num)
  have h7 : Enc (Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm))) (88287332025619429 / 50000000000000000 : ℝ) (22071833014147961 / 12500000000000000 : ℝ) := Enc.log h6 (by norm_num) (log_ge_up (x := (4736837834639 / 17592186044416 : ℝ)) 3 26 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (4736837834389 / 17592186044416 : ℝ)) 3 26 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h8 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h9 : Enc ((Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm))) / (1 / 2 : ℝ)) (88287332025619429 / 25000000000000000 : ℝ) (22071833014147961 / 6250000000000000 : ℝ) := Enc.div_nn h7 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h9.1
theorem B10_norm (L : ℝ) (hs : sB10 ≠ 0) : fLsh L = sB10 * (L + cB10) :=
  affine_norm hs (B10_eq L)

/-! ### Form `B11` -/
noncomputable def sB11 : ℝ := (1 / 2 : ℝ)
noncomputable def numB11 : ℝ := (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))
noncomputable def cB11 : ℝ := numB11 / sB11
theorem B11_eq (L : ℝ) : fPa L = sB11 * L + numB11 := by
  simp only [fPa, f42, sB11, numB11]; ring
theorem B11_spos : 0 < sB11 := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  exact Enc.pos h1 (by norm_num)
theorem B11_clo : ((87 / 20 : ℝ)) ≤ cB11 := by
  have h1 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h2 : Enc ((2 : ℝ) * Real.pi) (628318530717958647 / 100000000000000000 : ℝ) (78539816339744831 / 12500000000000000 : ℝ) := Enc.mul_nn h1 Goldbach.Cert.enc_pi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (((2 : ℝ) * Real.pi) * lam) (167635383995551367 / 50000000000000000 : ℝ) (52386057498609802277 / 15625000000000000000 : ℝ) := Enc.mul_nn h2 Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc ((((2 : ℝ) * Real.pi) * lam) / kap) (23947911999364481 / 2695000000000000 : ℝ) (52386057498609802277 / 5895312500000000000 : ℝ) := Enc.div_nn h3 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs) (444302640714097887 / 50000000000000000 : ℝ) (888605281428195777 / 100000000000000000 : ℝ) := Enc.add h4 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num)
  have h6 : Enc (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs)) (43689658954555483 / 20000000000000000 : ℝ) (27306036854097831 / 12500000000000000 : ℝ) := Enc.log h5 (by norm_num) (log_ge_up (x := (-1948450744253 / 17592186044416 : ℝ)) 3 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-974225372127 / 8796093022208 : ℝ)) 3 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h7 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h8 : Enc ((Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs)) / (1 / 2 : ℝ)) (43689658954555483 / 10000000000000000 : ℝ) (27306036854097831 / 6250000000000000 : ℝ) := Enc.div_nn h6 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h8.1
theorem B11_norm (L : ℝ) (hs : sB11 ≠ 0) : fPa L = sB11 * (L + cB11) :=
  affine_norm hs (B11_eq L)

/-! ### Form `M1` -/
noncomputable def sM1 : ℝ := (((1 : ℝ) / log2) * (1 / 2 : ℝ))
noncomputable def numM1 : ℝ := ((((1 : ℝ) / log2) * (Real.log kap)) + (1 : ℝ))
noncomputable def cM1 : ℝ := numM1 / sM1
theorem M1_eq (L : ℝ) : fM1 L = sM1 * L + numM1 := by
  simp only [fM1, fLk, f42, sM1, numM1]; ring
theorem M1_spos : 0 < sM1 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((1 : ℝ) / log2) (828710000000000 / 574418000082871 : ℝ) (828710000000000 / 574417999917129 : ℝ) := Enc.div_nn h1 Goldbach.Cert.Sharp.enc_log2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h4 : Enc (((1 : ℝ) / log2) * (1 / 2 : ℝ)) (414355000000000 / 574418000082871 : ℝ) (414355000000000 / 574417999917129 : ℝ) := Enc.mul_nn h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h4 (by norm_num)
theorem M1_clo : ((-29 / 50 : ℝ)) ≤ cM1 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((1 : ℝ) / log2) (828710000000000 / 574418000082871 : ℝ) (828710000000000 / 574417999917129 : ℝ) := Enc.div_nn h1 Goldbach.Cert.Sharp.enc_log2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h4 : Enc (((1 : ℝ) / log2) * (Real.log kap)) (-70310799754390713 / 50000000000000000 : ℝ) (-70310799719670813 / 50000000000000000 : ℝ) := Enc.mul_nn_np h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h6 : Enc ((((1 : ℝ) / log2) * (Real.log kap)) + (1 : ℝ)) (-20310799754390713 / 50000000000000000 : ℝ) (-20310799719670813 / 50000000000000000 : ℝ) := Enc.add h4 h5 (by norm_num) (by norm_num)
  have h7 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h8 : Enc (((1 : ℝ) / log2) * (1 / 2 : ℝ)) (414355000000000 / 574418000082871 : ℝ) (414355000000000 / 574417999917129 : ℝ) := Enc.mul_nn h2 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Enc (((((1 : ℝ) / log2) * (Real.log kap)) + (1 : ℝ)) / (((1 : ℝ) / log2) * (1 / 2 : ℝ))) (-35195933966649313 / 62500000000000000 : ℝ) (-281567471170631289 / 500000000000000000 : ℝ) := Enc.div_np h6 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h9.1
theorem M1_norm (L : ℝ) (hs : sM1 ≠ 0) : fM1 L = sM1 * (L + cM1) :=
  affine_norm hs (M1_eq L)

/-! ### Form `M2` -/
noncomputable def sM2 : ℝ := ((1 : ℝ) * (1 / 2 : ℝ))
noncomputable def numM2 : ℝ := (((1 : ℝ) * (Real.log kap)) + aJ)
noncomputable def cM2 : ℝ := numM2 / sM2
theorem M2_eq (L : ℝ) : fM2 L = sM2 * L + numM2 := by
  simp only [fM2, fLk, f42, sM2, numM2]; ring
theorem M2_spos : 0 < sM2 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h3 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h3 (by norm_num)
theorem M2_clo : ((1129 / 100 : ℝ)) ≤ cM2 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h3 : Enc ((1 : ℝ) * (Real.log kap)) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.mul_nn_np h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (((1 : ℝ) * (Real.log kap)) + aJ) (38166110979358395889 / 6750000000000000000 : ℝ) (108271193323044011 / 5000000000000000 : ℝ) := Enc.add h3 Goldbach.Cert.Sharp.enc_aJ (by norm_num) (by norm_num)
  have h5 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h6 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h1 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Enc ((((1 : ℝ) * (Real.log kap)) + aJ) / ((1 : ℝ) * (1 / 2 : ℝ))) (38166110979358395889 / 3375000000000000000 : ℝ) (108271193323044011 / 2500000000000000 : ℝ) := Enc.div_nn h4 h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h7.1
theorem M2_norm (L : ℝ) (hs : sM2 ≠ 0) : fM2 L = sM2 * (L + cM2) :=
  affine_norm hs (M2_eq L)

/-! ### Form `M3` -/
noncomputable def sM3 : ℝ := ((1 : ℝ) * (1 / 2 : ℝ))
noncomputable def numM3 : ℝ := (((1 : ℝ) * (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))) + ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))))
noncomputable def cM3 : ℝ := numM3 / sM3
theorem M3_eq (L : ℝ) : fM3 L = sM3 * L + numM3 := by
  simp only [fM3, fPa, f42, sM3, numM3]; ring
theorem M3_spos : 0 < sM3 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h3 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h3 (by norm_num)
theorem M3_clo : ((1383 / 100 : ℝ)) ≤ cM3 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h3 : Enc ((2 : ℝ) * Real.pi) (628318530717958647 / 100000000000000000 : ℝ) (78539816339744831 / 12500000000000000 : ℝ) := Enc.mul_nn h2 Goldbach.Cert.enc_pi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (((2 : ℝ) * Real.pi) * lam) (167635383995551367 / 50000000000000000 : ℝ) (52386057498609802277 / 15625000000000000000 : ℝ) := Enc.mul_nn h3 Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc ((((2 : ℝ) * Real.pi) * lam) / kap) (23947911999364481 / 2695000000000000 : ℝ) (52386057498609802277 / 5895312500000000000 : ℝ) := Enc.div_nn h4 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs) (444302640714097887 / 50000000000000000 : ℝ) (888605281428195777 / 100000000000000000 : ℝ) := Enc.add h5 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num)
  have h7 : Enc (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs)) (43689658954555483 / 20000000000000000 : ℝ) (27306036854097831 / 12500000000000000 : ℝ) := Enc.log h6 (by norm_num) (log_ge_up (x := (-1948450744253 / 17592186044416 : ℝ)) 3 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-974225372127 / 8796093022208 : ℝ)) 3 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h8 : Enc ((1 : ℝ) * (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))) (43689658954555483 / 20000000000000000 : ℝ) (27306036854097831 / 12500000000000000 : ℝ) := Enc.mul_nn h1 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Enc (4 : ℝ) (4 : ℝ) (4 : ℝ) := Enc.lit _
  have h10 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h11 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h10 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Enc ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))) (64365636572 / 13591409143 : ℝ) (128731273132 / 27182818283 : ℝ) := Enc.add h9 h11 (by norm_num) (by norm_num)
  have h13 : Enc (((1 : ℝ) * (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))) + ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) (86503022875406331 / 12500000000000000 : ℝ) (692024183071375999 / 100000000000000000 : ℝ) := Enc.add h8 h12 (by norm_num) (by norm_num)
  have h14 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h15 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h1 h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Enc ((((1 : ℝ) * (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))) + ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) / ((1 : ℝ) * (1 / 2 : ℝ))) (86503022875406331 / 6250000000000000 : ℝ) (692024183071375999 / 50000000000000000 : ℝ) := Enc.div_nn h13 h15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h16.1
theorem M3_norm (L : ℝ) (hs : sM3 ≠ 0) : fM3 L = sM3 * (L + cM3) :=
  affine_norm hs (M3_eq L)

/-! ### Form `M4` -/
noncomputable def sM4 : ℝ := (((1 : ℝ) / (Real.exp 1)) * (1 / 2 : ℝ))
noncomputable def numM4 : ℝ := ((((1 : ℝ) / (Real.exp 1)) * (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))) + ((2 : ℝ) / (Real.exp 1)))
noncomputable def cM4 : ℝ := numM4 / sM4
theorem M4_eq (L : ℝ) : fM4 L = sM4 * L + numM4 := by
  simp only [fM4, fPa, f42, sM4, numM4]; ring
theorem M4_spos : 0 < sM4 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((1 : ℝ) / (Real.exp 1)) (5000000000 / 13591409143 : ℝ) (10000000000 / 27182818283 : ℝ) := Enc.div_nn h1 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h4 : Enc (((1 : ℝ) / (Real.exp 1)) * (1 / 2 : ℝ)) (2500000000 / 13591409143 : ℝ) (5000000000 / 27182818283 : ℝ) := Enc.mul_nn h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h4 (by norm_num)
theorem M4_clo : ((167 / 20 : ℝ)) ≤ cM4 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((1 : ℝ) / (Real.exp 1)) (5000000000 / 13591409143 : ℝ) (10000000000 / 27182818283 : ℝ) := Enc.div_nn h1 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h4 : Enc ((2 : ℝ) * Real.pi) (628318530717958647 / 100000000000000000 : ℝ) (78539816339744831 / 12500000000000000 : ℝ) := Enc.mul_nn h3 Goldbach.Cert.enc_pi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc (((2 : ℝ) * Real.pi) * lam) (167635383995551367 / 50000000000000000 : ℝ) (52386057498609802277 / 15625000000000000000 : ℝ) := Enc.mul_nn h4 Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((((2 : ℝ) * Real.pi) * lam) / kap) (23947911999364481 / 2695000000000000 : ℝ) (52386057498609802277 / 5895312500000000000 : ℝ) := Enc.div_nn h5 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Enc (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs) (444302640714097887 / 50000000000000000 : ℝ) (888605281428195777 / 100000000000000000 : ℝ) := Enc.add h6 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num)
  have h8 : Enc (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs)) (43689658954555483 / 20000000000000000 : ℝ) (27306036854097831 / 12500000000000000 : ℝ) := Enc.log h7 (by norm_num) (log_ge_up (x := (-1948450744253 / 17592186044416 : ℝ)) 3 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-974225372127 / 8796093022208 : ℝ)) 3 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h9 : Enc (((1 : ℝ) / (Real.exp 1)) * (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))) (43689658954555483 / 54365636572000000 : ℝ) (27306036854097831 / 33978522853750000 : ℝ) := Enc.mul_nn h2 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h11 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h10 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Enc ((((1 : ℝ) / (Real.exp 1)) * (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))) + ((2 : ℝ) / (Real.exp 1))) (83689658954555483 / 54365636572000000 : ℝ) (52306036854097831 / 33978522853750000 : ℝ) := Enc.add h9 h11 (by norm_num) (by norm_num)
  have h13 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h14 : Enc (((1 : ℝ) / (Real.exp 1)) * (1 / 2 : ℝ)) (2500000000 / 13591409143 : ℝ) (5000000000 / 27182818283 : ℝ) := Enc.mul_nn h2 h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Enc (((((1 : ℝ) / (Real.exp 1)) * (Real.log (((((2 : ℝ) * Real.pi) * lam) / kap) + iNs))) + ((2 : ℝ) / (Real.exp 1))) / (((1 : ℝ) / (Real.exp 1)) * (1 / 2 : ℝ))) (167379317890638343 / 20000000000000000 : ℝ) (836896589757928411 / 100000000000000000 : ℝ) := Enc.div_nn h12 h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h15.1
theorem M4_norm (L : ℝ) (hs : sM4 ≠ 0) : fM4 L = sM4 * (L + cM4) :=
  affine_norm hs (M4_eq L)

/-! ### Form `M5` -/
noncomputable def sM5 (I : Inputs) : ℝ := (((((cZ I) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) + (cTheta * (1 / 2 : ℝ)))
noncomputable def numM5 (I : Inputs) : ℝ := ((((((cZ I) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) + (cTheta * (Real.log kap))) + (((f1 + (zv I)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) + (Real.pi / (2 : ℝ))))
noncomputable def cM5 (I : Inputs) : ℝ := numM5 I / sM5 I
theorem M5_eq (I : Inputs) (L : ℝ) : fM5 I L = sM5 I * L + numM5 I := by
  simp only [fM5, fLk, fM2, fll, f42, sM5, numM5]; ring
theorem M5_spos : 0 < sM5 Ifin := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h2 : Enc ((cZ Ifin) * (1 / 2 : ℝ)) (914130297868276033 / 1000000000000000000 : ℝ) (182826059573655209 / 200000000000000000 : ℝ) := Enc.mul_nn enc_cZ_fin h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (4 : ℝ) (4 : ℝ) (4 : ℝ) := Enc.lit _
  have h4 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h5 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h4 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))) (64365636572 / 13591409143 : ℝ) (128731273132 / 27182818283 : ℝ) := Enc.add h3 h5 (by norm_num) (by norm_num)
  have h7 : Enc (invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) (188929444793798993 / 100000000000000000 : ℝ) (188929444797038453 / 100000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_invs2pi h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h9 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h8 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ))) (188929444793798993 / 200000000000000000 : ℝ) (188929444797038453 / 200000000000000000 : ℝ) := Enc.mul_nn h7 h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Enc (((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) (929388760918635499 / 500000000000000000 : ℝ) (185877752185346831 / 100000000000000000 : ℝ) := Enc.add h2 h10 (by norm_num) (by norm_num)
  have h12 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h13 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h14 : Enc ((1 : ℝ) * (1 : ℝ)) (1 : ℝ) (1 : ℝ) := Enc.mul_nn h12 h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Enc ((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) (1429388760918635499 / 500000000000000000 : ℝ) (285877752185346831 / 100000000000000000 : ℝ) := Enc.add h11 h14 (by norm_num) (by norm_num)
  have h16 : Enc (cTheta * (1 / 2 : ℝ)) (26093 / 100000 : ℝ) (2609329693 / 10000000000 : ℝ) := Enc.mul_nn enc_cTheta2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : Enc (((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) + (cTheta * (1 / 2 : ℝ))) (1559853760918635499 / 500000000000000000 : ℝ) (311971049115346831 / 100000000000000000 : ℝ) := Enc.add h15 h16 (by norm_num) (by norm_num)
  exact Enc.pos h17 (by norm_num)
theorem M5_clo : ((843 / 100 : ℝ)) ≤ cM5 Ifin := by
  have h1 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h2 : Enc ((cZ Ifin) * (Real.log kap)) (-89101619526959997 / 50000000000000000 : ℝ) (-2784425609645949 / 1562500000000000 : ℝ) := Enc.mul_nn_np enc_cZ_fin h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (4 : ℝ) (4 : ℝ) (4 : ℝ) := Enc.lit _
  have h4 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h5 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h4 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))) (64365636572 / 13591409143 : ℝ) (128731273132 / 27182818283 : ℝ) := Enc.add h3 h5 (by norm_num) (by norm_num)
  have h7 : Enc (invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) (188929444793798993 / 100000000000000000 : ℝ) (188929444797038453 / 100000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_invs2pi h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h9 : Enc ((1 : ℝ) * (Real.log kap)) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.mul_nn_np h8 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc (((1 : ℝ) * (Real.log kap)) + aJ) (38166110979358395889 / 6750000000000000000 : ℝ) (108271193323044011 / 5000000000000000 : ℝ) := Enc.add h9 Goldbach.Cert.Sharp.enc_aJ (by norm_num) (by norm_num)
  have h11 : Enc ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ)) (106825217144721447 / 10000000000000000 : ℝ) (409112328840710437 / 10000000000000000 : ℝ) := Enc.mul_nn h7 h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Enc (((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) (222512233098323619 / 25000000000000000 : ℝ) (1956460024694881817 / 50000000000000000 : ℝ) := Enc.add h2 h11 (by norm_num) (by norm_num)
  have h13 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h14 : Enc (Real.log lam) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_lam (by norm_num) (log_ge_down (x := (-147774362773 / 2199023255552 : ℝ)) 1 12 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (-1182194902185 / 17592186044416 : ℝ)) 1 12 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h15 : Enc ((1 : ℝ) * (Real.log lam)) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.mul_nn_np h13 h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Enc ((((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) (517023783715899487 / 62500000000000000 : ℝ) (38501091709619137859 / 1000000000000000000 : ℝ) := Enc.add h12 h15 (by norm_num) (by norm_num)
  have h17 : Enc (cTheta * (Real.log kap)) (-508670376790393553 / 1000000000000000000 : ℝ) (-508664588245548449 / 1000000000000000000 : ℝ) := Enc.mul_nn_np enc_cTheta2 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : Enc (((((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) + (cTheta * (Real.log kap))) (7763710162663998239 / 1000000000000000000 : ℝ) (3799242712137358941 / 100000000000000000 : ℝ) := Enc.add h16 h17 (by norm_num) (by norm_num)
  have h19 : Enc (f1 + (zv Ifin)) (167094890101966793 / 10000000000000000 : ℝ) (1670948901084583441 / 100000000000000000 : ℝ) := Enc.add Goldbach.Cert.Sharp.enc_f1 enc_zv_fin (by norm_num) (by norm_num)
  have h20 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h21 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h20 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h22 : Enc (((2 : ℝ) / (Real.exp 1)) * invs2pi) (29352532633225923 / 100000000000000000 : ℝ) (293525326364653813 / 1000000000000000000 : ℝ) := Enc.mul_nn h21 Goldbach.Cert.Sharp.enc_invs2pi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : Enc ((f1 + (zv Ifin)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) (1700301433652893853 / 100000000000000000 : ℝ) (17003014337210488223 / 1000000000000000000 : ℝ) := Enc.add h19 h22 (by norm_num) (by norm_num)
  have h24 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h25 : Enc (Real.pi / (2 : ℝ)) (157079632679489661 / 100000000000000000 : ℝ) (78539816339744831 / 50000000000000000 : ℝ) := Enc.div_nn Goldbach.Cert.enc_pi h24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h26 : Enc (((f1 + (zv Ifin)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) + (Real.pi / (2 : ℝ))) (928690533166191757 / 50000000000000000 : ℝ) (18573810664005384843 / 1000000000000000000 : ℝ) := Enc.add h23 h25 (by norm_num) (by norm_num)
  have h27 : Enc ((((((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) + (cTheta * (Real.log kap))) + (((f1 + (zv Ifin)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) + (Real.pi / (2 : ℝ)))) (26337520825987833379 / 1000000000000000000 : ℝ) (56566237785378974253 / 1000000000000000000 : ℝ) := Enc.add h18 h26 (by norm_num) (by norm_num)
  have h28 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h29 : Enc ((cZ Ifin) * (1 / 2 : ℝ)) (914130297868276033 / 1000000000000000000 : ℝ) (182826059573655209 / 200000000000000000 : ℝ) := Enc.mul_nn enc_cZ_fin h28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h30 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h8 h28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : Enc ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ))) (188929444793798993 / 200000000000000000 : ℝ) (188929444797038453 / 200000000000000000 : ℝ) := Enc.mul_nn h7 h30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : Enc (((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) (929388760918635499 / 500000000000000000 : ℝ) (185877752185346831 / 100000000000000000 : ℝ) := Enc.add h29 h31 (by norm_num) (by norm_num)
  have h33 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h34 : Enc ((1 : ℝ) * (1 : ℝ)) (1 : ℝ) (1 : ℝ) := Enc.mul_nn h13 h33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h35 : Enc ((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) (1429388760918635499 / 500000000000000000 : ℝ) (285877752185346831 / 100000000000000000 : ℝ) := Enc.add h32 h34 (by norm_num) (by norm_num)
  have h36 : Enc (cTheta * (1 / 2 : ℝ)) (26093 / 100000 : ℝ) (2609329693 / 10000000000 : ℝ) := Enc.mul_nn enc_cTheta2 h28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 : Enc (((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) + (cTheta * (1 / 2 : ℝ))) (1559853760918635499 / 500000000000000000 : ℝ) (311971049115346831 / 100000000000000000 : ℝ) := Enc.add h35 h36 (by norm_num) (by norm_num)
  have h38 : Enc (((((((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) + (cTheta * (Real.log kap))) + (((f1 + (zv Ifin)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) + (Real.pi / (2 : ℝ)))) / (((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) + (cTheta * (1 / 2 : ℝ)))) (26337520825987833379 / 3119710491153468310 : ℝ) (56566237785378974253 / 3119707521837270998 : ℝ) := Enc.div_nn h27 h37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h38.1
theorem M5_norm (I : Inputs) (L : ℝ) (hs : sM5 I ≠ 0) : fM5 I L = sM5 I * (L + cM5 I) :=
  affine_norm hs (M5_eq I L)

/-! ### Form `M8` -/
noncomputable def sM8 : ℝ := ((1 : ℝ) * (1 / 2 : ℝ))
noncomputable def numM8 : ℝ := (((1 : ℝ) * (Real.log kap)) + (1 : ℝ))
noncomputable def cM8 : ℝ := numM8 / sM8
theorem M8_eq (L : ℝ) : fM8 L = sM8 * L + numM8 := by
  simp only [fM8, fLk, f42, sM8, numM8]; ring
theorem M8_spos : 0 < sM8 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h3 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h3 (by norm_num)
theorem M8_clo : ((1 / 25 : ℝ)) ≤ cM8 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h3 : Enc ((1 : ℝ) * (Real.log kap)) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.mul_nn_np h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h5 : Enc (((1 : ℝ) * (Real.log kap)) + (1 : ℝ)) (6321336972578597 / 250000000000000000 : ℝ) (12642674045195599 / 500000000000000000 : ℝ) := Enc.add h3 h4 (by norm_num) (by norm_num)
  have h6 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h7 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h1 h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Enc ((((1 : ℝ) * (Real.log kap)) + (1 : ℝ)) / ((1 : ℝ) * (1 / 2 : ℝ))) (6321336972578597 / 125000000000000000 : ℝ) (12642674045195599 / 250000000000000000 : ℝ) := Enc.div_nn h5 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h8.1
theorem M8_norm (L : ℝ) (hs : sM8 ≠ 0) : fM8 L = sM8 * (L + cM8) :=
  affine_norm hs (M8_eq L)

/-! ### Form `M9` -/
noncomputable def sM9 (I : Inputs) : ℝ := (n1 * (1 / 2 : ℝ))
noncomputable def numM9 (I : Inputs) : ℝ := ((n1 * (Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs)))) + (n1 + (I.n0z / (Real.exp 1))))
noncomputable def cM9 (I : Inputs) : ℝ := numM9 I / sM9 I
theorem M9_eq (I : Inputs) (L : ℝ) : fM9 I L = sM9 I * L + numM9 I := by
  simp only [fM9, fEsh, f42, sM9, numM9]; ring
theorem M9_spos : 0 < sM9 Ifin := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h2 : Enc (n1 * (1 / 2 : ℝ)) (318309886183790671 / 2000000000000000000 : ℝ) (19894367886486917 / 125000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_n1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h2 (by norm_num)
theorem M9_clo : ((963 / 50 : ℝ)) ≤ cM9 Ifin := by
  have h1 : Enc (Real.pi * lam) (167635383995551367 / 100000000000000000 : ℝ) (20954422999443921 / 12500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.enc_pi Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : Enc ((Real.pi * lam) / kapm) (1676353839955513670 / 377299875649204033 : ℝ) (34924038332406535 / 7860414076025084 : ℝ) := Enc.div_nn h1 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h4 : Enc ((Real.exp 1) + (1 : ℝ)) (37182818283 / 10000000000 : ℝ) (18591409143 / 5000000000 : ℝ) := Enc.add Goldbach.Cert.enc_e h3 (by norm_num) (by norm_num)
  have h5 : Enc (((Real.exp 1) + (1 : ℝ)) * iNs) (61971363805 / 134029432920119784 : ℝ) (371828182860 / 804176597520718703 : ℝ) := Enc.mul_nn h4 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs)) (222151413583653807 / 50000000000000000 : ℝ) (222151413583653811 / 50000000000000000 : ℝ) := Enc.add h2 h5 (by norm_num) (by norm_num)
  have h7 : Enc (Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs))) (29826723738471471 / 20000000000000000 : ℝ) (149133618732362589 / 100000000000000000 : ℝ) := Enc.log h6 (by norm_num) (log_ge_up (x := (-243557368069 / 2199023255552 : ℝ)) 2 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-1948458944553 / 17592186044416 : ℝ)) 2 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h8 : Enc (n1 * (Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs)))) (94941410384282213 / 200000000000000000 : ℝ) (474707052048751683 / 1000000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_n1 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Enc (Ifin.n0z / (Real.exp 1)) (30910530000 / 13591409143 : ℝ) (61821060000 / 27182818283 : ℝ) := Enc.div_nn enc_n0z_fin Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc (n1 + (Ifin.n0z / (Real.exp 1))) (259257958660848047 / 100000000000000000 : ℝ) (3240724483574347 / 1250000000000000 : ℝ) := Enc.add Goldbach.Cert.Sharp.enc_n1 h9 (by norm_num) (by norm_num)
  have h11 : Enc ((n1 * (Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs)))) + (n1 + (Ifin.n0z / (Real.exp 1)))) (613457327705978307 / 200000000000000000 : ℝ) (3067286638908229283 / 1000000000000000000 : ℝ) := Enc.add h8 h10 (by norm_num) (by norm_num)
  have h12 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h13 : Enc (n1 * (1 / 2 : ℝ)) (318309886183790671 / 2000000000000000000 : ℝ) (19894367886486917 / 125000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_n1 h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Enc (((n1 * (Real.log (((Real.pi * lam) / kapm) + (((Real.exp 1) + (1 : ℝ)) * iNs)))) + (n1 + (Ifin.n0z / (Real.exp 1)))) / (n1 * (1 / 2 : ℝ))) (3067286638529891535 / 159154943091895336 : ℝ) (6134573277816458566 / 318309886183790671 : ℝ) := Enc.div_nn h11 h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h14.1
theorem M9_norm (I : Inputs) (L : ℝ) (hs : sM9 I ≠ 0) : fM9 I L = sM9 I * (L + cM9 I) :=
  affine_norm hs (M9_eq I L)

/-! ### Form `M11` -/
noncomputable def sM11 : ℝ := ((aJ + ((1 : ℝ) / (Real.exp 1))) * (1 / 2 : ℝ))
noncomputable def numM11 : ℝ := (((aJ + ((1 : ℝ) / (Real.exp 1))) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((aJ * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) + ((2 : ℝ) / (Real.exp 1))))
noncomputable def cM11 : ℝ := numM11 / sM11
theorem M11_eq (L : ℝ) : fM11 L = sM11 * L + numM11 := by
  simp only [fM11, fPsh, f42, sM11, numM11]; ring
theorem M11_spos : 0 < sM11 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((1 : ℝ) / (Real.exp 1)) (5000000000 / 13591409143 : ℝ) (10000000000 / 27182818283 : ℝ) := Enc.div_nn h1 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (aJ + ((1 : ℝ) / (Real.exp 1))) (349841637843535151 / 50000000000000000 : ℝ) (229968327577113777 / 10000000000000000 : ℝ) := Enc.add Goldbach.Cert.Sharp.enc_aJ h2 (by norm_num) (by norm_num)
  have h4 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h5 : Enc ((aJ + ((1 : ℝ) / (Real.exp 1))) * (1 / 2 : ℝ)) (349841637843535151 / 100000000000000000 : ℝ) (229968327577113777 / 20000000000000000 : ℝ) := Enc.mul_nn h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h5 (by norm_num)
theorem M11_clo : ((369 / 100 : ℝ)) ≤ cM11 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((1 : ℝ) / (Real.exp 1)) (5000000000 / 13591409143 : ℝ) (10000000000 / 27182818283 : ℝ) := Enc.div_nn h1 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (aJ + ((1 : ℝ) / (Real.exp 1))) (349841637843535151 / 50000000000000000 : ℝ) (229968327577113777 / 10000000000000000 : ℝ) := Enc.add Goldbach.Cert.Sharp.enc_aJ h2 (by norm_num) (by norm_num)
  have h4 : Enc (Real.pi * lam) (167635383995551367 / 100000000000000000 : ℝ) (20954422999443921 / 12500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.enc_pi Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc ((Real.pi * lam) / kapm) (1676353839955513670 / 377299875649204033 : ℝ) (34924038332406535 / 7860414076025084 : ℝ) := Enc.div_nn h4 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc (((Real.pi * lam) / kapm) + iNs) (444302793365256713 / 100000000000000000 : ℝ) (444302793365256717 / 100000000000000000 : ℝ) := Enc.add h5 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num)
  have h7 : Enc (Real.log (((Real.pi * lam) / kapm) + iNs)) (149133611084471037 / 100000000000000000 : ℝ) (149133611124476271 / 100000000000000000 : ℝ) := Enc.log h6 (by norm_num) (log_ge_up (x := (-974228728961 / 8796093022208 : ℝ)) 2 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-1948457457923 / 17592186044416 : ℝ)) 2 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h8 : Enc ((aJ + ((1 : ℝ) / (Real.exp 1))) * (Real.log (((Real.pi * lam) / kapm) + iNs))) (6521643344914017 / 625000000000000 : ℝ) (42870008919789323 / 1250000000000000 : ℝ) := Enc.mul_nn h3 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Enc (4 : ℝ) (4 : ℝ) (4 : ℝ) := Enc.lit _
  have h10 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h11 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h10 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Enc ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))) (64365636572 / 13591409143 : ℝ) (128731273132 / 27182818283 : ℝ) := Enc.add h9 h11 (by norm_num) (by norm_num)
  have h13 : Enc (aJ * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) (78482811363241301 / 2500000000000000 : ℝ) (53582633333899347 / 500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_aJ h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h15 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h14 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Enc ((aJ * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) + ((2 : ℝ) / (Real.exp 1))) (321288834276012527 / 10000000000000000 : ℝ) (26975256387546157 / 250000000000000 : ℝ) := Enc.add h13 h15 (by norm_num) (by norm_num)
  have h17 : Enc (((aJ + ((1 : ℝ) / (Real.exp 1))) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((aJ * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) + ((2 : ℝ) / (Real.exp 1)))) (425635127794636799 / 10000000000000000 : ℝ) (44436572714380027 / 312500000000000 : ℝ) := Enc.add h8 h16 (by norm_num) (by norm_num)
  have h18 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h19 : Enc ((aJ + ((1 : ℝ) / (Real.exp 1))) * (1 / 2 : ℝ)) (349841637843535151 / 100000000000000000 : ℝ) (229968327577113777 / 20000000000000000 : ℝ) := Enc.mul_nn h3 h18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : Enc ((((aJ + ((1 : ℝ) / (Real.exp 1))) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((aJ * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) + ((2 : ℝ) / (Real.exp 1)))) / ((aJ + ((1 : ℝ) / (Real.exp 1))) * (1 / 2 : ℝ))) (851270255589273598 / 229968327577113777 : ℝ) (14219703268601608640 / 349841637843535151 : ℝ) := Enc.div_nn h17 h19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h20.1
theorem M11_norm (L : ℝ) (hs : sM11 ≠ 0) : fM11 L = sM11 * (L + cM11) :=
  affine_norm hs (M11_eq L)

/-! ### Form `M12` -/
noncomputable def sM12 : ℝ := (((1 : ℝ) * (1 : ℝ)) + (cTheta * (1 / 2 : ℝ)))
noncomputable def numM12 : ℝ := ((((1 : ℝ) * (Real.log lam)) + (cTheta * (Real.log kap))) + (0 : ℝ))
noncomputable def cM12 : ℝ := numM12 / sM12
theorem M12_eq (L : ℝ) : fM12 L = sM12 * L + numM12 := by
  simp only [fM12, fll, fLk, f42, sM12, numM12]; ring
theorem M12_spos : 0 < sM12 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h3 : Enc ((1 : ℝ) * (1 : ℝ)) (1 : ℝ) (1 : ℝ) := Enc.mul_nn h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h5 : Enc (cTheta * (1 / 2 : ℝ)) (26093 / 100000 : ℝ) (2609329693 / 10000000000 : ℝ) := Enc.mul_nn enc_cTheta2 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc (((1 : ℝ) * (1 : ℝ)) + (cTheta * (1 / 2 : ℝ))) (126093 / 100000 : ℝ) (12609329693 / 10000000000 : ℝ) := Enc.add h3 h5 (by norm_num) (by norm_num)
  exact Enc.pos h6 (by norm_num)
theorem M12_clo : ((-23 / 25 : ℝ)) ≤ cM12 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (Real.log lam) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_lam (by norm_num) (log_ge_down (x := (-147774362773 / 2199023255552 : ℝ)) 1 12 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (-1182194902185 / 17592186044416 : ℝ)) 1 12 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h3 : Enc ((1 : ℝ) * (Real.log lam)) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.mul_nn_np h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h5 : Enc (cTheta * (Real.log kap)) (-508670376790393553 / 1000000000000000000 : ℝ) (-508664588245548449 / 1000000000000000000 : ℝ) := Enc.mul_nn_np enc_cTheta2 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc (((1 : ℝ) * (Real.log lam)) + (cTheta * (Real.log kap))) (-1136779161268946521 / 1000000000000000000 : ℝ) (-113677337252404693 / 100000000000000000 : ℝ) := Enc.add h3 h5 (by norm_num) (by norm_num)
  have h7 : Enc (0 : ℝ) (0 : ℝ) (0 : ℝ) := Enc.lit _
  have h8 : Enc ((((1 : ℝ) * (Real.log lam)) + (cTheta * (Real.log kap))) + (0 : ℝ)) (-1136779161268946521 / 1000000000000000000 : ℝ) (-113677337252404693 / 100000000000000000 : ℝ) := Enc.add h6 h7 (by norm_num) (by norm_num)
  have h9 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h10 : Enc ((1 : ℝ) * (1 : ℝ)) (1 : ℝ) (1 : ℝ) := Enc.mul_nn h1 h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h12 : Enc (cTheta * (1 / 2 : ℝ)) (26093 / 100000 : ℝ) (2609329693 / 10000000000 : ℝ) := Enc.mul_nn enc_cTheta2 h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : Enc (((1 : ℝ) * (1 : ℝ)) + (cTheta * (1 / 2 : ℝ))) (126093 / 100000 : ℝ) (12609329693 / 10000000000 : ℝ) := Enc.add h10 h12 (by norm_num) (by norm_num)
  have h14 : Enc (((((1 : ℝ) * (Real.log lam)) + (cTheta * (Real.log kap))) + (0 : ℝ)) / (((1 : ℝ) * (1 : ℝ)) + (cTheta * (1 / 2 : ℝ)))) (-1136779161268946521 / 1260930000000000000 : ℝ) (-113677337252404693 / 126093296930000000 : ℝ) := Enc.div_np h8 h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h14.1
theorem M12_norm (L : ℝ) (hs : sM12 ≠ 0) : fM12 L = sM12 * (L + cM12) :=
  affine_norm hs (M12_eq L)

/-! ### Form `M13` -/
noncomputable def sM13 (I : Inputs) : ℝ := ((cA I) * (1 / 2 : ℝ))
noncomputable def numM13 (I : Inputs) : ℝ := (((cA I) * (Real.log kap)) + (a1n (n0v I)))
noncomputable def cM13 (I : Inputs) : ℝ := numM13 I / sM13 I
theorem M13_eq (I : Inputs) (L : ℝ) : fM13 I L = sM13 I * L + numM13 I := by
  simp only [fM13, fLk, f42, sM13, numM13]; ring
theorem M13_spos : 0 < sM13 Ifin := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h2 : Enc ((cA Ifin) * (1 / 2 : ℝ)) (393571512999897047 / 500000000000000000 : ℝ) (157428605199958821 / 200000000000000000 : ℝ) := Enc.mul_nn enc_cA_fin h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h2 (by norm_num)
theorem M13_clo : ((1497 / 100 : ℝ)) ≤ cM13 Ifin := by
  have h1 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h2 : Enc ((cA Ifin) * (Real.log kap)) (-76723984074795453 / 50000000000000000 : ℝ) (-15344796811809309 / 10000000000000000 : ℝ) := Enc.mul_nn_np enc_cA_fin h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (((cA Ifin) * (Real.log kap)) + (a1n (n0v Ifin))) (1179901361680547859 / 100000000000000000 : ℝ) (294975340436125859 / 25000000000000000 : ℝ) := Enc.add h2 enc_a1v_fin (by norm_num) (by norm_num)
  have h4 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h5 : Enc ((cA Ifin) * (1 / 2 : ℝ)) (393571512999897047 / 500000000000000000 : ℝ) (157428605199958821 / 200000000000000000 : ℝ) := Enc.mul_nn enc_cA_fin h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((((cA Ifin) * (Real.log kap)) + (a1n (n0v Ifin))) / ((cA Ifin) * (1 / 2 : ℝ))) (262200302595677302 / 17492067244439869 : ℝ) (5899506808722517180 / 393571512999897047 : ℝ) := Enc.div_nn h3 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h6.1
theorem M13_norm (I : Inputs) (L : ℝ) (hs : sM13 I ≠ 0) : fM13 I L = sM13 I * (L + cM13 I) :=
  affine_norm hs (M13_eq I L)

/-! ### Form `M14` -/
noncomputable def sM14 (I : Inputs) : ℝ := (n1 * (1 / 2 : ℝ))
noncomputable def numM14 (I : Inputs) : ℝ := ((n1 * (Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm)))) + (n1 + ((n0v I) / (Real.exp 1))))
noncomputable def cM14 (I : Inputs) : ℝ := numM14 I / sM14 I
theorem M14_eq (I : Inputs) (L : ℝ) : fM14 I L = sM14 I * L + numM14 I := by
  simp only [fM14, fLsh, f42, sM14, numM14]; ring
theorem M14_spos : 0 < sM14 Ifin := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h2 : Enc (n1 * (1 / 2 : ℝ)) (318309886183790671 / 2000000000000000000 : ℝ) (19894367886486917 / 125000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_n1 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h2 (by norm_num)
theorem M14_clo : ((1981 / 100 : ℝ)) ≤ cM14 Ifin := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((Real.exp 1) + (1 : ℝ)) (37182818283 / 10000000000 : ℝ) (18591409143 / 5000000000 : ℝ) := Enc.add Goldbach.Cert.enc_e h1 (by norm_num) (by norm_num)
  have h3 : Enc (((Real.exp 1) + (1 : ℝ)) * kap) (140290773381759 / 100000000000000 : ℝ) (70145386696539 / 50000000000000 : ℝ) := Enc.mul_nn h2 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (Real.pi * lam) (167635383995551367 / 100000000000000000 : ℝ) (20954422999443921 / 12500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.enc_pi Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc ((Real.pi * lam) / kapm) (1676353839955513670 / 377299875649204033 : ℝ) (34924038332406535 / 7860414076025084 : ℝ) := Enc.div_nn h4 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm)) (146148388577984029 / 25000000000000000 : ℝ) (584593554323255121 / 100000000000000000 : ℝ) := Enc.add h3 h5 (by norm_num) (by norm_num)
  have h7 : Enc (Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm))) (88287332025619429 / 50000000000000000 : ℝ) (22071833014147961 / 12500000000000000 : ℝ) := Enc.log h6 (by norm_num) (log_ge_up (x := (4736837834639 / 17592186044416 : ℝ)) 3 26 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (4736837834389 / 17592186044416 : ℝ)) 3 26 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h8 : Enc (n1 * (Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm)))) (11241092243418183 / 20000000000000000 : ℝ) (56205461236808567 / 100000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_n1 h7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h9 : Enc ((n0v Ifin) / (Real.exp 1)) (30910530000 / 13591409143 : ℝ) (61821060000 / 27182818283 : ℝ) := Enc.div_nn enc_n0v_fin Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc (n1 + ((n0v Ifin) / (Real.exp 1))) (259257958660848047 / 100000000000000000 : ℝ) (3240724483574347 / 1250000000000000 : ℝ) := Enc.add Goldbach.Cert.Sharp.enc_n1 h9 (by norm_num) (by norm_num)
  have h11 : Enc ((n1 * (Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm)))) + (n1 + ((n0v Ifin) / (Real.exp 1)))) (157731709938969481 / 50000000000000000 : ℝ) (315463419922756327 / 100000000000000000 : ℝ) := Enc.add h8 h10 (by norm_num) (by norm_num)
  have h12 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h13 : Enc (n1 * (1 / 2 : ℝ)) (318309886183790671 / 2000000000000000000 : ℝ) (19894367886486917 / 125000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_n1 h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Enc (((n1 * (Real.log ((((Real.exp 1) + (1 : ℝ)) * kap) + ((Real.pi * lam) / kapm)))) + (n1 + ((n0v Ifin) / (Real.exp 1)))) / (n1 * (1 / 2 : ℝ))) (788658549694847405 / 39788735772973834 : ℝ) (6309268398455126540 / 318309886183790671 : ℝ) := Enc.div_nn h11 h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h14.1
theorem M14_norm (I : Inputs) (L : ℝ) (hs : sM14 I ≠ 0) : fM14 I L = sM14 I * (L + cM14 I) :=
  affine_norm hs (M14_eq I L)

/-! ### Form `M15` -/
noncomputable def sM15 (I : Inputs) : ℝ := (((((cZ I) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) + (((2 : ℝ) * cTheta) * (1 / 2 : ℝ)))
noncomputable def numM15 (I : Inputs) : ℝ := ((((((cZ I) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) + (((2 : ℝ) * cTheta) * (Real.log kap))) + (((f1 + (zv I)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) + (Real.pi / (2 : ℝ))))
noncomputable def cM15 (I : Inputs) : ℝ := numM15 I / sM15 I
theorem M15_eq (I : Inputs) (L : ℝ) : fM15 I L = sM15 I * L + numM15 I := by
  simp only [fM15, fLk, fM2, fll, f42, sM15, numM15]; ring
theorem M15_spos : 0 < sM15 Ifin := by
  have h1 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h2 : Enc ((cZ Ifin) * (1 / 2 : ℝ)) (914130297868276033 / 1000000000000000000 : ℝ) (182826059573655209 / 200000000000000000 : ℝ) := Enc.mul_nn enc_cZ_fin h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (4 : ℝ) (4 : ℝ) (4 : ℝ) := Enc.lit _
  have h4 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h5 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h4 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))) (64365636572 / 13591409143 : ℝ) (128731273132 / 27182818283 : ℝ) := Enc.add h3 h5 (by norm_num) (by norm_num)
  have h7 : Enc (invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) (188929444793798993 / 100000000000000000 : ℝ) (188929444797038453 / 100000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_invs2pi h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h9 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h8 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ))) (188929444793798993 / 200000000000000000 : ℝ) (188929444797038453 / 200000000000000000 : ℝ) := Enc.mul_nn h7 h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : Enc (((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) (929388760918635499 / 500000000000000000 : ℝ) (185877752185346831 / 100000000000000000 : ℝ) := Enc.add h2 h10 (by norm_num) (by norm_num)
  have h12 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h13 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h14 : Enc ((1 : ℝ) * (1 : ℝ)) (1 : ℝ) (1 : ℝ) := Enc.mul_nn h12 h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h15 : Enc ((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) (1429388760918635499 / 500000000000000000 : ℝ) (285877752185346831 / 100000000000000000 : ℝ) := Enc.add h11 h14 (by norm_num) (by norm_num)
  have h16 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h17 : Enc ((2 : ℝ) * cTheta) (26093 / 25000 : ℝ) (2609329693 / 2500000000 : ℝ) := Enc.mul_nn h16 enc_cTheta2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h18 : Enc (((2 : ℝ) * cTheta) * (1 / 2 : ℝ)) (26093 / 50000 : ℝ) (2609329693 / 5000000000 : ℝ) := Enc.mul_nn h17 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : Enc (((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) + (((2 : ℝ) * cTheta) * (1 / 2 : ℝ))) (1690318760918635499 / 500000000000000000 : ℝ) (338064346045346831 / 100000000000000000 : ℝ) := Enc.add h15 h18 (by norm_num) (by norm_num)
  exact Enc.pos h19 (by norm_num)
theorem M15_clo : ((763 / 100 : ℝ)) ≤ cM15 Ifin := by
  have h1 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h2 : Enc ((cZ Ifin) * (Real.log kap)) (-89101619526959997 / 50000000000000000 : ℝ) (-2784425609645949 / 1562500000000000 : ℝ) := Enc.mul_nn_np enc_cZ_fin h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (4 : ℝ) (4 : ℝ) (4 : ℝ) := Enc.lit _
  have h4 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h5 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h4 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))) (64365636572 / 13591409143 : ℝ) (128731273132 / 27182818283 : ℝ) := Enc.add h3 h5 (by norm_num) (by norm_num)
  have h7 : Enc (invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) (188929444793798993 / 100000000000000000 : ℝ) (188929444797038453 / 100000000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.Sharp.enc_invs2pi h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h9 : Enc ((1 : ℝ) * (Real.log kap)) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.mul_nn_np h8 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc (((1 : ℝ) * (Real.log kap)) + aJ) (38166110979358395889 / 6750000000000000000 : ℝ) (108271193323044011 / 5000000000000000 : ℝ) := Enc.add h9 Goldbach.Cert.Sharp.enc_aJ (by norm_num) (by norm_num)
  have h11 : Enc ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ)) (106825217144721447 / 10000000000000000 : ℝ) (409112328840710437 / 10000000000000000 : ℝ) := Enc.mul_nn h7 h10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h12 : Enc (((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) (222512233098323619 / 25000000000000000 : ℝ) (1956460024694881817 / 50000000000000000 : ℝ) := Enc.add h2 h11 (by norm_num) (by norm_num)
  have h13 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h14 : Enc (Real.log lam) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_lam (by norm_num) (log_ge_down (x := (-147774362773 / 2199023255552 : ℝ)) 1 12 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (-1182194902185 / 17592186044416 : ℝ)) 1 12 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h15 : Enc ((1 : ℝ) * (Real.log lam)) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.mul_nn_np h13 h14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h16 : Enc ((((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) (517023783715899487 / 62500000000000000 : ℝ) (38501091709619137859 / 1000000000000000000 : ℝ) := Enc.add h12 h15 (by norm_num) (by norm_num)
  have h17 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h18 : Enc ((2 : ℝ) * cTheta) (26093 / 25000 : ℝ) (2609329693 / 2500000000 : ℝ) := Enc.mul_nn h17 enc_cTheta2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : Enc (((2 : ℝ) * cTheta) * (Real.log kap)) (-101734075358078711 / 100000000000000000 : ℝ) (-101732917649109689 / 100000000000000000 : ℝ) := Enc.mul_nn_np h18 h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h20 : Enc (((((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) + (((2 : ℝ) * cTheta) * (Real.log kap))) (3627519892936802341 / 500000000000000000 : ℝ) (37483762533128040969 / 1000000000000000000 : ℝ) := Enc.add h16 h19 (by norm_num) (by norm_num)
  have h21 : Enc (f1 + (zv Ifin)) (167094890101966793 / 10000000000000000 : ℝ) (1670948901084583441 / 100000000000000000 : ℝ) := Enc.add Goldbach.Cert.Sharp.enc_f1 enc_zv_fin (by norm_num) (by norm_num)
  have h22 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h23 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h22 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h24 : Enc (((2 : ℝ) / (Real.exp 1)) * invs2pi) (29352532633225923 / 100000000000000000 : ℝ) (293525326364653813 / 1000000000000000000 : ℝ) := Enc.mul_nn h23 Goldbach.Cert.Sharp.enc_invs2pi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h25 : Enc ((f1 + (zv Ifin)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) (1700301433652893853 / 100000000000000000 : ℝ) (17003014337210488223 / 1000000000000000000 : ℝ) := Enc.add h21 h24 (by norm_num) (by norm_num)
  have h26 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h27 : Enc (Real.pi / (2 : ℝ)) (157079632679489661 / 100000000000000000 : ℝ) (78539816339744831 / 50000000000000000 : ℝ) := Enc.div_nn Goldbach.Cert.enc_pi h26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h28 : Enc (((f1 + (zv Ifin)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) + (Real.pi / (2 : ℝ))) (928690533166191757 / 50000000000000000 : ℝ) (18573810664005384843 / 1000000000000000000 : ℝ) := Enc.add h25 h27 (by norm_num) (by norm_num)
  have h29 : Enc ((((((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) + (((2 : ℝ) * cTheta) * (Real.log kap))) + (((f1 + (zv Ifin)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) + (Real.pi / (2 : ℝ)))) (12914425224598719911 / 500000000000000000 : ℝ) (14014393299283356453 / 250000000000000000 : ℝ) := Enc.add h20 h28 (by norm_num) (by norm_num)
  have h30 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h31 : Enc ((cZ Ifin) * (1 / 2 : ℝ)) (914130297868276033 / 1000000000000000000 : ℝ) (182826059573655209 / 200000000000000000 : ℝ) := Enc.mul_nn enc_cZ_fin h30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h32 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h8 h30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h33 : Enc ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ))) (188929444793798993 / 200000000000000000 : ℝ) (188929444797038453 / 200000000000000000 : ℝ) := Enc.mul_nn h7 h32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h34 : Enc (((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) (929388760918635499 / 500000000000000000 : ℝ) (185877752185346831 / 100000000000000000 : ℝ) := Enc.add h31 h33 (by norm_num) (by norm_num)
  have h35 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h36 : Enc ((1 : ℝ) * (1 : ℝ)) (1 : ℝ) (1 : ℝ) := Enc.mul_nn h13 h35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h37 : Enc ((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) (1429388760918635499 / 500000000000000000 : ℝ) (285877752185346831 / 100000000000000000 : ℝ) := Enc.add h34 h36 (by norm_num) (by norm_num)
  have h38 : Enc (((2 : ℝ) * cTheta) * (1 / 2 : ℝ)) (26093 / 50000 : ℝ) (2609329693 / 5000000000 : ℝ) := Enc.mul_nn h18 h30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h39 : Enc (((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) + (((2 : ℝ) * cTheta) * (1 / 2 : ℝ))) (1690318760918635499 / 500000000000000000 : ℝ) (338064346045346831 / 100000000000000000 : ℝ) := Enc.add h37 h38 (by norm_num) (by norm_num)
  have h40 : Enc (((((((cZ Ifin) * (Real.log kap)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * (((1 : ℝ) * (Real.log kap)) + aJ))) + ((1 : ℝ) * (Real.log lam))) + (((2 : ℝ) * cTheta) * (Real.log kap))) + (((f1 + (zv Ifin)) + (((2 : ℝ) / (Real.exp 1)) * invs2pi)) + (Real.pi / (2 : ℝ)))) / (((((cZ Ifin) * (1 / 2 : ℝ)) + ((invs2pi * ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) * ((1 : ℝ) * (1 / 2 : ℝ)))) + ((1 : ℝ) * (1 : ℝ))) + (((2 : ℝ) * cTheta) * (1 / 2 : ℝ)))) (12914425224598719911 / 1690321730226734155 : ℝ) (28028786598566712906 / 1690318760918635499 : ℝ) := Enc.div_nn h29 h39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h40.1
theorem M15_norm (I : Inputs) (L : ℝ) (hs : sM15 I ≠ 0) : fM15 I L = sM15 I * (L + cM15 I) :=
  affine_norm hs (M15_eq I L)

/-! ### Form `M16` -/
noncomputable def sM16 : ℝ := ((1 : ℝ) * (1 / 2 : ℝ))
noncomputable def numM16 : ℝ := (((1 : ℝ) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))))
noncomputable def cM16 : ℝ := numM16 / sM16
theorem M16_eq (L : ℝ) : fM16 L = sM16 * L + numM16 := by
  simp only [fM16, fPsh, f42, sM16, numM16]; ring
theorem M16_spos : 0 < sM16 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h3 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h3 (by norm_num)
theorem M16_clo : ((311 / 25 : ℝ)) ≤ cM16 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (Real.pi * lam) (167635383995551367 / 100000000000000000 : ℝ) (20954422999443921 / 12500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.enc_pi Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc ((Real.pi * lam) / kapm) (1676353839955513670 / 377299875649204033 : ℝ) (34924038332406535 / 7860414076025084 : ℝ) := Enc.div_nn h2 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc (((Real.pi * lam) / kapm) + iNs) (444302793365256713 / 100000000000000000 : ℝ) (444302793365256717 / 100000000000000000 : ℝ) := Enc.add h3 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num)
  have h5 : Enc (Real.log (((Real.pi * lam) / kapm) + iNs)) (149133611084471037 / 100000000000000000 : ℝ) (149133611124476271 / 100000000000000000 : ℝ) := Enc.log h4 (by norm_num) (log_ge_up (x := (-974228728961 / 8796093022208 : ℝ)) 2 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-1948457457923 / 17592186044416 : ℝ)) 2 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h6 : Enc ((1 : ℝ) * (Real.log (((Real.pi * lam) / kapm) + iNs))) (149133611084471037 / 100000000000000000 : ℝ) (149133611124476271 / 100000000000000000 : ℝ) := Enc.mul_nn h1 h5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Enc (4 : ℝ) (4 : ℝ) (4 : ℝ) := Enc.lit _
  have h8 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h9 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h8 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1))) (64365636572 / 13591409143 : ℝ) (128731273132 / 27182818283 : ℝ) := Enc.add h7 h9 (by norm_num) (by norm_num)
  have h11 : Enc (((1 : ℝ) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) (62270949931494427 / 10000000000000000 : ℝ) (311354749681534811 / 50000000000000000 : ℝ) := Enc.add h6 h10 (by norm_num) (by norm_num)
  have h12 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h13 : Enc ((1 : ℝ) * (1 / 2 : ℝ)) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.mul_nn h1 h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Enc ((((1 : ℝ) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((4 : ℝ) + ((2 : ℝ) / (Real.exp 1)))) / ((1 : ℝ) * (1 / 2 : ℝ))) (62270949931494427 / 5000000000000000 : ℝ) (311354749681534811 / 25000000000000000 : ℝ) := Enc.div_nn h11 h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h14.1
theorem M16_norm (L : ℝ) (hs : sM16 ≠ 0) : fM16 L = sM16 * (L + cM16) :=
  affine_norm hs (M16_eq L)

/-! ### Form `M17` -/
noncomputable def sM17 : ℝ := (((1 : ℝ) / (Real.exp 1)) * (1 / 2 : ℝ))
noncomputable def numM17 : ℝ := ((((1 : ℝ) / (Real.exp 1)) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((2 : ℝ) / (Real.exp 1)))
noncomputable def cM17 : ℝ := numM17 / sM17
theorem M17_eq (L : ℝ) : fM17 L = sM17 * L + numM17 := by
  simp only [fM17, fPsh, f42, sM17, numM17]; ring
theorem M17_spos : 0 < sM17 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((1 : ℝ) / (Real.exp 1)) (5000000000 / 13591409143 : ℝ) (10000000000 / 27182818283 : ℝ) := Enc.div_nn h1 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h4 : Enc (((1 : ℝ) / (Real.exp 1)) * (1 / 2 : ℝ)) (2500000000 / 13591409143 : ℝ) (5000000000 / 27182818283 : ℝ) := Enc.mul_nn h2 h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h4 (by norm_num)
theorem M17_clo : ((697 / 100 : ℝ)) ≤ cM17 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc ((1 : ℝ) / (Real.exp 1)) (5000000000 / 13591409143 : ℝ) (10000000000 / 27182818283 : ℝ) := Enc.div_nn h1 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (Real.pi * lam) (167635383995551367 / 100000000000000000 : ℝ) (20954422999443921 / 12500000000000000 : ℝ) := Enc.mul_nn Goldbach.Cert.enc_pi Goldbach.Cert.Sharp.enc_lam (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : Enc ((Real.pi * lam) / kapm) (1676353839955513670 / 377299875649204033 : ℝ) (34924038332406535 / 7860414076025084 : ℝ) := Enc.div_nn h3 Goldbach.Cert.Sharp.enc_kapm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc (((Real.pi * lam) / kapm) + iNs) (444302793365256713 / 100000000000000000 : ℝ) (444302793365256717 / 100000000000000000 : ℝ) := Enc.add h4 Goldbach.Cert.Sharp.enc_iNs (by norm_num) (by norm_num)
  have h6 : Enc (Real.log (((Real.pi * lam) / kapm) + iNs)) (149133611084471037 / 100000000000000000 : ℝ) (149133611124476271 / 100000000000000000 : ℝ) := Enc.log h5 (by norm_num) (log_ge_up (x := (-974228728961 / 8796093022208 : ℝ)) 2 15 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_up (x := (-1948457457923 / 17592186044416 : ℝ)) 2 15 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h7 : Enc (((1 : ℝ) / (Real.exp 1)) * (Real.log (((Real.pi * lam) / kapm) + iNs))) (149133611084471037 / 271828182860000000 : ℝ) (149133611124476271 / 271828182830000000 : ℝ) := Enc.mul_nn h2 h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h9 : Enc ((2 : ℝ) / (Real.exp 1)) (10000000000 / 13591409143 : ℝ) (20000000000 / 27182818283 : ℝ) := Enc.div_nn h8 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc ((((1 : ℝ) / (Real.exp 1)) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((2 : ℝ) / (Real.exp 1))) (349133611084471037 / 271828182860000000 : ℝ) (349133611124476271 / 271828182830000000 : ℝ) := Enc.add h7 h9 (by norm_num) (by norm_num)
  have h11 : Enc (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) := Enc.lit _
  have h12 : Enc (((1 : ℝ) / (Real.exp 1)) * (1 / 2 : ℝ)) (2500000000 / 13591409143 : ℝ) (5000000000 / 27182818283 : ℝ) := Enc.mul_nn h2 h11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : Enc (((((1 : ℝ) / (Real.exp 1)) * (Real.log (((Real.pi * lam) / kapm) + iNs))) + ((2 : ℝ) / (Real.exp 1))) / (((1 : ℝ) / (Real.exp 1)) * (1 / 2 : ℝ))) (698267222091878627 / 100000000000000000 : ℝ) (698267222326015989 / 100000000000000000 : ℝ) := Enc.div_nn h10 h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h13.1
theorem M17_norm (L : ℝ) (hs : sM17 ≠ 0) : fM17 L = sM17 * (L + cM17) :=
  affine_norm hs (M17_eq L)

/-! ### Form `M18` -/
noncomputable def sM18 : ℝ := ((1 : ℝ) * (1 : ℝ))
noncomputable def numM18 : ℝ := (((1 : ℝ) * ((1 : ℝ) + (Real.log lam))) + (3 : ℝ))
noncomputable def cM18 : ℝ := numM18 / sM18
theorem M18_eq (L : ℝ) : fM18 L = sM18 * L + numM18 := by
  simp only [fM18, flm, fll, f42, sM18, numM18]; ring
theorem M18_spos : 0 < sM18 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h3 : Enc ((1 : ℝ) * (1 : ℝ)) (1 : ℝ) (1 : ℝ) := Enc.mul_nn h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h3 (by norm_num)
theorem M18_clo : ((84 / 25 : ℝ)) ≤ cM18 := by
  have h1 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h2 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h3 : Enc (Real.log lam) (-78513598059819121 / 125000000000000000 : ℝ) (-628108784278498481 / 1000000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_lam (by norm_num) (log_ge_down (x := (-147774362773 / 2199023255552 : ℝ)) 1 12 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (-1182194902185 / 17592186044416 : ℝ)) 1 12 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h4 : Enc ((1 : ℝ) + (Real.log lam)) (46486401940180879 / 125000000000000000 : ℝ) (371891215721501519 / 1000000000000000000 : ℝ) := Enc.add h2 h3 (by norm_num) (by norm_num)
  have h5 : Enc ((1 : ℝ) * ((1 : ℝ) + (Real.log lam))) (46486401940180879 / 125000000000000000 : ℝ) (371891215721501519 / 1000000000000000000 : ℝ) := Enc.mul_nn h1 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc (3 : ℝ) (3 : ℝ) (3 : ℝ) := Enc.lit _
  have h7 : Enc (((1 : ℝ) * ((1 : ℝ) + (Real.log lam))) + (3 : ℝ)) (421486401940180879 / 125000000000000000 : ℝ) (3371891215721501519 / 1000000000000000000 : ℝ) := Enc.add h5 h6 (by norm_num) (by norm_num)
  have h8 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h9 : Enc ((1 : ℝ) * (1 : ℝ)) (1 : ℝ) (1 : ℝ) := Enc.mul_nn h1 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc ((((1 : ℝ) * ((1 : ℝ) + (Real.log lam))) + (3 : ℝ)) / ((1 : ℝ) * (1 : ℝ))) (421486401940180879 / 125000000000000000 : ℝ) (3371891215721501519 / 1000000000000000000 : ℝ) := Enc.div_nn h7 h9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h10.1
theorem M18_norm (L : ℝ) (hs : sM18 ≠ 0) : fM18 L = sM18 * (L + cM18) :=
  affine_norm hs (M18_eq L)

/-! ### Form `M19` -/
noncomputable def sM19 : ℝ := ((24 : ℝ) * (1 : ℝ))
noncomputable def numM19 : ℝ := (((24 : ℝ) * ((1 : ℝ) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi)))) + (24 : ℝ))
noncomputable def cM19 : ℝ := numM19 / sM19
theorem M19_eq (L : ℝ) : fM19 L = sM19 * L + numM19 := by
  simp only [fM19, fln, f42, sM19, numM19]; ring
theorem M19_spos : 0 < sM19 := by
  have h1 : Enc (24 : ℝ) (24 : ℝ) (24 : ℝ) := Enc.lit _
  have h2 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h3 : Enc ((24 : ℝ) * (1 : ℝ)) (24 : ℝ) (24 : ℝ) := Enc.mul_nn h1 h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact Enc.pos h3 (by norm_num)
theorem M19_clo : ((-21 / 50 : ℝ)) ≤ cM19 := by
  have h1 : Enc (24 : ℝ) (24 : ℝ) (24 : ℝ) := Enc.lit _
  have h2 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h3 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h4 : Enc ((2 : ℝ) * kap) (3773 / 5000 : ℝ) (3773 / 5000 : ℝ) := Enc.mul_nn h3 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : Enc (((2 : ℝ) * kap) * kap) (14235529 / 50000000 : ℝ) (14235529 / 50000000 : ℝ) := Enc.mul_nn h4 Goldbach.Cert.Sharp.enc_kap (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h6 : Enc ((((2 : ℝ) * kap) * kap) / Real.pi) (453130961575605143 / 5000000000000000000 : ℝ) (906261923151210287 / 10000000000000000000 : ℝ) := Enc.div_nn h5 Goldbach.Cert.enc_pi (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Enc (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi)) (-937895316252567 / 390625000000000 : ℝ) (-30012650112581157 / 12500000000000000 : ℝ) := Enc.log h6 (by norm_num) (log_ge_down (x := (4837683358779 / 17592186044416 : ℝ)) 3 27 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (2418841679389 / 8796093022208 : ℝ)) 3 27 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h8 : Enc ((1 : ℝ) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi))) (-547270316252567 / 390625000000000 : ℝ) (-17512650112581157 / 12500000000000000 : ℝ) := Enc.add h2 h7 (by norm_num) (by norm_num)
  have h9 : Enc ((24 : ℝ) * ((1 : ℝ) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi)))) (-1641810948757701 / 48828125000000 : ℝ) (-52537950337743471 / 1562500000000000 : ℝ) := Enc.mul_nn_np h1 h8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h10 : Enc (24 : ℝ) (24 : ℝ) (24 : ℝ) := Enc.lit _
  have h11 : Enc (((24 : ℝ) * ((1 : ℝ) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi)))) + (24 : ℝ)) (-469935948757701 / 48828125000000 : ℝ) (-15037950337743471 / 1562500000000000 : ℝ) := Enc.add h9 h10 (by norm_num) (by norm_num)
  have h12 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h13 : Enc ((24 : ℝ) * (1 : ℝ)) (24 : ℝ) (24 : ℝ) := Enc.mul_nn h1 h12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h14 : Enc ((((24 : ℝ) * ((1 : ℝ) + (Real.log ((((2 : ℝ) * kap) * kap) / Real.pi)))) + (24 : ℝ)) / ((24 : ℝ) * (1 : ℝ))) (-156645316252567 / 390625000000000 : ℝ) (-5012650112581157 / 12500000000000000 : ℝ) := Enc.div_np h11 h13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h14.1
theorem M19_norm (L : ℝ) (hs : sM19 ≠ 0) : fM19 L = sM19 * (L + cM19) :=
  affine_norm hs (M19_eq L)

/-! ### Forms `M₆`, `M₇`, `M₁₀` (coefficients `𝗓₀`, `𝖽₀`, `ℛ₁`; by hand) -/
noncomputable def sM6 (I : Inputs) : ℝ := 3 * I.z0
noncomputable def numM6 (I : Inputs) : ℝ := 3 * I.z0 * Real.log (lam / 2) + (I.z0 / Real.exp 1 + 4 / Real.exp 1)
noncomputable def cM6 (I : Inputs) : ℝ := numM6 I / sM6 I
noncomputable def sM7 (I : Inputs) : ℝ := 3 * d0 I
noncomputable def numM7 (I : Inputs) : ℝ :=
  3 * d0 I * Real.log (lam / 2) + (d0 I / Real.exp 1 + 2 * Real.sqrt 2 * I.z0 / Real.exp 1 + 2 + c_e)
noncomputable def cM7 (I : Inputs) : ℝ := numM7 I / sM7 I
noncomputable def sM10 : ℝ := cTheta * (1 / 2)
noncomputable def numM10 (I : Inputs) : ℝ := cTheta * Real.log kap + R1 I
noncomputable def cM10 (I : Inputs) : ℝ := numM10 I / sM10
theorem M6_eq (I : Inputs) (L : ℝ) : fM6 I L = sM6 I * L + numM6 I := by
  simp only [fM6, flB2, sM6, numM6]; ring
theorem M7_eq (I : Inputs) (L : ℝ) : fM7 I L = sM7 I * L + numM7 I := by
  simp only [fM7, flB2, sM7, numM7]; ring
theorem M10_eq (I : Inputs) (L : ℝ) : fM10 I L = sM10 * L + numM10 I := by
  simp only [fM10, fLk, sM10, numM10]; ring
theorem M6_norm (I : Inputs) (L : ℝ) (hs : sM6 I ≠ 0) : fM6 I L = sM6 I * (L + cM6 I) :=
  affine_norm hs (M6_eq I L)
theorem M7_norm (I : Inputs) (L : ℝ) (hs : sM7 I ≠ 0) : fM7 I L = sM7 I * (L + cM7 I) :=
  affine_norm hs (M7_eq I L)
theorem M10_norm (I : Inputs) (L : ℝ) (hs : sM10 ≠ 0) : fM10 I L = sM10 * (L + cM10 I) :=
  affine_norm hs (M10_eq I L)
theorem enc_auxM6 : Enc (Real.log (lam / 2) + 1 / (3 * Real.exp 1)) (-119862948475216523 / 100000000000000000 : ℝ) (-2996573710846443 / 2500000000000000 : ℝ) := by
  have h1 : Enc (2 : ℝ) (2 : ℝ) (2 : ℝ) := Enc.lit _
  have h2 : Enc (lam / (2 : ℝ)) (667 / 2500 : ℝ) (667 / 2500 : ℝ) := Enc.div_nn Goldbach.Cert.Sharp.enc_lam h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : Enc (Real.log (lam / (2 : ℝ))) (-16515699564203591 / 12500000000000000 : ℝ) (-132125596473623279 / 100000000000000000 : ℝ) := Enc.log h2 (by norm_num) (log_ge_down (x := (-147774362773 / 2199023255552 : ℝ)) 2 12 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (-1182194902185 / 17592186044416 : ℝ)) 2 12 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  have h4 : Enc (1 : ℝ) (1 : ℝ) (1 : ℝ) := Enc.lit _
  have h5 : Enc (3 : ℝ) (3 : ℝ) (3 : ℝ) := Enc.lit _
  have h6 : Enc ((3 : ℝ) * (Real.exp 1)) (81548454849 / 10000000000 : ℝ) (40774227429 / 5000000000 : ℝ) := Enc.mul_nn h5 Goldbach.Cert.enc_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h7 : Enc ((1 : ℝ) / ((3 : ℝ) * (Real.exp 1))) (5000000000 / 40774227429 : ℝ) (10000000000 / 81548454849 : ℝ) := Enc.div_nn h4 h6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h8 : Enc ((Real.log (lam / (2 : ℝ))) + ((1 : ℝ) / ((3 : ℝ) * (Real.exp 1)))) (-119862948475216523 / 100000000000000000 : ℝ) (-2996573710846443 / 2500000000000000 : ℝ) := Enc.add h3 h7 (by norm_num) (by norm_num)
  exact h8
theorem enc_logkap : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := by
  have h1 : Enc (Real.log kap) (-243678663027421403 / 250000000000000000 : ℝ) (-487357325954804401 / 500000000000000000 : ℝ) := Enc.log Goldbach.Cert.Sharp.enc_kap (by norm_num) (log_ge_down (x := (1079280613825 / 4398046511104 : ℝ)) 1 24 (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)) (log_le_down (x := (4317122455299 / 17592186044416 : ℝ)) 1 24 (by norm_num) (by norm_num) (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num))
  exact h1
theorem z0_fin_pos : 0 < Ifin.z0 := Box.z0_pos
theorem d0_fin_pos : 0 < d0 Ifin := lt_of_lt_of_le one_pos (enc_d0 Ifin Ifin_bounds).1
theorem M6_spos : 0 < sM6 Ifin := by unfold sM6; linarith [z0_fin_pos]
theorem M7_spos : 0 < sM7 Ifin := by unfold sM7; linarith [d0_fin_pos]
theorem M10_spos : 0 < sM10 := by unfold sM10; linarith [enc_cTheta2.1]
theorem M6_clo : ((-6 / 5 : ℝ)) ≤ cM6 Ifin := by
  have hz := z0_fin_pos
  have ha := enc_auxM6.1
  have he := Real.exp_pos 1
  unfold cM6 numM6 sM6
  rw [le_div_iff₀ (by positivity)]
  have h1 : 3 * Ifin.z0 * (1 / (3 * Real.exp 1)) = Ifin.z0 / Real.exp 1 := by field_simp
  have h2 : 0 ≤ 4 / Real.exp 1 := by positivity
  have h3 : 3 * Ifin.z0 * ((-6 / 5 : ℝ)) ≤ 3 * Ifin.z0 * (Real.log (lam / 2) + 1 / (3 * Real.exp 1)) :=
    mul_le_mul_of_nonneg_left (le_trans (by norm_num) ha) (by positivity)
  nlinarith
theorem M7_clo : ((-6 / 5 : ℝ)) ≤ cM7 Ifin := by
  have hd := d0_fin_pos
  have hz := (Ifin_bounds).z0.1
  have hce := ce_nonneg
  have ha := enc_auxM6.1
  have he := Real.exp_pos 1
  unfold cM7 numM7 sM7
  rw [le_div_iff₀ (by positivity)]
  have h1 : 3 * d0 Ifin * (1 / (3 * Real.exp 1)) = d0 Ifin / Real.exp 1 := by field_simp
  have h2 : 0 ≤ 2 * Real.sqrt 2 * Ifin.z0 / Real.exp 1 := by positivity
  have h3 : 3 * d0 Ifin * ((-6 / 5 : ℝ)) ≤ 3 * d0 Ifin * (Real.log (lam / 2) + 1 / (3 * Real.exp 1)) :=
    mul_le_mul_of_nonneg_left (le_trans (by norm_num) ha) (by positivity)
  nlinarith
theorem M10_clo : ((-39 / 20 : ℝ)) ≤ cM10 Ifin := by
  have hc := enc_cTheta2.1
  have hR := (enc_R1 Ifin Ifin_bounds).1
  have hk := enc_logkap.1
  unfold cM10 numM10 sM10
  rw [le_div_iff₀ (by norm_num; linarith)]
  have h3 : cTheta * ((-39 / 40 : ℝ)) ≤ cTheta * Real.log kap :=
    mul_le_mul_of_nonneg_left (le_trans (by norm_num) hk) (by linarith)
  nlinarith

end Goldbach.Cert.Estar
