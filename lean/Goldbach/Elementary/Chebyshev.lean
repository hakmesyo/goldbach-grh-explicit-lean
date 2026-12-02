import Mathlib
import Goldbach.Elementary.SingularSeries
import Goldbach.Elementary.PrimePowers
import Goldbach.TheoremA
import Goldbach.Cert.Close2d

/-!
# Chebyshev step, blocks, dyadic summation; Theorem A from Proposition K̄* (Phase 5, step 3)

Paper source: `code/notes/lemmas_4b.md` (Revision 1), Lemma P7 (Setting, (a), (a′), (b), (c), (d));
assembly: `code/notes/lemmas_4c_part2.md` §6 (steps 1–4) and `lemmas_4c_part3.md` §9.2, §13.

**Setting (P7).** `b > 1`, `λ > 0`, a real `N_* ≥ e³`, and `η_* = g(N_*)/(2C₂N_*) < 1`. In Lean the
constant `C₂` of the setting may be replaced by any `c` with `0 < c ≤ C₂` (`etaP c N_*`); this is the
paper's step 3 of `lemmas_4c_part2.md` §6 ("replacing `C₂` by `c₂⁻ ≤ C₂` only increases the bound"),
done here once and for all: the only use of `C₂` is `𝔖(n) ≥ 2C₂ ≥ 2c` (P5(b)).

`V(N) = Σ_{n≥1} (R(n) − n𝔖(n))² e^{−2n/(λN)}` (`V`; the `n = 0` term of the `tsum` over `ℕ` is `0`,
`Vterm_zero`). The series converges (`Vterm_summable`), as stated in the P7 Setting.

Proved here (no `sorry`, no hypothesis beyond the stated ones):
* P7(a)+(a′) `cheb_step`: for `N_* ≤ A`, `N/b ≤ A`, `N_* ≤ N`:
  `(E(N) − E(A)) · C₂²(1−η_*)² N² m_b(λ) ≤ V(N)` (counting function `E(⌊·⌋)`), with
  `m_b(λ) = min(4/b² e^{−2/(bλ)}, 4e^{−2/λ})` (`Cert.m_b`). The endpoint minimum of
  `h(x) = x² e^{−2x/(λN)}` on `[N/b, N]` is proved by concavity of `log h` (P7 proof of (a), step 3).
* P7(b)+(c) `P7_c`: if `V(N) ≤ K̄ N^{5/2}(log N)³` for every real `N ≥ N_*`, then for every real
  `X ≥ N_*`: `E(X) ≤ 𝒦 X^{1/2}(log X)³ + N_*/2`, `𝒦 = F1·(1/c²)·(1−η_*)^{−2}·(1/m_b)·K̄`,
  `F1 = 1/(1 − b^{−1/2})`. The block decomposition is the paper's (blocks `N_j = X b^{−j}`,
  `A_j = N_j/b` for `j < J`, truncated last block `A_J = N_*`); the Lean proof runs it as an induction
  on the number of blocks (`blocks_induction`), which visits exactly these blocks.
* P7(d) `P7_d`: for `X ≥ X₀ ≥ N_*`, `E(X) ≤ (𝒦 + N_*/(2X₀^{1/2}(log X₀)³)) X^{1/2}(log X)³`.
* **`theoremA_used_of_propKstar : PropKstar_analytic → TheoremA_used`** (main formal statement, definitions.md
  Sürüm 1.4a; `theoremA_of_propKstar : PropKstar_analytic → TheoremA_final` follows by `D1_BMOR_imp_D1_used`)
  — Theorem A (C = 311/100 = 3.11,
  definitions.md Sürüm 1.5) from the analytic statement of Proposition K̄* (`lemmas_4c_part3.md` §9.1, with
  `a₀ = a₀'` of the (i+) form of Lemma U, `code/notes/S1_iplus_lemma.md`), with the parameters `b = 207/50`,
  `λ = 667/1250`, `κ = 3773/10000`, `N_* = 64670000000000`, `X₀ = 4·10^18`, `c = C2mP 10000 ≤ C₂` (P5(c),
  `SingularSeries.lean`), and the numerical side from `Cert.Estar.propKstar_numeric_full`
  (`C_formula ≤ C_A = 311/100`, (C4)). Sürüm 1.3 (geçersiz, Sürüm 1.5): `C = 22/5 = 4.4`, `a₀ = a₀♮` of Lemma U♮
  (`lemmas_4c_part4.md` §4). Sürüm 1.1 (geçersiz, Sürüm 1.3): `C = 5.13`, `κ = 937/2000`, `a₀` of
  Lemma U (Rev. 1).
  The premise `PropKstar_analytic` is proved in `Analytic/Montage.lean`
  (`Goldbach.Analytic.LowOrder.propKstar_analytic_holds`), which gives `theoremA_used_holds : TheoremA_used`.
-/

namespace Goldbach.Elementary

open Finset Real Filter

/-! ## The variance `V(N)` -/

/-- The `n`-th term of `V(N)`: `(R(n) − n𝔖(n))² e^{−2n/(λN)}`. -/
noncomputable def Vterm (lam N : ℝ) (n : ℕ) : ℝ :=
  (Rfun n - n * singSeries n) ^ 2 * Real.exp (-2 * n / (lam * N))

/-- `V(N) = Σ_{n≥1} (R(n) − n𝔖(n))² e^{−2n/(λN)}` (lemmas_4b P7 Setting; `lemmas_4c_part2.md` P4c),
written as the `tsum` over all `n : ℕ` (the term `n = 0` is `0`, `Vterm_zero`). -/
noncomputable def V (lam N : ℝ) : ℝ := ∑' n : ℕ, Vterm lam N n

theorem Vterm_nonneg (lam N : ℝ) (n : ℕ) : 0 ≤ Vterm lam N n :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem Vterm_zero (lam N : ℝ) : Vterm lam N 0 = 0 := by
  simp [Vterm, Rfun]

/-- The series `V(N)` converges for `λ > 0`, `N > 0` (P7 Setting: `R(n) ≤ (n+1)n²`, `𝔖(n) ≤ 2n`, against
exponential decay). -/
theorem Vterm_summable {lam N : ℝ} (hlam : 0 < lam) (hN : 0 < N) : Summable (Vterm lam N) := by
  set r := 2 / (lam * N) with hr_def
  have hr : 0 < r := by positivity
  have hg : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 6 * Real.exp (-r * n)) := by
    have h := ((summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 6 hr)).mul_left
      (Real.exp r)
    refine h.congr (fun n => ?_)
    push_cast
    rw [show -r * ((n : ℝ) + 1) = -r * n + -r by ring, Real.exp_add, Real.exp_neg]
    field_simp
  refine Summable.of_nonneg_of_le (fun n => Vterm_nonneg lam N n) (fun n => ?_) (hg.mul_left 9)
  unfold Vterm
  have hR0 := Rfun_nonneg n
  have hS0 : 0 ≤ (n : ℝ) * singSeries n := mul_nonneg (Nat.cast_nonneg n) (singSeries_nonneg n)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hR : Rfun n ≤ ((n : ℝ) + 1) ^ 3 := by
    have := Rfun_le n
    nlinarith
  have hS : (n : ℝ) * singSeries n ≤ 2 * ((n : ℝ) + 1) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h0 | h1
    · subst h0; simp
    · have h2 := mul_le_mul_of_nonneg_left (singSeries_le (n := n) h1) hn0
      nlinarith
  have hsq : (Rfun n - n * singSeries n) ^ 2 ≤ (3 * ((n : ℝ) + 1) ^ 3) ^ 2 := by
    have h1 : (Rfun n - n * singSeries n) ^ 2 ≤ (Rfun n + n * singSeries n) ^ 2 := by nlinarith
    exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hexp : Real.exp (-2 * n / (lam * N)) = Real.exp (-r * n) := by
    congr 1; rw [hr_def]; ring
  rw [hexp]
  calc (Rfun n - n * singSeries n) ^ 2 * Real.exp (-r * n)
      ≤ (3 * ((n : ℝ) + 1) ^ 3) ^ 2 * Real.exp (-r * n) :=
        mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = 9 * (((n : ℝ) + 1) ^ 6 * Real.exp (-r * n)) := by ring

/-! ## P7(a): the Chebyshev step -/

/-- `η_* = g(N_*)/(2cN_*)` with `c` in place of `C₂` (P7 Setting (H); `c ≤ C₂`). -/
noncomputable def etaP (c Ns : ℝ) : ℝ := gP6 Ns / (2 * c * Ns)

theorem exp3_eq : Real.exp 3 = Real.exp 1 ^ 3 := by
  rw [← Real.exp_nat_mul]; norm_num

/-- P7(a) step 1 + 4: for even exceptional `n ≥ N_* ≥ e³` (`n ≥ 4`):
`n𝔖(n) − R(n) ≥ 2c(1 − η_*) n`. -/
theorem exc_lower {c Ns : ℝ} (hc : 0 < c) (hcC : c ≤ C2) (hNs : Real.exp 3 ≤ Ns) {n : ℕ}
    (hn4 : 4 ≤ n) (hev : Even n) (hns : ¬ IsSumOfTwoPrimes n) (hnN : Ns ≤ n) :
    2 * c * (1 - etaP c Ns) * n ≤ n * singSeries n - Rfun n := by
  have hNs0 : 0 < Ns := lt_of_lt_of_le (Real.exp_pos 3) hNs
  have hR := Rfun_le_gP6 hn4 hns
  have hg := gP6_le_of_ge hNs hnN
  have hS := singSeries_ge hev
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have heq : gP6 Ns / Ns = 2 * c * etaP c Ns := by
    unfold etaP; field_simp
  rw [heq] at hg
  have : 2 * c * n ≤ n * singSeries n := by nlinarith
  nlinarith

/-- P7(a′) (common minimum): for `x ∈ [N/b, N]`, `x² e^{−2x/(λN)} ≥ N² m_b(λ)/4`, by concavity of
`log h(x) = 2 log x − 2x/(λN)` (P7 proof of (a), step 3; proof of (a′)). -/
theorem weight_ge {b lam N x : ℝ} (hb : 1 < b) (hlam : 0 < lam) (hN : 0 < N) (hx1 : N / b ≤ x)
    (hx2 : x ≤ N) :
    N ^ 2 * Cert.m_b b lam / 4 ≤ x ^ 2 * Real.exp (-2 * x / (lam * N)) := by
  set k := 2 / (lam * N) with hk
  have hk0 : 0 ≤ k := by positivity
  set f : ℝ → ℝ := fun y => (2 : ℝ) • Real.log y - k • id y with hf
  have hconc : ConcaveOn ℝ (Set.Ioi 0) f :=
    (strictConcaveOn_log_Ioi.concaveOn.smul (by norm_num : (0 : ℝ) ≤ 2)).sub
      ((convexOn_id (convex_Ioi 0)).smul hk0)
  have hexpf : ∀ y : ℝ, 0 < y → Real.exp (f y) = y ^ 2 * Real.exp (-2 * y / (lam * N)) := by
    intro y hy
    simp only [hf, smul_eq_mul, id]
    rw [show 2 * Real.log y - k * y = Real.log y + Real.log y + (-2 * y / (lam * N)) by
      rw [hk]; ring]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hy]; ring
  have hb0 : 0 < b := by linarith
  have hNb : 0 < N / b := div_pos hN hb0
  have hmin := hconc.min_le_of_mem_Icc (Set.mem_Ioi.2 hNb) (Set.mem_Ioi.2 hN) ⟨hx1, hx2⟩
  have hx0 : 0 < x := lt_of_lt_of_le hNb hx1
  have e1 : Real.exp (f (N / b)) = N ^ 2 * (4 / b ^ 2 * Real.exp (-2 / (b * lam))) / 4 := by
    rw [hexpf _ hNb]
    rw [show -2 * (N / b) / (lam * N) = -2 / (b * lam) by field_simp]
    field_simp
  have e2 : Real.exp (f N) = N ^ 2 * (4 * Real.exp (-2 / lam)) / 4 := by
    rw [hexpf _ hN]
    rw [show -2 * N / (lam * N) = -2 / lam by field_simp]
    ring
  rw [← hexpf x hx0]
  have hN2 : 0 ≤ N ^ 2 / 4 := by positivity
  rcases le_total (f (N / b)) (f N) with h | h
  · rw [min_eq_left h] at hmin
    calc N ^ 2 * Cert.m_b b lam / 4 ≤ N ^ 2 * (4 / b ^ 2 * Real.exp (-2 / (b * lam))) / 4 := by
          unfold Cert.m_b
          have := min_le_left (4 / b ^ 2 * Real.exp (-2 / (b * lam))) (4 * Real.exp (-2 / lam))
          nlinarith
      _ = Real.exp (f (N / b)) := e1.symm
      _ ≤ Real.exp (f x) := Real.exp_le_exp.2 hmin
  · rw [min_eq_right h] at hmin
    calc N ^ 2 * Cert.m_b b lam / 4 ≤ N ^ 2 * (4 * Real.exp (-2 / lam)) / 4 := by
          unfold Cert.m_b
          have := min_le_right (4 / b ^ 2 * Real.exp (-2 / (b * lam))) (4 * Real.exp (-2 / lam))
          nlinarith
      _ = Real.exp (f N) := e2.symm
      _ ≤ Real.exp (f x) := Real.exp_le_exp.2 hmin

theorem m_b_pos {b lam : ℝ} (hb : 1 < b) : 0 < Cert.m_b b lam := by
  unfold Cert.m_b
  have hb0 : 0 < b := by linarith
  exact lt_min (by positivity) (by positivity)

/-- Counting split: `E(⌊N⌋) ≤ E(⌊A⌋) + #{n ∈ exceptions(⌊N⌋) : A < n}` (`A ≥ 0`). -/
theorem E_split {A N : ℝ} (_hA : 0 ≤ A) :
    (E ⌊N⌋₊ : ℝ) ≤ E ⌊A⌋₊ + ((goldbachExceptions ⌊N⌋₊).filter (fun n : ℕ => A < (n : ℝ))).card := by
  have hsub : goldbachExceptions ⌊N⌋₊ ⊆
      goldbachExceptions ⌊A⌋₊ ∪ (goldbachExceptions ⌊N⌋₊).filter (fun n : ℕ => A < (n : ℝ)) := by
    intro n hn
    by_cases h : A < (n : ℝ)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hn, h⟩)
    · apply Finset.mem_union_left
      push Not at h
      unfold goldbachExceptions at hn ⊢
      rw [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1, Nat.le_floor h⟩, hn.2⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  unfold E
  exact_mod_cast this

/-- **Lemma P7(a)+(a′)** (lemmas_4b), Chebyshev step with the common minimum: if `N_* ≤ A`,
`N/b ≤ A` and `N_* ≤ N`, then
`(E(N) − E(A)) · c²(1 − η_*)² N² m_b(λ) ≤ V(N)` (number of exceptional even `n ∈ (A, N]` times
`μ(A,N) ≥ c²(1−η_*)²N²m_b(λ)`). -/
theorem cheb_step {b lam c Ns : ℝ} (hb : 1 < b) (hlam : 0 < lam) (hc : 0 < c) (hcC : c ≤ C2)
    (hNs : Real.exp 3 ≤ Ns) (heta : etaP c Ns < 1) {A N : ℝ} (hA : Ns ≤ A) (hbA : N / b ≤ A)
    (hN : Ns ≤ N) :
    ((E ⌊N⌋₊ : ℝ) - E ⌊A⌋₊) * (c ^ 2 * (1 - etaP c Ns) ^ 2 * N ^ 2 * Cert.m_b b lam) ≤
      V lam N := by
  have hNs0 : 0 < Ns := lt_of_lt_of_le (Real.exp_pos 3) hNs
  have hN0 : 0 < N := lt_of_lt_of_le hNs0 hN
  have hA0 : 0 ≤ A := (lt_of_lt_of_le hNs0 hA).le
  set D := (goldbachExceptions ⌊N⌋₊).filter (fun n : ℕ => A < (n : ℝ)) with hD
  set μ := c ^ 2 * (1 - etaP c Ns) ^ 2 * N ^ 2 * Cert.m_b b lam with hμ
  have hmb := m_b_pos (lam := lam) hb
  have hμ0 : 0 ≤ μ := by positivity
  have hsplit := E_split (N := N) hA0
  have hterm : ∀ n ∈ D, μ ≤ Vterm lam N n := by
    intro n hn
    rw [hD, Finset.mem_filter] at hn
    obtain ⟨hn1, hAn⟩ := hn
    unfold goldbachExceptions at hn1
    rw [Finset.mem_filter, Finset.mem_Icc] at hn1
    obtain ⟨⟨hn4, hnN⟩, hev, hns⟩ := hn1
    have hnN' : (n : ℝ) ≤ N := (Nat.le_floor_iff hN0.le).1 hnN
    have hNsn : Ns ≤ (n : ℝ) := hA.trans hAn.le
    have hlow := exc_lower hc hcC hNs hn4 hev hns hNsn
    have heta0 : 0 ≤ 1 - etaP c Ns := by linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hpos : 0 ≤ 2 * c * (1 - etaP c Ns) * n := by positivity
    have hsq : (2 * c * (1 - etaP c Ns) * n) ^ 2 ≤ (Rfun n - n * singSeries n) ^ 2 := by
      rw [show (Rfun n - n * singSeries n) ^ 2 = (n * singSeries n - Rfun n) ^ 2 by ring]
      exact pow_le_pow_left₀ hpos hlow 2
    have hw := weight_ge hb hlam hN0 (hbA.trans hAn.le) hnN'
    unfold Vterm
    have hE : 0 ≤ Real.exp (-2 * n / (lam * N)) := (Real.exp_pos _).le
    calc μ = 4 * c ^ 2 * (1 - etaP c Ns) ^ 2 * (N ^ 2 * Cert.m_b b lam / 4) := by rw [hμ]; ring
      _ ≤ 4 * c ^ 2 * (1 - etaP c Ns) ^ 2 * ((n : ℝ) ^ 2 * Real.exp (-2 * n / (lam * N))) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = (2 * c * (1 - etaP c Ns) * n) ^ 2 * Real.exp (-2 * n / (lam * N)) := by ring
      _ ≤ (Rfun n - n * singSeries n) ^ 2 * Real.exp (-2 * n / (lam * N)) :=
          mul_le_mul_of_nonneg_right hsq hE
  have hsum : (D.card : ℝ) * μ ≤ V lam N := by
    calc (D.card : ℝ) * μ = ∑ _n ∈ D, μ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ D, Vterm lam N n := Finset.sum_le_sum hterm
      _ ≤ V lam N := (Vterm_summable hlam hN0).sum_le_tsum D (fun n _ => Vterm_nonneg lam N n)
  calc ((E ⌊N⌋₊ : ℝ) - E ⌊A⌋₊) * μ ≤ (D.card : ℝ) * μ :=
        mul_le_mul_of_nonneg_right (by linarith) hμ0
    _ ≤ V lam N := hsum

/-! ## P7(b), (c): blocks and dyadic summation -/

/-- `E(m) ≤ m/2` (at most `m/2` even integers in `[4, m]`; used for `(0, N_*]`, P7(b) step 4). -/
theorem E_le_half (m : ℕ) : (E m : ℝ) ≤ (m : ℝ) / 2 := by
  have hcard : E m ≤ (Finset.Icc 1 (m / 2)).card := by
    unfold E
    apply Finset.card_le_card_of_injOn (fun n => n / 2)
    · intro n hn
      simp only [goldbachExceptions, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_Icc, Set.mem_Icc]
      constructor
      · omega
      · exact Nat.div_le_div_right hn.1.2
    · intro n1 h1 n2 h2 h
      simp only [goldbachExceptions, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at h1 h2
      simp only at h
      rw [← Nat.div_two_mul_two_of_even h1.2.1, ← Nat.div_two_mul_two_of_even h2.2.1, h]
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  calc (E m : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (m : ℝ) / 2 := Nat.cast_div_le

/-- `N^{5/2} = N²√N` for `N ≥ 0`. -/
theorem rpow_five_halves {N : ℝ} (hN : 0 ≤ N) : N ^ ((5 : ℝ) / 2) = N ^ 2 * Real.sqrt N := by
  rcases hN.eq_or_lt with h | h
  · subst h; simp
  · rw [show (5 : ℝ) / 2 = 2 + 1 / 2 by norm_num, Real.rpow_add h, Real.sqrt_eq_rpow]
    norm_cast

/-- One block (P7(a′) + hypothesis on `V`): for `N_* ≤ A`, `N/b ≤ A`, `N_* ≤ N`,
`E(N) ≤ E(A) + K̄/(c²(1−η_*)² m_b) · √N (log N)³`. -/
theorem block_bound {b lam c Ns Kb : ℝ} (hb : 1 < b) (hlam : 0 < lam) (hc : 0 < c) (hcC : c ≤ C2)
    (hNs : Real.exp 3 ≤ Ns) (heta : etaP c Ns < 1) {A N : ℝ} (hA : Ns ≤ A) (hbA : N / b ≤ A)
    (hN : Ns ≤ N) (hV : V lam N ≤ Kb * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3) :
    (E ⌊N⌋₊ : ℝ) ≤ E ⌊A⌋₊ +
      Kb / (c ^ 2 * (1 - etaP c Ns) ^ 2 * Cert.m_b b lam) * Real.sqrt N * Real.log N ^ 3 := by
  have hNs0 : 0 < Ns := lt_of_lt_of_le (Real.exp_pos 3) hNs
  have hN0 : 0 < N := lt_of_lt_of_le hNs0 hN
  have hstep := cheb_step hb hlam hc hcC hNs heta hA hbA hN
  have hmb := m_b_pos (lam := lam) hb
  have he : 0 < 1 - etaP c Ns := by linarith
  set F := c ^ 2 * (1 - etaP c Ns) ^ 2 * Cert.m_b b lam with hF
  have hF0 : 0 < F := by positivity
  rw [rpow_five_halves hN0.le] at hV
  have h1 : ((E ⌊N⌋₊ : ℝ) - E ⌊A⌋₊) * F * N ^ 2 ≤ Kb * Real.sqrt N * Real.log N ^ 3 * N ^ 2 := by
    calc ((E ⌊N⌋₊ : ℝ) - E ⌊A⌋₊) * F * N ^ 2
        = ((E ⌊N⌋₊ : ℝ) - E ⌊A⌋₊) * (c ^ 2 * (1 - etaP c Ns) ^ 2 * N ^ 2 * Cert.m_b b lam) := by
          rw [hF]; ring
      _ ≤ V lam N := hstep
      _ ≤ Kb * (N ^ 2 * Real.sqrt N) * Real.log N ^ 3 := hV
      _ = Kb * Real.sqrt N * Real.log N ^ 3 * N ^ 2 := by ring
  have h2 : ((E ⌊N⌋₊ : ℝ) - E ⌊A⌋₊) * F ≤ Kb * Real.sqrt N * Real.log N ^ 3 :=
    le_of_mul_le_mul_right h1 (by positivity)
  have h3 : (E ⌊N⌋₊ : ℝ) - E ⌊A⌋₊ ≤ Kb * Real.sqrt N * Real.log N ^ 3 / F := by
    rw [le_div_iff₀ hF0]; exact h2
  have h4 : Kb * Real.sqrt N * Real.log N ^ 3 / F = Kb / F * Real.sqrt N * Real.log N ^ 3 := by
    field_simp
  linarith

/-- **P7(b)+(c) by induction on the number of blocks.** Fix `X ≥ N_*` and put
`Q = K̄/(c²(1−η_*)²m_b) · (log X)³`, `β = 1/√b`. If `Y ∈ [N_*, X]` and `Y < N_* b^k`, then
`E(Y) ≤ Q √Y/(1−β) + N_*/2`. Step: if `Y < N_* b` the single (truncated) block `(N_*, Y]`
(`A = N_* ≥ Y/b`); otherwise the block `(Y/b, Y]` and the induction hypothesis at `Y/b`
(blocks `N_j = X b^{−j}`, `A_j = N_{j+1}`, last block truncated at `N_*`). -/
theorem blocks_induction {b lam c Ns Kb X : ℝ} (hb : 1 < b) (hlam : 0 < lam) (hc : 0 < c)
    (hcC : c ≤ C2) (hNs : Real.exp 3 ≤ Ns) (heta : etaP c Ns < 1) (hKb : 0 ≤ Kb)
    (hV : ∀ N : ℝ, Ns ≤ N → V lam N ≤ Kb * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3) :
    ∀ k : ℕ, ∀ Y : ℝ, Ns ≤ Y → Y ≤ X → Y < Ns * b ^ k →
      (E ⌊Y⌋₊ : ℝ) ≤ Kb / (c ^ 2 * (1 - etaP c Ns) ^ 2 * Cert.m_b b lam) * Real.log X ^ 3 *
        Real.sqrt Y / (1 - 1 / Real.sqrt b) + Ns / 2 := by
  have hNs0 : 0 < Ns := lt_of_lt_of_le (Real.exp_pos 3) hNs
  have hb0 : 0 < b := by linarith
  have hsb : 1 < Real.sqrt b := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hb
  have hβ : 0 < 1 - 1 / Real.sqrt b := by
    have : 1 / Real.sqrt b < 1 := by rw [div_lt_one (by linarith)]; exact hsb
    linarith
  have hmb := m_b_pos (lam := lam) hb
  have he : 0 < 1 - etaP c Ns := by linarith
  set F := c ^ 2 * (1 - etaP c Ns) ^ 2 * Cert.m_b b lam with hF
  have hF0 : 0 < F := by positivity
  have hENs : (E ⌊Ns⌋₊ : ℝ) ≤ Ns / 2 :=
    (E_le_half _).trans (div_le_div_of_nonneg_right (Nat.floor_le hNs0.le) (by norm_num))
  intro k
  induction k with
  | zero =>
    intro Y hY _ hYk
    simp at hYk; linarith
  | succ k ih =>
    intro Y hY hYX hYk
    have hY0 : 0 < Y := lt_of_lt_of_le hNs0 hY
    have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by
      have : (1 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
      linarith)
    have hlogYX : Real.log Y ^ 3 ≤ Real.log X ^ 3 :=
      pow_le_pow_left₀ hlogY (Real.log_le_log hY0 hYX) 3
    have hQY : Kb / F * Real.sqrt Y * Real.log Y ^ 3 ≤ Kb / F * Real.log X ^ 3 * Real.sqrt Y := by
      have : 0 ≤ Kb / F * Real.sqrt Y := by positivity
      nlinarith
    have hQ0 : 0 ≤ Kb / F * Real.log X ^ 3 * Real.sqrt Y := by
      have : 0 ≤ Real.log X ^ 3 := le_trans (pow_nonneg hlogY 3) hlogYX
      positivity
    by_cases hcase : Y < Ns * b
    · -- truncated last block (N_*, Y]
      have hbl := block_bound hb hlam hc hcC hNs heta le_rfl
        (by rw [div_le_iff₀ hb0]; linarith) hY (hV Y hY)
      have hdiv : Kb / F * Real.log X ^ 3 * Real.sqrt Y ≤
          Kb / F * Real.log X ^ 3 * Real.sqrt Y / (1 - 1 / Real.sqrt b) := by
        rw [le_div_iff₀ hβ]
        have : 0 ≤ 1 / Real.sqrt b := by positivity
        nlinarith
      linarith
    · -- block (Y/b, Y] and the induction hypothesis at Y/b
      push Not at hcase
      have hYb : Ns ≤ Y / b := by rw [le_div_iff₀ hb0]; linarith
      have hYbX : Y / b ≤ X := le_trans (div_le_self hY0.le hb.le) hYX
      have hYbk : Y / b < Ns * b ^ k := by
        rw [div_lt_iff₀ hb0, mul_assoc, ← pow_succ]; exact hYk
      have hbl := block_bound hb hlam hc hcC hNs heta hYb le_rfl hY (hV Y hY)
      have hih := ih (Y / b) hYb hYbX hYbk
      have hsq : Real.sqrt (Y / b) = Real.sqrt Y * (1 / Real.sqrt b) := by
        rw [Real.sqrt_div' _ hb0.le]; ring
      rw [hsq] at hih
      have key : Kb / F * Real.log X ^ 3 * Real.sqrt Y +
          Kb / F * Real.log X ^ 3 * (Real.sqrt Y * (1 / Real.sqrt b)) / (1 - 1 / Real.sqrt b) =
          Kb / F * Real.log X ^ 3 * Real.sqrt Y / (1 - 1 / Real.sqrt b) := by
        field_simp; ring
      linarith

/-- The constant `𝒦 = F1(b) · (1/c²) · (1−η_*)^{−2} · (1/m_b(λ)) · K̄` of P7(c) (`lemmas_4b`; with
`c` in place of `C₂`; `F1(b) = 1/(1 − b^{−1/2})`). -/
noncomputable def calK (b lam c Ns Kb : ℝ) : ℝ :=
  Cert.F1 b * (1 / c ^ 2) * (1 / (1 - etaP c Ns) ^ 2) * (1 / Cert.m_b b lam) * Kb

/-- **Lemma P7(c)** (lemmas_4b): if `V(N) ≤ K̄ N^{5/2}(log N)³` for every real `N ≥ N_*`, then for
every real `X ≥ N_*`: `E(X) ≤ 𝒦 X^{1/2}(log X)³ + N_*/2` (here `E(X) = E(⌊X⌋)`). -/
theorem P7_c {b lam c Ns Kb : ℝ} (hb : 1 < b) (hlam : 0 < lam) (hc : 0 < c) (hcC : c ≤ C2)
    (hNs : Real.exp 3 ≤ Ns) (heta : etaP c Ns < 1) (hKb : 0 ≤ Kb)
    (hV : ∀ N : ℝ, Ns ≤ N → V lam N ≤ Kb * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3)
    {X : ℝ} (hX : Ns ≤ X) :
    (E ⌊X⌋₊ : ℝ) ≤ calK b lam c Ns Kb * Real.sqrt X * Real.log X ^ 3 + Ns / 2 := by
  have hNs0 : 0 < Ns := lt_of_lt_of_le (Real.exp_pos 3) hNs
  have hb0 : 0 < b := by linarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (X / Ns) hb
  have hXk : X < Ns * b ^ k := by
    rw [div_lt_iff₀ hNs0] at hk; linarith
  have h := blocks_induction hb hlam hc hcC hNs heta hKb hV (X := X) k X hX le_rfl hXk
  have hsb : 1 < Real.sqrt b := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hb
  have hβ : 0 < 1 - 1 / Real.sqrt b := by
    have : 1 / Real.sqrt b < 1 := by rw [div_lt_one (by linarith)]; exact hsb
    linarith
  have hmb := m_b_pos (lam := lam) hb
  have he : 0 < 1 - etaP c Ns := by linarith
  have hK : calK b lam c Ns Kb * Real.sqrt X * Real.log X ^ 3 =
      Kb / (c ^ 2 * (1 - etaP c Ns) ^ 2 * Cert.m_b b lam) * Real.log X ^ 3 * Real.sqrt X /
        (1 - 1 / Real.sqrt b) := by
    unfold calK Cert.F1
    rw [Cert.rpow_neg_half hb0.le]
    field_simp
  rw [hK]; exact h

/-- **Lemma P7(d)** (lemmas_4b): under the hypothesis of (c), for `X ≥ X₀ ≥ N_*` (`X₀ > 1`):
`E(X) ≤ (𝒦 + N_*/(2X₀^{1/2}(log X₀)³)) X^{1/2}(log X)³`. -/
theorem P7_d {b lam c Ns Kb X0 : ℝ} (hb : 1 < b) (hlam : 0 < lam) (hc : 0 < c) (hcC : c ≤ C2)
    (hNs : Real.exp 3 ≤ Ns) (heta : etaP c Ns < 1) (hKb : 0 ≤ Kb)
    (hV : ∀ N : ℝ, Ns ≤ N → V lam N ≤ Kb * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3)
    (hX0 : Ns ≤ X0) {X : ℝ} (hX : X0 ≤ X) :
    (E ⌊X⌋₊ : ℝ) ≤ (calK b lam c Ns Kb + Ns / (2 * Real.sqrt X0 * Real.log X0 ^ 3)) *
      Real.sqrt X * Real.log X ^ 3 := by
  have hNs0 : 0 < Ns := lt_of_lt_of_le (Real.exp_pos 3) hNs
  have he3 : (1 : ℝ) < Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hX01 : 1 < X0 := by linarith
  have hc := P7_c hb hlam hc hcC hNs heta hKb hV (hX0.trans hX)
  have hl0 : 0 < Real.log X0 := Real.log_pos hX01
  have hs0 : 0 < Real.sqrt X0 := Real.sqrt_pos.2 (by linarith)
  have hmono : Real.sqrt X0 * Real.log X0 ^ 3 ≤ Real.sqrt X * Real.log X ^ 3 :=
    mul_le_mul (Real.sqrt_le_sqrt hX) (pow_le_pow_left₀ hl0.le (Real.log_le_log (by linarith) hX) 3)
      (by positivity) (Real.sqrt_nonneg _)
  have hN : Ns / 2 ≤ Ns / (2 * Real.sqrt X0 * Real.log X0 ^ 3) * (Real.sqrt X * Real.log X ^ 3) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

/-! ## Theorem A from Proposition K̄* -/

/-- **Proposition K̄\* — analytic statement** (`lemmas_4c_part3.md` §9.1, Rev. 3): under GRH and the
named hypotheses D1 (in the form `D1_used`, definitions.md Sürüm 1.4: upper half for every `ℓ`, lower half for
`ℓ > 1.567`; implied by [BMOR, Thm 1.1] via `Goldbach.D1_BMOR_imp_D1_used`) and D2 [BW, Thm 1.1], for every real `N ≥ N_* = 64670000000000`,
`V(N) ≤ K⁺_* N^{5/2} (log N)³`, with `V` for `λ = 667/1250` and
`K⁺_* = (𝔰^♯(N_*)√𝔦^♯(N_*) + 𝔧^♯(N_*) + 𝔟^♯(N_*))² = Cert.Sharp.Kp Cert.Estar.Ifin`.
Parameters: `κ = 3773/10000` (`Cert.Sharp.kap`, definitions.md Sürüm 1.3) and `a₀ = a₀'` of the (i+) form of
Lemma U (`code/notes/S1_iplus_lemma.md`, definitions.md Sürüm 1.5/1.5a; `Cert.Estar.Ifin.a0 = Cert.Sharp.a0Val`,
`Cert/Compose.lean`, bounded via `Cert/BoxLemmaU.lean`); `a₁` is the Lemma U (Rev. 1) value at this `κ`. Hence
`K⁺_* = Kp Ifin` is the (i+) value (`Cert.Sharp.enc_Kp_I`).
Sürüm 1.3 (geçersiz, Sürüm 1.5): `a₀ = a₀♮` of Lemma U♮ (`lemmas_4c_part4.md` §4: Lemma U (Rev. 1) with the sharp
zero-sum majorant A6♮, i.e. Lemma E and Lemma K), `K⁺_* ≈ 0.0866` (`Cert.Sharp.enc_Kp`).
Sürüm 1.1 (geçersiz, Sürüm 1.3): `κ = 937/2000`, `a₀` of Lemma U (Rev. 1).
`K⁺_*` is evaluated with the `P = 10⁴` majorants `Cert.c8bP`, `Cert.chalfP`, `Cert.cTP`, `Cert.cgP` in
place of `c_{8b}, c_{1/2}, c_T, c_g`; this form follows from §9.1 together with Lemma `lem:A4`(e)
(in Lean: `c8b_le_c8bP`, `chalf_le_chalfP`, `cT_le_cTP`, `cg_le_cgP`, `Elementary/EulerMajorants.lean`).
Parameter conditions: (C1)–(C4), (C6), (C7) are proved in Lean (`Cert.Estar.propKstar_numeric_full`).
(C5) is proved in Lean for the majorant functions `NplusD1`, `NplusZeta` (`Cert.Box.G_D1`,
`Cert.Box.G_zeta`); that D1 (`D1_used`), D2 give `N ≤ N⁺` for these majorants (part 1 P3d) is proved in Lean
(`Goldbach.Analytic.zeroCountL_le_NplusD1`, `Goldbach.Analytic.zeroCountZeta_le_NplusZeta`,
`Analytic/ZeroMajorants.lean`).
**This statement is the hypothesis of `theoremA_used_of_propKstar` (and `theoremA_of_propKstar`), and it is
proved in Lean: `Goldbach.Analytic.LowOrder.propKstar_analytic_holds : PropKstar_analytic`
(`Analytic/Montage.lean`, from `lem:sharpmaj` (2)–(4) and `lem:P4c`); hence
`theoremA_used_holds : TheoremA_used` has only the hypotheses `GRHHyp`, `D1_used`, `D2_BW`.** -/
def PropKstar_analytic : Prop :=
  GRHHyp → D1_used → D2_BW →
    ∀ N : ℝ, Cert.Sharp.Nst ≤ N →
      V (667 / 1250) N ≤ Cert.Sharp.Kp Cert.Estar.Ifin * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3

/-- The P4c form with the ♯-majorants at `N` (`lemmas_4c_part2.md` P4c, `lemmas_4c_part3.md` §9.1):
`V(N) ≤ (𝔰^♯√𝔦^♯ + 𝔧^♯ + 𝔟^♯)²(N) · N^{5/2}(log N)³` for every `N ≥ N_*`. -/
def PropKstar_sharp : Prop :=
  GRHHyp → D1_used → D2_BW →
    ∀ N : ℝ, Cert.Sharp.Nst ≤ N →
      V (667 / 1250) N ≤ Cert.Estar.KN Cert.Estar.Ifin N * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3

/-- The ♯ form implies the analytic statement: (X6) monotonicity `K(N) ≤ K⁺_*` for `N ≥ N_*`
(`Cert.Estar.KN_le`, step 2c). -/
theorem propKstar_of_sharp : PropKstar_sharp → PropKstar_analytic := by
  intro h hG h1 h2 N hN
  have hV := h hG h1 h2 N hN
  have hK := Cert.Estar.KN_le hN
  have hN0 : 0 < N := lt_of_lt_of_le (by unfold Cert.Sharp.Nst; norm_num) hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (le_trans (by unfold Cert.Sharp.Nst; norm_num) hN)
  have hp : 0 ≤ N ^ ((5 : ℝ) / 2) * Real.log N ^ 3 := by positivity
  calc V (667 / 1250) N ≤ Cert.Estar.KN Cert.Estar.Ifin N * N ^ ((5 : ℝ) / 2) * Real.log N ^ 3 := hV
    _ = Cert.Estar.KN Cert.Estar.Ifin N * (N ^ ((5 : ℝ) / 2) * Real.log N ^ 3) := by ring
    _ ≤ Cert.Sharp.Kp Cert.Estar.Ifin * (N ^ ((5 : ℝ) / 2) * Real.log N ^ 3) :=
        mul_le_mul_of_nonneg_right hK hp
    _ = _ := by ring

/-- `η_*` of `SharpDefs.lean` is `etaP (C2mP 10000) N_*`. -/
theorem sharp_eta_eq : Cert.Sharp.eta = etaP (Cert.C2mP 10000) Cert.Sharp.Nst := by
  unfold Cert.Sharp.eta etaP; rw [sharp_gP6_eq]

/-- The constant of Theorem A, as composed in `Cert` (`C_formula`), is `𝒦 + N-term` of P7(d). -/
theorem C_formula_eq :
    Cert.C_formula (Cert.F1 (207 / 50)) Cert.Sharp.F2 Cert.Sharp.eta
        (1 / Cert.m_b (207 / 50) (667 / 1250)) (Cert.Sharp.Kp Cert.Estar.Ifin) Cert.Sharp.Nterm =
      calK (207 / 50) (667 / 1250) (Cert.C2mP 10000) Cert.Sharp.Nst (Cert.Sharp.Kp Cert.Estar.Ifin) +
        Cert.Sharp.Nst / (2 * Real.sqrt Cert.Sharp.X0 * Real.log Cert.Sharp.X0 ^ 3) := by
  unfold Cert.C_formula calK Cert.Sharp.F2 Cert.Sharp.Nterm
  rw [sharp_eta_eq]

/-- **Theorem A (main formal statement) from Proposition K̄\*** (fully proved, no `sorry`; definitions.md
Sürüm 1.4a): the analytic statement of Proposition K̄* (`PropKstar_analytic`) implies `TheoremA_used`: under
GRH, `D1_used`, D2, for every integer `X ≥ 4·10^18`, `E(X) ≤ (311/100)·√X·(log X)³` (definitions.md Sürüm 1.5).
`D1_BMOR` is not used. Ingredients: P7(a)–(d) (this file), P5(b), P5(c) at `P = 10^4` (`C2m_le_C2`), P6(c), and the
numerical package `Cert.Estar.propKstar_numeric_full` ((C4): `N_* ≥ e³`, `η_* < 1`; (C7); boxed
`C_formula ≤ C_A = 311/100`). Sürüm 1.3 (geçersiz, Sürüm 1.5): the same proof with `22/5`. Sürüm 1.1 (geçersiz,
Sürüm 1.3): the same proof with `513/100`. -/
theorem theoremA_used_of_propKstar : PropKstar_analytic → TheoremA_used := by
  intro hK hG hD1 hD2 X hX
  obtain ⟨⟨⟨_, _, _, _, hC4a, hC4b, hC7⟩, _, _, _, _, hCle⟩, _, _, _⟩ :=
    Cert.Estar.propKstar_numeric_full
  have hNs : Real.exp 3 ≤ Cert.Sharp.Nst := by rw [exp3_eq]; exact hC4a
  have heta : etaP (Cert.C2mP 10000) Cert.Sharp.Nst < 1 := by rw [← sharp_eta_eq]; exact hC4b
  have hKb : 0 ≤ Cert.Sharp.Kp Cert.Estar.Ifin := by unfold Cert.Sharp.Kp; positivity
  have hXr : Cert.Sharp.X0 ≤ (X : ℝ) := by
    unfold Cert.Sharp.X0
    have : ((4 * 10 ^ 18 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    simpa using this
  have h := P7_d (b := 207 / 50) (lam := 667 / 1250) (by norm_num) (by norm_num) C2mP_10000_pos
    C2m_le_C2 hNs heta hKb (hK hG hD1 hD2) hC7 hXr
  rw [Nat.floor_natCast, ← C_formula_eq] at h
  have hX1 : (1 : ℝ) ≤ X := le_trans (by unfold Cert.Sharp.X0; norm_num) hXr
  have hp : 0 ≤ Real.sqrt X * Real.log X ^ 3 :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.log_nonneg hX1) 3)
  have hCA : Cert.C_formula (Cert.F1 (207 / 50)) Cert.Sharp.F2 Cert.Sharp.eta
      (1 / Cert.m_b (207 / 50) (667 / 1250)) (Cert.Sharp.Kp Cert.Estar.Ifin) Cert.Sharp.Nterm ≤
      311 / 100 := by
    have := hCle; unfold Goldbach.C_A at this; exact this
  calc (E X : ℝ) ≤ Cert.C_formula (Cert.F1 (207 / 50)) Cert.Sharp.F2 Cert.Sharp.eta
        (1 / Cert.m_b (207 / 50) (667 / 1250)) (Cert.Sharp.Kp Cert.Estar.Ifin) Cert.Sharp.Nterm *
        Real.sqrt X * Real.log X ^ 3 := h
    _ = Cert.C_formula (Cert.F1 (207 / 50)) Cert.Sharp.F2 Cert.Sharp.eta
        (1 / Cert.m_b (207 / 50) (667 / 1250)) (Cert.Sharp.Kp Cert.Estar.Ifin) Cert.Sharp.Nterm *
        (Real.sqrt X * Real.log X ^ 3) := by ring
    _ ≤ 311 / 100 * (Real.sqrt X * Real.log X ^ 3) := mul_le_mul_of_nonneg_right hCA hp
    _ = 311 / 100 * Real.sqrt X * Real.log X ^ 3 := by ring


/-- **Corollary C (main formal statement) from Proposition K̄\*** (fully proved; definitions.md Sürüm 1.4a): with
the named hypothesis `BinaryGoldbachUpTo (4·10^18)` (only for `X < 4·10^18`), `E(X) ≤ 3.11 √X (log X)³` for every
`X ≥ 4`, under GRH, `D1_used`, D2 (Sürüm 1.5; Sürüm 1.3 (geçersiz, Sürüm 1.5): `4.4`; Sürüm 1.1 (geçersiz, Sürüm 1.3):
`5.13`). -/
theorem corollaryC_used_of_propKstar : PropKstar_analytic → CorollaryC_used :=
  fun h => corollaryC_used_of_theoremA_used (theoremA_used_of_propKstar h)

/-- **Theorem A, source-faithful form, from Proposition K̄\***: `PropKstar_analytic → TheoremA_final`, derived from
`theoremA_used_of_propKstar` by the bridge `D1_BMOR_imp_D1_used` (`theoremA_final_of_used`). The hypothesis
`D1_BMOR` of `TheoremA_final` enters only through this bridge (definitions.md Sürüm 1.4, 1.4a). -/
theorem theoremA_of_propKstar : PropKstar_analytic → TheoremA_final :=
  fun h => theoremA_final_of_used (theoremA_used_of_propKstar h)

/-- **Corollary C, source-faithful form, from Proposition K̄\***: `PropKstar_analytic → CorollaryC_final`, derived
from `corollaryC_used_of_propKstar` by `corollaryC_final_of_used` (Sürüm 1.4a; before: via
`corollaryC_of_theoremA`). -/
theorem corollaryC_of_propKstar : PropKstar_analytic → CorollaryC_final :=
  fun h => corollaryC_final_of_used (corollaryC_used_of_propKstar h)

end Goldbach.Elementary
