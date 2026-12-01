/-
Faz 5 M7b4. Paper §8, Lemma `lem:P4b`(4) and the fourth inequality of Lemma `lem:sharpmaj`, `Bmaj`.

* `norm_Tcal_le_cert_nohyp`: kept name for `norm_Tcal_le_cert`, which since faz5_M8pre has no hypothesis
  `ϖ(n) ≥ 0` (`varpi_nonneg`, `ϖ(n) ≥ 0` for every `N`, `n`, moved to `VarP4bTcal.lean`).
* `B1plus`, `B2plus`: the paper's `B₁⁺`, `B₂⁺` (with the true Euler products `c_T`, `c_g`):
  `B₁⁺ = 4c_T²c_g/Q² (λN)³ [e^{−2}ℓ_m³ + (15/8)ℓ_m²(ℓ_m + 3)]`, `ℓ_m = 1 + log(λN)`;
  `B₂⁺ = 2c_T²c_g Q⁴/π⁵ [14ℓ₂³ + 12ℓ₂² + 24ℓ₂ + 24]`, `ℓ₂ = 1 + log n₂`, `n₂ = 2Q²/π`.
* `P4b4` (**Lemma `lem:P4b`(4)**): `λN ≥ 1`, `Q ≥ 2` ⇒ `√B ≤ √B₁⁺ + √B₂⁺`. Proof as in the paper: Lemma `lem:P4b`(2) and
  Minkowski in `ℓ²(n ≥ 1)`; Lemma `lem:P4b`(3) and A5(4) with `T = λN` for the first sum; Lemma `lem:P4b`(3), A5(3) for `n ≤ n₂`
  and A5(2) for `n > n₂` for the second. (The paper applies A5(2) with `x = n₂/2` to `n ≥ n₂`; here it is applied
  with `x = n₂` to `n > n₂`, which gives `2c_gP₃(ℓ₂)/n₂ ≤ 4c_gP₃(ℓ₂)/n₂`; the statement and constants are the paper's.)
* `B1plus_le_B1N`, `B2plus_le_B2N` (`N ≥ N_*`): `B₁⁺ ≤ B₁^♯(N)`, `B₂⁺ ≤ B₂^♯(N)` (Lemma `lem:sharpmaj` proof: `c_T²c_g ≤ cTg`,
  `κ₋√N < Q ≤ κ√N`, `ℓ_m = flm(log N)`, `ℓ₂ ≤ ℓ_𝗇^♯ = fln(log N)`).
* `Bmaj_holds : Bmaj` (`√B ≤ 𝔟^♯(N) N^{5/4} L^{3/2}`). No hypothesis on zeros.
-/
import Goldbach.Analytic.VarP4bTcal
import Goldbach.Analytic.VarAssembly
import Goldbach.Elementary.RhoMomentsAbel

open Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic Goldbach.Elementary

/-! ## `lem:P4b`(3), second inequality, certified constant -/

/-- **`lem:P4b`(3), second inequality, certified constant, without hypothesis**: kept under this name; since
faz5_M8pre `norm_Tcal_le_cert` itself has no `ϖ ≥ 0` hypothesis (`varpi_nonneg` is in `VarP4bTcal.lean`). -/
theorem norm_Tcal_le_cert_nohyp {N : ℝ} (hN : 0 < lam * N) (hQ : 1 ≤ Qn N) {n : ℕ} (hn : 1 ≤ n) :
    ‖Tcal N n‖ ≤ Cert.cTP 10000 * (Qn N : ℝ) / Real.pi ^ 2 * rho n * varpi N n :=
  norm_Tcal_le_cert hN hQ hn

/-! ## `B₁⁺`, `B₂⁺` -/

/-- `B₁⁺ = 4c_T²c_g/Q² (λN)³ [e^{−2}ℓ_m³ + (15/8)ℓ_m²(ℓ_m + 3)]`, `ℓ_m = 1 + log(λN)`. -/
def B1plus (N : ℝ) : ℝ :=
  4 * cT ^ 2 * cg / (Qn N : ℝ) ^ 2 * (lam * N) ^ 3 *
    (Real.exp (-2) * (1 + Real.log (lam * N)) ^ 3 +
      15 / 8 * (1 + Real.log (lam * N)) ^ 2 * (1 + Real.log (lam * N) + 3))

/-- `B₂⁺ = 2c_T²c_g Q⁴/π⁵ [14ℓ₂³ + 12ℓ₂² + 24ℓ₂ + 24]`, `ℓ₂ = 1 + log n₂`. -/
def B2plus (N : ℝ) : ℝ :=
  2 * cT ^ 2 * cg * (Qn N : ℝ) ^ 4 / Real.pi ^ 5 *
    (14 * (1 + Real.log (n2 N)) ^ 3 + 12 * (1 + Real.log (n2 N)) ^ 2 + 24 * (1 + Real.log (n2 N)) + 24)

/-- `(e^{−nν})² = e^{−2n/(λN)}`. -/
lemma exp_nu_sq (N : ℝ) (n : ℕ) :
    Real.exp (-((n : ℝ) * nu N)) ^ 2 = Real.exp (-2 * n / (lam * N)) := by
  rw [sq, ← Real.exp_add]
  congr 1
  unfold nu
  field_simp
  ring

/-- `n₂ ≥ 1` for `Q ≥ 2` (indeed `n₂ ≥ 8/π > 2`). -/
lemma one_le_n2 {N : ℝ} (hQ : 2 ≤ Qn N) : 1 ≤ n2 N := by
  have hQ' : (2 : ℝ) ≤ Qn N := by exact_mod_cast hQ
  have hpi := Real.pi_lt_four
  have hpi0 := Real.pi_pos
  unfold n2
  rw [le_div_iff₀ hpi0]
  nlinarith

/-! ## Lemma `lem:P4b`(4) -/

/-- The first sum of Lemma `lem:P4b`(4): `Σ_{n≥1} n²r^{2n}𝔗_Q(n)² ≤ B₁⁺` (`λN ≥ 1`, `Q ≥ 1`). -/
lemma sum_u_sq_le {N : ℝ} (hT : 1 ≤ lam * N) (hQ : 1 ≤ Qn N) :
    let u : ℕ → ℝ := fun n => if 1 ≤ n then (n : ℝ) * Real.exp (-((n : ℝ) * nu N)) * |TQtail N n| else 0
    (Summable fun n => u n ^ 2) ∧ ∑' n, u n ^ 2 ≤ B1plus N := by
  intro u
  have hN : 0 < lam * N := by linarith
  have hQ0 : (0 : ℝ) < Qn N := by exact_mod_cast hQ
  have hcT := one_le_cT
  set c : ℝ := 2 * cT / (Qn N : ℝ) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨hs, hle⟩ := A5_4_tsum hT
  have hpt : ∀ n, u n ^ 2 ≤ c ^ 2 * (rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / (lam * N))) := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [u, if_pos hn]
      have hT := abs_TQtail_le N hQ hn
      have hr0 : 0 ≤ (n : ℝ) * Real.exp (-((n : ℝ) * nu N)) := by positivity
      have h1 : (n : ℝ) * Real.exp (-((n : ℝ) * nu N)) * |TQtail N n| ≤
          (n : ℝ) * Real.exp (-((n : ℝ) * nu N)) * (c * rho n) := by
        refine mul_le_mul_of_nonneg_left ?_ hr0
        rw [hc]; linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      refine h2.trans (le_of_eq ?_)
      rw [← exp_nu_sq N n]
      ring
    · simp only [u, if_neg hn]
      have := rho_nonneg' n
      rw [sq, zero_mul]; positivity
  have hsu : Summable fun n => u n ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hpt (hs.mul_left _)
  refine ⟨hsu, ?_⟩
  calc ∑' n, u n ^ 2 ≤ ∑' n : ℕ, c ^ 2 * (rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / (lam * N))) :=
        hsu.tsum_le_tsum hpt (hs.mul_left _)
    _ = c ^ 2 * ∑' n : ℕ, rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / (lam * N)) := tsum_mul_left
    _ ≤ c ^ 2 * (cg * (lam * N) ^ 3 * (Real.exp (-2) * (1 + Real.log (lam * N)) ^ 3 +
          15 / 8 * (1 + Real.log (lam * N)) ^ 2 * (1 + Real.log (lam * N) + 3))) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg c)
    _ = B1plus N := by unfold B1plus; rw [hc]; field_simp; ring

/-- The second sum of Lemma `lem:P4b`(4): `Σ_{n≥1} 𝒯(n)² ≤ B₂⁺` (`λN > 0`, `Q ≥ 2`). -/
lemma sum_v_sq_le {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    let v : ℕ → ℝ := fun n => if 1 ≤ n then ‖Tcal N n‖ else 0
    (Summable fun n => v n ^ 2) ∧ ∑' n, v n ^ 2 ≤ B2plus N := by
  intro v
  have hQ1 : 1 ≤ Qn N := by omega
  have hpi := Real.pi_pos
  have hcT := one_le_cT
  have hcg := one_le_cg
  have hn21 := one_le_n2 hQ
  set x : ℝ := n2 N with hx
  have hx0 : 0 < x := by linarith
  set c : ℝ := cT * (Qn N : ℝ) / Real.pi ^ 2 with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set a : ℕ → ℝ := fun n => if n ∈ Icc 1 ⌊x⌋₊ then rho n ^ 2 * (2 + Real.log (x / n)) ^ 2 else 0 with ha
  set b : ℕ → ℝ := fun n => if x < (n : ℝ) then rho n ^ 2 / (n : ℝ) ^ 2 else 0 with hb
  have ha0 : ∀ n, 0 ≤ a n := fun n => by simp only [a]; split_ifs <;> positivity
  have hb0 : ∀ n, 0 ≤ b n := fun n => by simp only [b]; split_ifs <;> positivity
  -- `a` has finite support
  have haS : HasSum a (∑ n ∈ Icc 1 ⌊x⌋₊, rho n ^ 2 * (2 + Real.log (x / n)) ^ 2) := by
    have h : HasSum a (∑ n ∈ Icc 1 ⌊x⌋₊, a n) :=
      hasSum_sum_of_ne_finset_zero (fun n hn => by simp only [a]; exact if_neg hn)
    have he : ∑ n ∈ Icc 1 ⌊x⌋₊, a n = ∑ n ∈ Icc 1 ⌊x⌋₊, rho n ^ 2 * (2 + Real.log (x / n)) ^ 2 :=
      Finset.sum_congr rfl fun n hn => by simp only [a]; exact if_pos hn
    rw [← he]; exact h
  obtain ⟨hbs, hble⟩ := A5_2_tsum hn21
  have hpt : ∀ n, v n ^ 2 ≤ c ^ 2 * (a n + x ^ 2 * b n) := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [v, if_pos hn]
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hT := norm_Tcal_le hN hQ1 hn
      have hvp := varpi_nonneg N n
      have hr := rho_nonneg' n
      have h1 : ‖Tcal N n‖ ^ 2 ≤ c ^ 2 * (rho n ^ 2 * varpi N n ^ 2) := by
        have h2 := pow_le_pow_left₀ (norm_nonneg _) hT 2
        refine h2.trans (le_of_eq ?_)
        rw [hc]; ring
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg c))
      by_cases hnx : (n : ℝ) ≤ x
      · have hmem : n ∈ Icc 1 ⌊x⌋₊ := Finset.mem_Icc.2 ⟨hn, Nat.le_floor hnx⟩
        have hbn : b n = 0 := by simp only [b]; rw [if_neg (not_lt.2 hnx)]
        have han : a n = rho n ^ 2 * (2 + Real.log (x / n)) ^ 2 := by simp only [a]; rw [if_pos hmem]
        rw [hbn, han, mul_zero, add_zero]
        have hvle : varpi N n ≤ 2 + Real.log (x / n) := by
          unfold varpi
          rw [← hx]
          split_ifs with hlt
          · exact le_rfl
          · have heq : (n : ℝ) = x := le_antisymm hnx (not_lt.1 hlt)
            rw [heq, div_self hx0.ne', Real.log_one]; norm_num
        have := pow_le_pow_left₀ hvp hvle 2
        exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
      · have hxn : x < (n : ℝ) := not_le.1 hnx
        have hnmem : n ∉ Icc 1 ⌊x⌋₊ := by
          intro hm
          have := (Finset.mem_Icc.1 hm).2
          have h3 : (n : ℝ) ≤ x := (Nat.cast_le.2 this).trans (Nat.floor_le hx0.le)
          linarith
        have hbn : b n = rho n ^ 2 / (n : ℝ) ^ 2 := by simp only [b]; rw [if_pos hxn]
        have han : a n = 0 := by simp only [a]; rw [if_neg hnmem]
        have hvn : varpi N n = x / n := by
          unfold varpi; rw [← hx, if_neg (not_lt.2 hxn.le)]
        rw [hbn, han, zero_add, hvn]
        apply le_of_eq
        field_simp
    · simp only [v, if_neg hn]
      rw [sq, zero_mul]
      exact mul_nonneg (sq_nonneg c) (add_nonneg (ha0 n) (mul_nonneg (sq_nonneg x) (hb0 n)))
  have hsab : Summable fun n => c ^ 2 * (a n + x ^ 2 * b n) :=
    (haS.summable.add (hbs.mul_left (x ^ 2))).mul_left _
  have hsv : Summable fun n => v n ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hpt hsab
  refine ⟨hsv, ?_⟩
  set ℓ : ℝ := 1 + Real.log x with hℓ
  have hℓ0 : 0 ≤ ℓ := by have := Real.log_nonneg hn21; rw [hℓ]; linarith
  have hP3 : 0 ≤ P3poly ℓ := by unfold P3poly; positivity
  have hA3 := A5_3 hn21
  have hsuma : ∑' n, a n ≤ 10 * cg * x * ℓ ^ 3 := by rw [haS.tsum_eq]; exact hA3
  have hsumb : ∑' n, b n ≤ 2 * cg * P3poly ℓ / x := hble
  calc ∑' n, v n ^ 2 ≤ ∑' n, c ^ 2 * (a n + x ^ 2 * b n) := hsv.tsum_le_tsum hpt hsab
    _ = c ^ 2 * ((∑' n, a n) + x ^ 2 * ∑' n, b n) := by
        rw [tsum_mul_left, haS.summable.tsum_add (hbs.mul_left _), tsum_mul_left]
    _ ≤ c ^ 2 * (10 * cg * x * ℓ ^ 3 + x ^ 2 * (2 * cg * P3poly ℓ / x)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hsuma ?_) (sq_nonneg c)
        exact mul_le_mul_of_nonneg_left hsumb (sq_nonneg x)
    _ = c ^ 2 * (10 * cg * x * ℓ ^ 3 + x * (2 * cg * P3poly ℓ)) := by field_simp
    _ ≤ c ^ 2 * (10 * cg * x * ℓ ^ 3 + x * (4 * cg * P3poly ℓ)) := by
        have h := mul_nonneg (mul_nonneg (sq_nonneg c) hx0.le) (mul_nonneg (by linarith : (0 : ℝ) ≤ cg) hP3)
        nlinarith [h]
    _ = B2plus N := by
        unfold B2plus P3poly
        rw [← hx, ← hℓ, hc, hx]
        unfold n2
        field_simp
        ring

/-- **Lemma `lem:P4b`(4)**: `√B ≤ √B₁⁺ + √B₂⁺` (`λN ≥ 1`, `Q ≥ 2`). -/
theorem P4b4 {N : ℝ} (hT : 1 ≤ lam * N) (hQ : 2 ≤ Qn N) : √(Bvar N) ≤ √(B1plus N) + √(B2plus N) := by
  have hN : 0 < lam * N := by linarith
  have hN0 : 0 < N := by
    have := lam_pos
    by_contra h
    push_neg at h
    nlinarith
  have hQ1 : 1 ≤ Qn N := by omega
  set u : ℕ → ℝ := fun n => if 1 ≤ n then (n : ℝ) * Real.exp (-((n : ℝ) * nu N)) * |TQtail N n| else 0 with hu
  set v : ℕ → ℝ := fun n => if 1 ≤ n then ‖Tcal N n‖ else 0 with hv
  obtain ⟨hsu, hu1⟩ := sum_u_sq_le hT hQ1
  obtain ⟨hsv, hv1⟩ := sum_v_sq_le hN hQ
  have hu0 : ∀ n, 0 ≤ u n := fun n => by simp only [u]; split_ifs <;> positivity
  have hv0 : ∀ n, 0 ≤ v n := fun n => by simp only [v]; split_ifs <;> positivity
  obtain ⟨huv, hmk⟩ := sqrt_tsum_add_sq_le hu0 hv0 hsu hsv
  have hpt : ∀ n, Bterm N n ≤ (u n + v n) ^ 2 := by
    intro n
    by_cases hn : 1 ≤ n
    · simp only [Bterm, u, v, if_pos hn]
      rw [P4b2 hN hQ hn]
      have h1 : ‖-(((n * Real.exp (-((n : ℝ) * nu N)) * TQtail N n : ℝ)) : ℂ) - Tcal N n‖ ≤
          (n : ℝ) * Real.exp (-((n : ℝ) * nu N)) * |TQtail N n| + ‖Tcal N n‖ := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · simp only [Bterm, if_neg hn]; positivity
  have hB : Bvar N ≤ ∑' n, (u n + v n) ^ 2 := (Bterm_summable hN hN0 hQ).tsum_le_tsum hpt huv
  calc √(Bvar N) ≤ √(∑' n, (u n + v n) ^ 2) := Real.sqrt_le_sqrt hB
    _ ≤ √(∑' n, u n ^ 2) + √(∑' n, v n ^ 2) := hmk
    _ ≤ √(B1plus N) + √(B2plus N) := add_le_add (Real.sqrt_le_sqrt hu1) (Real.sqrt_le_sqrt hv1)

/-! ## `B₁⁺ ≤ B₁^♯`, `B₂⁺ ≤ B₂^♯`, `Bmaj` -/

/-- `c_T² c_g ≤ cTg = cTP(10⁴)² cgP(10⁴)`. -/
lemma cT_sq_cg_le_cTg : cT ^ 2 * cg ≤ cTg := by
  have h1 := cT_le_cert
  have h2 := cg_le_cert
  have h3 := one_le_cT
  have h4 := one_le_cg
  unfold cTg
  exact mul_le_mul (pow_le_pow_left₀ (by linarith) h1 2) h2 (by linarith) (by positivity)

/-- **Lemma `lem:sharpmaj`, `B₁⁺ ≤ B₁^♯(N)`** (`N ≥ N_*`). -/
theorem B1plus_le_B1N {N : ℝ} (hN : Nst ≤ N) : B1plus N ≤ Goldbach.Cert.Estar.B1N N := by
  have hN0 := N_pos hN
  have hT := S1 hN
  have hlam := lam_pos
  have hkm := kapm_pos
  have hQl := S3_lower hN
  have hs : 0 ≤ √N := Real.sqrt_nonneg N
  have hsq : (√N) ^ 2 = N := Real.sq_sqrt hN0.le
  have hQ0 : 0 < (Qn N : ℝ) := lt_of_le_of_lt (by positivity) hQl
  have hQ2 : kapm ^ 2 * N ≤ (Qn N : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hQl.le 2
    rw [mul_pow, hsq] at this; exact this
  have hl : 1 + Real.log (lam * N) = Goldbach.Cert.Estar.flm (Real.log N) := by
    unfold Goldbach.Cert.Estar.flm Goldbach.Cert.Estar.fll
    rw [Real.log_mul hlam.ne' hN0.ne']; ring
  have hl0 : 0 ≤ 1 + Real.log (lam * N) := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ lam * N); linarith
  have hcTg := cT_sq_cg_le_cTg
  have hc0 : 0 ≤ cT ^ 2 * cg := by have := one_le_cg; positivity
  unfold B1plus Goldbach.Cert.Estar.B1N
  rw [hl] at hl0 ⊢
  set ℓ := Goldbach.Cert.Estar.flm (Real.log N)
  have hbr : 0 ≤ (lam * N) ^ 3 * (Real.exp (-2) * ℓ ^ 3 + 15 / 8 * ℓ ^ 2 * (ℓ + 3)) := by positivity
  have hfac : 4 * cT ^ 2 * cg / (Qn N : ℝ) ^ 2 ≤ 4 * cTg / (kapm ^ 2 * N) := by
    calc 4 * cT ^ 2 * cg / (Qn N : ℝ) ^ 2 = 4 * (cT ^ 2 * cg) / (Qn N : ℝ) ^ 2 := by ring
      _ ≤ 4 * cTg / (Qn N : ℝ) ^ 2 := by gcongr
      _ ≤ 4 * cTg / (kapm ^ 2 * N) := by
        have : 0 ≤ cTg := hc0.trans hcTg
        gcongr
  calc 4 * cT ^ 2 * cg / (Qn N : ℝ) ^ 2 * (lam * N) ^ 3 * (Real.exp (-2) * ℓ ^ 3 + 15 / 8 * ℓ ^ 2 * (ℓ + 3))
      = 4 * cT ^ 2 * cg / (Qn N : ℝ) ^ 2 * ((lam * N) ^ 3 * (Real.exp (-2) * ℓ ^ 3 + 15 / 8 * ℓ ^ 2 * (ℓ + 3))) := by
        ring
    _ ≤ 4 * cTg / (kapm ^ 2 * N) * ((lam * N) ^ 3 * (Real.exp (-2) * ℓ ^ 3 + 15 / 8 * ℓ ^ 2 * (ℓ + 3))) :=
        mul_le_mul_of_nonneg_right hfac hbr
    _ = _ := by ring

/-- **Lemma `lem:sharpmaj`, `B₂⁺ ≤ B₂^♯(N)`** (`N ≥ N_*`; `Q ≤ κ√N`, `ℓ₂ ≤ ℓ_𝗇^♯`). -/
theorem B2plus_le_B2N {N : ℝ} (hN : Nst ≤ N) : B2plus N ≤ Goldbach.Cert.Estar.B2N N := by
  have hN0 := N_pos hN
  have hpi := Real.pi_pos
  have hk := kap_pos
  have hQ := S2 hN
  have hQu := Q_le hN
  have hs : 0 ≤ √N := Real.sqrt_nonneg N
  have hsq : (√N) ^ 2 = N := Real.sq_sqrt hN0.le
  have hQ0 : (0 : ℝ) ≤ Qn N := Nat.cast_nonneg _
  have hQ4 : (Qn N : ℝ) ^ 4 ≤ kap ^ 4 * N ^ 2 := by
    have := pow_le_pow_left₀ hQ0 hQu 4
    calc (Qn N : ℝ) ^ 4 ≤ (kap * √N) ^ 4 := this
      _ = kap ^ 4 * ((√N) ^ 2) ^ 2 := by ring
      _ = kap ^ 4 * N ^ 2 := by rw [hsq]
  have hn21 := one_le_n2 hQ
  have hn2le : n2 N ≤ 2 * kap * kap / Real.pi * N := by
    unfold n2
    have hQ2 : (Qn N : ℝ) ^ 2 ≤ kap ^ 2 * N := by
      have := pow_le_pow_left₀ hQ0 hQu 2
      rw [mul_pow, hsq] at this; exact this
    rw [div_le_iff₀ hpi]
    have : 2 * kap * kap / Real.pi * N * Real.pi = 2 * (kap ^ 2 * N) := by field_simp
    rw [this]; linarith
  have hl : 1 + Real.log (n2 N) ≤ Goldbach.Cert.Estar.fln (Real.log N) := by
    unfold Goldbach.Cert.Estar.fln
    have h1 := Real.log_le_log (by linarith) hn2le
    rw [Real.log_mul (by positivity) hN0.ne'] at h1
    linarith
  have hl0 : 0 ≤ 1 + Real.log (n2 N) := by have := Real.log_nonneg hn21; linarith
  have hcTg := cT_sq_cg_le_cTg
  have hc0 : 0 ≤ cT ^ 2 * cg := by have := one_le_cg; positivity
  have hcTg0 : 0 ≤ cTg := hc0.trans hcTg
  unfold B2plus Goldbach.Cert.Estar.B2N
  set ℓ := 1 + Real.log (n2 N)
  set ℓ' := Goldbach.Cert.Estar.fln (Real.log N)
  have hpoly : 14 * ℓ ^ 3 + 12 * ℓ ^ 2 + 24 * ℓ + 24 ≤ 14 * ℓ' ^ 3 + 12 * ℓ' ^ 2 + 24 * ℓ' + 24 := by
    gcongr
  have hp0 : 0 ≤ 14 * ℓ ^ 3 + 12 * ℓ ^ 2 + 24 * ℓ + 24 := by positivity
  have hfac : 2 * cT ^ 2 * cg * (Qn N : ℝ) ^ 4 / Real.pi ^ 5 ≤ 2 * cTg * kap ^ 4 * N ^ 2 / Real.pi ^ 5 := by
    have : 2 * (cT ^ 2 * cg) * (Qn N : ℝ) ^ 4 ≤ 2 * cTg * (kap ^ 4 * N ^ 2) :=
      mul_le_mul (by linarith) hQ4 (by positivity) (by positivity)
    calc 2 * cT ^ 2 * cg * (Qn N : ℝ) ^ 4 / Real.pi ^ 5 = 2 * (cT ^ 2 * cg) * (Qn N : ℝ) ^ 4 / Real.pi ^ 5 := by
          ring
      _ ≤ 2 * cTg * (kap ^ 4 * N ^ 2) / Real.pi ^ 5 := by gcongr
      _ = 2 * cTg * kap ^ 4 * N ^ 2 / Real.pi ^ 5 := by ring
  exact mul_le_mul hfac hpoly hp0 (by positivity)

/-- `N^{5/4} L^{3/2} > 0` for `N > 1`. -/
lemma denN_pos {N : ℝ} (hN : 1 < N) : 0 < Goldbach.Cert.Estar.denN N := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hx : 0 < Goldbach.Cert.Estar.xq N := by
    unfold Goldbach.Cert.Estar.xq; exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  unfold Goldbach.Cert.Estar.denN
  have := Real.sqrt_pos.2 hL
  positivity

/-- **Lemma `lem:sharpmaj`, fourth inequality** (`Bmaj`, statement of `VarAssembly.lean` unchanged):
`√B ≤ 𝔟^♯(N) N^{5/4} L^{3/2}` for every `N ≥ N_*`. -/
theorem Bmaj_holds : Bmaj := by
  intro N hN
  have hT : 1 ≤ lam * N := by linarith [S1 hN]
  have h := P4b4 hT (S2 hN)
  have h1 := Real.sqrt_le_sqrt (B1plus_le_B1N hN)
  have h2 := Real.sqrt_le_sqrt (B2plus_le_B2N hN)
  have hN1 : 1 < N := lt_of_lt_of_le (by unfold Nst; norm_num) hN
  have hd := denN_pos hN1
  have he : Goldbach.Cert.Estar.bN N * Goldbach.Cert.Estar.denN N =
      √(Goldbach.Cert.Estar.B1N N) + √(Goldbach.Cert.Estar.B2N N) := by
    unfold Goldbach.Cert.Estar.bN
    field_simp
  rw [he]
  linarith

end

end Goldbach.Analytic.LowOrder
