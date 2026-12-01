/-
Faz 5 M7b3. Paper §8, Lemma `lem:P4b`(3), second inequality: `|𝒯(n)| ≤ (c_T Q/π²) ϱ(n) ϖ(n)`,
`n₂ = 2Q²/π`, `ϖ(n) = 2 + log(n₂/n)` for `n < n₂` and `ϖ(n) = n₂/n` for `n ≥ n₂`.

Proof as in the paper: `|T_q(n)| ≤ min(qQ/π², 2q²Q²/(π³n))` (Lemma `lem:P4b`(1)); `q = d·m` as in `VarP4bArith.lean`;
`M_d = πn/(2dQ)`; for `m ≤ M_d` the second entry and `A4(d)` (`A4d_sq`), for `M_d < m ≤ Q/d` the first entry and
`A4(d)` (`A4d_log`); case `n ≥ n₂`: only the second entry, `A4d_sq` with `M = Q/d`. No hypothesis.
-/
import Goldbach.Analytic.VarP4bArith

open Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic Goldbach.Elementary

/-- `n₂ = 2Q²/π`. -/
def n2 (N : ℝ) : ℝ := 2 * (Qn N : ℝ) ^ 2 / Real.pi

/-- `ϖ(n) = 2 + log(n₂/n)` for `n < n₂`, `n₂/n` for `n ≥ n₂`. -/
def varpi (N : ℝ) (n : ℕ) : ℝ := if (n : ℝ) < n2 N then 2 + Real.log (n2 N / n) else n2 N / n

/-- The weight `μ²(m)/φ(m)²`. -/
abbrev wMu (m : ℕ) : ℝ := ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2

lemma wMu_nonneg (m : ℕ) : 0 ≤ wMu m := by unfold wMu; positivity

/-- The inner sum for fixed `d = D ≥ 1`: `Σ_{m ≤ Q/D} μ²(m)/φ(m)² min(DmQ/π², 2D²m²Q²/(π³n)) ≤ c_T DQ/π² ϖ(n)`. -/
lemma inner_Tcal_le (N : ℝ) (hQ : 1 ≤ Qn N) {D : ℝ} (hD : 1 ≤ D) {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ (Finset.Icc 1 (Qn N)).filter (fun m : ℕ => D * m ≤ (Qn N : ℝ)),
        wMu m * min (D * m * (Qn N : ℝ) / Real.pi ^ 2) (2 * D ^ 2 * (m : ℝ) ^ 2 * (Qn N : ℝ) ^ 2 / (Real.pi ^ 3 * n)) ≤
      cT * D * (Qn N : ℝ) / Real.pi ^ 2 * varpi N n := by
  have hpi := Real.pi_pos
  set Qr : ℝ := (Qn N : ℝ) with hQr
  have hQ0 : (0 : ℝ) < Qr := by rw [hQr]; exact_mod_cast hQ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hD0 : 0 < D := by linarith
  set M : ℝ := Real.pi * n / (2 * D * Qr) with hM
  set z : ℝ := Qr / D with hz
  have hM0 : 0 < M := by rw [hM]; positivity
  have hz0 : 0 < z := by rw [hz]; positivity
  set S := (Finset.Icc 1 (Qn N)).filter (fun m : ℕ => D * m ≤ Qr)
  set bc : ℝ := 2 * D ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n) with hbc
  set ac : ℝ := D * Qr / Real.pi ^ 2 with hac
  have hbc0 : 0 < bc := by rw [hbc]; positivity
  have hac0 : 0 < ac := by rw [hac]; positivity
  have hb : ∀ m : ℕ, 2 * D ^ 2 * (m : ℝ) ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n) = bc * (m : ℝ) ^ 2 := fun m => by
    rw [hbc]; ring
  have ha : ∀ m : ℕ, D * m * Qr / Real.pi ^ 2 = ac * m := fun m => by rw [hac]; ring
  have hmz : ∀ m ∈ S, (m : ℝ) ≤ z := fun m hm => by
    have := (Finset.mem_filter.1 hm).2
    rw [hz, le_div_iff₀ hD0]; linarith
  have hT : (0 : ℝ) ≤ cT := le_trans zero_le_one one_le_cT
  -- the `A4d_sq` part: `Σ_{m ∈ S'} μ² m²/φ² ≤ c_T X` whenever every `m ∈ S'` has `1 ≤ m ≤ X`
  have hsq : ∀ (S' : Finset ℕ) (X : ℝ), 0 ≤ X → (∀ m ∈ S', 1 ≤ m ∧ (m : ℝ) ≤ X) →
      ∑ m ∈ S', wMu m * (bc * (m : ℝ) ^ 2) ≤ bc * (cT * X) := by
    intro S' X hX hS'
    have hsub : S' ⊆ Finset.Icc 1 ⌊X⌋₊ := fun m hm => by
      obtain ⟨h1, h2⟩ := hS' m hm
      exact Finset.mem_Icc.2 ⟨h1, Nat.le_floor h2⟩
    calc ∑ m ∈ S', wMu m * (bc * (m : ℝ) ^ 2)
        = bc * ∑ m ∈ S', ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; unfold wMu; ring
      _ ≤ bc * ∑ m ∈ Finset.Icc 1 ⌊X⌋₊,
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity)
            hbc0.le
      _ ≤ bc * (cT * X) := mul_le_mul_of_nonneg_left (A4d_sq hX) hbc0.le
  have hmin_b : ∀ m : ℕ, wMu m * min (D * m * Qr / Real.pi ^ 2) (2 * D ^ 2 * (m : ℝ) ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n)) ≤
      wMu m * (bc * (m : ℝ) ^ 2) := fun m => by
    rw [hb]; exact mul_le_mul_of_nonneg_left (min_le_right _ _) (wMu_nonneg m)
  have hmin_a : ∀ m : ℕ, wMu m * min (D * m * Qr / Real.pi ^ 2) (2 * D ^ 2 * (m : ℝ) ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n)) ≤
      wMu m * (ac * m) := fun m => by
    rw [ha]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (wMu_nonneg m)
  have hzM : z / M = n2 N / n := by
    rw [hz, hM, n2, ← hQr]; field_simp
  unfold varpi
  split_ifs with hn2
  · -- case `n < n₂`: `M < z`
    have hMz : M < z := by
      have : z / M > 1 := by rw [hzM, gt_iff_lt, one_lt_div hn0]; exact hn2
      rwa [gt_iff_lt, one_lt_div hM0] at this
    rw [← Finset.sum_filter_add_sum_filter_not S (fun m : ℕ => (m : ℝ) ≤ M)]
    have h1 : ∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ≤ M),
        wMu m * min (D * m * Qr / Real.pi ^ 2) (2 * D ^ 2 * (m : ℝ) ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n)) ≤
        bc * (cT * M) := by
      refine (Finset.sum_le_sum fun m _ => hmin_b m).trans (hsq _ M hM0.le fun m hm => ?_)
      have hm' := Finset.mem_filter.1 hm
      exact ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hm'.1).1).1, hm'.2⟩
    have h2 : ∑ m ∈ S.filter (fun m : ℕ => ¬ (m : ℝ) ≤ M),
        wMu m * min (D * m * Qr / Real.pi ^ 2) (2 * D ^ 2 * (m : ℝ) ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n)) ≤
        ac * (cT * (Real.log (z / M) + 1)) := by
      refine (Finset.sum_le_sum fun m _ => hmin_a m).trans ?_
      have hsub : S.filter (fun m : ℕ => ¬ (m : ℝ) ≤ M) ⊆
          (Finset.Icc 1 ⌊z⌋₊).filter (fun m : ℕ => M < (m : ℝ)) := fun m hm => by
        have hm' := Finset.mem_filter.1 hm
        refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hm'.1).1).1,
          Nat.le_floor (hmz m hm'.1)⟩, lt_of_not_ge hm'.2⟩
      calc ∑ m ∈ S.filter (fun m : ℕ => ¬ (m : ℝ) ≤ M), wMu m * (ac * m)
          ≤ ∑ m ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun m : ℕ => M < (m : ℝ)), wMu m * (ac * m) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by
              have := wMu_nonneg m; positivity
        _ = ac * ∑ m ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun m : ℕ => M < (m : ℝ)),
              ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 * ((m : ℝ) / (Nat.totient m : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_; unfold wMu; ring
        _ ≤ ac * (cT * (Real.log (z / M) + 1)) := mul_le_mul_of_nonneg_left (A4d_log hM0 hMz) hac0.le
    have e1 : bc * (cT * M) = cT * D * Qr / Real.pi ^ 2 := by
      rw [hbc, hM]; field_simp
    have e2 : ac * (cT * (Real.log (z / M) + 1)) = cT * D * Qr / Real.pi ^ 2 * (Real.log (n2 N / n) + 1) := by
      rw [hac, hzM]; ring
    calc _ ≤ bc * (cT * M) + ac * (cT * (Real.log (z / M) + 1)) := add_le_add h1 h2
      _ = cT * D * Qr / Real.pi ^ 2 * (2 + Real.log (n2 N / n)) := by rw [e1, e2]; ring
  · -- case `n ≥ n₂`: only the second entry, `m ≤ z`
    refine (Finset.sum_le_sum fun m _ => hmin_b m).trans ((hsq S z hz0.le fun m hm =>
      ⟨(Finset.mem_Icc.1 (Finset.mem_filter.1 hm).1).1, hmz m hm⟩).trans (le_of_eq ?_))
    rw [hbc, hz, n2, ← hQr]; field_simp

/-- **Lemma `lem:P4b`(3), second inequality**: `|𝒯(n)| ≤ (c_T Q/π²) ϱ(n) ϖ(n)` (`λN > 0`, `Q ≥ 1`, `n ≥ 1`). -/
theorem norm_Tcal_le {N : ℝ} (hN : 0 < lam * N) (hQ : 1 ≤ Qn N) {n : ℕ} (hn : 1 ≤ n) :
    ‖Tcal N n‖ ≤ cT * (Qn N : ℝ) / Real.pi ^ 2 * rho n * varpi N n := by
  have hpi := Real.pi_pos
  set Qr : ℝ := (Qn N : ℝ) with hQr
  have hQ0 : (0 : ℝ) < Qr := by rw [hQr]; exact_mod_cast hQ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set mn : ℕ → ℝ := fun q => min ((q : ℝ) * Qr / Real.pi ^ 2) (2 * (q : ℝ) ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n))
  -- step 0: `|𝒯(n)| ≤ Σ_q |g(q)| min(...)`
  have h0 : ‖Tcal N n‖ ≤ ∑ q ∈ Finset.Icc 1 (Qn N), |gP5 n q| * mn q := by
    unfold Tcal
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (le_min (norm_Tq_le hN hQ hq1 n) ?_) (abs_nonneg _)
    have h := norm_Tq_le_div hN hQ hq1 (n := (n : ℤ)) (by exact_mod_cast (show n ≠ 0 by omega))
    rwa [Int.cast_natCast, abs_of_pos hn0] at h
  -- the decomposition
  set T := n.primeFactors.powerset ×ˢ Finset.Icc 1 (Qn N)
  set G : Finset ℕ × ℕ → ℝ := fun x => (∏ p ∈ x.1, 1 / ((p : ℝ) - 1)) *
    (if (∏ p ∈ x.1, (p : ℝ)) * x.2 ≤ Qr then wMu x.2 * min ((∏ p ∈ x.1, (p : ℝ)) * x.2 * Qr / Real.pi ^ 2)
      (2 * (∏ p ∈ x.1, (p : ℝ)) ^ 2 * (x.2 : ℝ) ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n)) else 0)
  set i : ℕ → Finset ℕ × ℕ := fun q => (q.primeFactors.filter (fun p => p ∣ n), mPart n q)
  have hinvpos : ∀ A ∈ n.primeFactors.powerset, (0 : ℝ) ≤ ∏ p ∈ A, 1 / ((p : ℝ) - 1) := fun A hA =>
    Finset.prod_nonneg fun p hp => by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.1 hA hp)).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
  have hmn0 : ∀ q : ℕ, 0 ≤ mn q := fun q => le_min (by positivity) (by positivity)
  have hG0 : ∀ x ∈ T, 0 ≤ G x := fun x hx => by
    refine mul_nonneg (hinvpos _ (Finset.mem_product.1 hx).1) ?_
    split_ifs
    · refine mul_nonneg (wMu_nonneg _) (le_min ?_ ?_)
      · have : (0 : ℝ) ≤ ∏ p ∈ x.1, (p : ℝ) := Finset.prod_nonneg fun p _ => Nat.cast_nonneg p
        positivity
      · positivity
    · exact le_rfl
  have hstep : ∀ q ∈ Finset.Icc 1 (Qn N), |gP5 n q| * mn q ≤ if Squarefree q then G (i q) else 0 := by
    intro q hq
    split_ifs with hsq
    · have hd := dPart_mul_mPart (n := n) hsq
      have hdcast : ((dPart n q : ℕ) : ℝ) = ∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), (p : ℝ) := by
        unfold dPart; push_cast; rfl
      have hqc : (q : ℝ) = (∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), (p : ℝ)) * (mPart n q : ℝ) := by
        rw [← hdcast]; exact_mod_cast hd.symm
      have hqQ : (q : ℝ) ≤ Qr := by rw [hQr]; exact_mod_cast (Finset.mem_Icc.1 hq).2
      have hcond : (∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), (p : ℝ)) * (mPart n q : ℝ) ≤ Qr := by
        rw [← hqc]; exact hqQ
      simp only [G, i, if_pos hcond, mn]
      rw [abs_gP5_split hsq, hqc]
      apply le_of_eq
      unfold wMu
      rw [mul_pow]
      ring
    · have hm : ArithmeticFunction.moebius q = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      rw [abs_gP5_eq, hm]; simp
  have h1 : ∑ q ∈ Finset.Icc 1 (Qn N), |gP5 n q| * mn q ≤
      ∑ q ∈ (Finset.Icc 1 (Qn N)).filter Squarefree, G (i q) :=
    (Finset.sum_le_sum hstep).trans (le_of_eq (Finset.sum_filter (s := Finset.Icc 1 (Qn N)) Squarefree
      (fun q => G (i q))).symm)
  have hinj : Set.InjOn i ((Finset.Icc 1 (Qn N)).filter Squarefree) := by
    intro q₁ hq₁ q₂ hq₂ h
    have hs₁ := (Finset.mem_filter.1 hq₁).2
    have hs₂ := (Finset.mem_filter.1 hq₂).2
    simp only [i, Prod.mk.injEq] at h
    rw [← dPart_mul_mPart (n := n) hs₁, ← dPart_mul_mPart (n := n) hs₂]
    unfold dPart
    rw [h.1, h.2]
  have hsub : ((Finset.Icc 1 (Qn N)).filter Squarefree).image i ⊆ T := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    have hqK := (Finset.mem_filter.1 hq).1
    have hsq := (Finset.mem_filter.1 hq).2
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · refine Finset.mem_powerset.2 fun p hp => ?_
      have hp' := Finset.mem_filter.1 hp
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp'.1, hp'.2, by omega⟩
    · have hle := Nat.le_of_dvd (by simp only [Finset.mem_Icc] at hqK; omega) (mPart_dvd (n := n) hsq)
      have hpos := mPart_pos n q
      simp only [Finset.mem_Icc] at hqK ⊢
      exact ⟨hpos, hle.trans hqK.2⟩
  have h2 : ∑ q ∈ (Finset.Icc 1 (Qn N)).filter Squarefree, G (i q) ≤ ∑ x ∈ T, G x := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hG0 x hx
  have h3 : ∑ x ∈ T, G x ≤ cT * Qr / Real.pi ^ 2 * rho n * varpi N n := by
    rw [Finset.sum_product, ← sum_powerset_eq_rho, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun A hA => ?_
    have hD1 : (1 : ℝ) ≤ ∏ p ∈ A, (p : ℝ) := by
      rw [← Nat.cast_prod]
      have : 0 < ∏ p ∈ A, p := Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.1 hA hp)).pos
      exact_mod_cast this
    have hin := inner_Tcal_le N hQ hD1 hn
    have e : ∑ m ∈ Finset.Icc 1 (Qn N), G (A, m) = (∏ p ∈ A, 1 / ((p : ℝ) - 1)) *
        ∑ m ∈ (Finset.Icc 1 (Qn N)).filter (fun m : ℕ => (∏ p ∈ A, (p : ℝ)) * m ≤ Qr),
          wMu m * min ((∏ p ∈ A, (p : ℝ)) * m * Qr / Real.pi ^ 2)
            (2 * (∏ p ∈ A, (p : ℝ)) ^ 2 * (m : ℝ) ^ 2 * Qr ^ 2 / (Real.pi ^ 3 * n)) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [G]
      split_ifs <;> simp
    rw [e]
    have hprod : ∏ p ∈ A, (p : ℝ) / ((p : ℝ) - 1) = (∏ p ∈ A, (p : ℝ)) * ∏ p ∈ A, 1 / ((p : ℝ) - 1) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun p _ => ?_; ring
    calc (∏ p ∈ A, 1 / ((p : ℝ) - 1)) * _
        ≤ (∏ p ∈ A, 1 / ((p : ℝ) - 1)) * (cT * (∏ p ∈ A, (p : ℝ)) * Qr / Real.pi ^ 2 * varpi N n) :=
          mul_le_mul_of_nonneg_left hin (hinvpos A hA)
      _ = cT * Qr / Real.pi ^ 2 * (∏ p ∈ A, (p : ℝ) / ((p : ℝ) - 1)) * varpi N n := by
          rw [hprod, hQr]; ring
  calc ‖Tcal N n‖ ≤ _ := h0
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3

/-- `ϖ(n) ≥ 0` for every `N` and `n`. -/
theorem varpi_nonneg (N : ℝ) (n : ℕ) : 0 ≤ varpi N n := by
  have hn2 : 0 ≤ n2 N := by unfold n2; have := Real.pi_pos; positivity
  unfold varpi
  split_ifs with h
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
      have h1 : 1 < n2 N / n := by rw [lt_div_iff₀ hn0]; linarith
      have := Real.log_pos h1
      linarith
  · positivity

/-- **`lem:P4b`(3), second inequality, certified constant** (`c_T ≤ Cert.cTP 10000`; `ϖ(n) ≥ 0` is `varpi_nonneg`,
no hypothesis). -/
theorem norm_Tcal_le_cert {N : ℝ} (hN : 0 < lam * N) (hQ : 1 ≤ Qn N) {n : ℕ} (hn : 1 ≤ n) :
    ‖Tcal N n‖ ≤ Cert.cTP 10000 * (Qn N : ℝ) / Real.pi ^ 2 * rho n * varpi N n := by
  have hvp := varpi_nonneg N n
  refine (norm_Tcal_le hN hQ hn).trans ?_
  have hc := cT_le_cTP (P := 10000) (by norm_num)
  have := rho_nonneg' n
  have hQ0 : (0 : ℝ) ≤ Qn N := Nat.cast_nonneg _
  gcongr

end

end Goldbach.Analytic.LowOrder
