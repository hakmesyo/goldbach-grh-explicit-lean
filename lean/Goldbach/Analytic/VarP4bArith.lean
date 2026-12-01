/-
Faz 5 M7b2. Paper §8, Lemma `lem:P4b`(3), first inequality: `|𝔗_Q(n)| ≤ (2c_T/Q) ϱ(n)`.

Proof as in the paper: for squarefree `q`, `q = d·m` with `d = ∏_{p∣q, p∣n} p`, `m = ∏_{p∣q, p∤n} p`;
`|μ²(q)c_q(n)/φ(q)²| = ∏_{p∣d} 1/(p−1) · μ²(m)/φ(m)²`; `q ↦ (d, m)` is injective; `q > Q ⇔ m > Q/d`; A4(d)
(`A4d_tail`) bounds the `m`-sum by `2c_T d/Q`; finally `Σ_d ∏_{p∣d} p/(p−1) = ∏_{p∣n}(1 + p/(p−1)) = ϱ(n)`. The
divisors `d` of `n` with `μ(d) ≠ 0` are parametrised by the subsets `A` of the prime factors of `n`.
No hypothesis.
-/
import Goldbach.Analytic.VarP4b
import Goldbach.Elementary.RhoMoments

open Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic Goldbach.Elementary

/-- `|c_p(n)/(p−1)²| = 1/(p−1)` if `p ∣ n`, `1/(p−1)²` otherwise. -/
lemma abs_gam_prime {n p : ℕ} (hp : p.Prime) :
    |gam n p| = if p ∣ n then 1 / ((p : ℝ) - 1) else 1 / ((p : ℝ) - 1) ^ 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  unfold gam
  rw [cqZ_prime hp]
  split_ifs
  · push_cast
    rw [abs_div, abs_of_pos hp1, abs_of_pos (by positivity)]
    field_simp
  · push_cast
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]

/-- `m(q) = ∏_{p∣q, p∤n} p`. -/
def mPart (n q : ℕ) : ℕ := ∏ p ∈ q.primeFactors.filter (fun p => ¬ p ∣ n), p

/-- `d(q) = ∏_{p∣q, p∣n} p`. -/
def dPart (n q : ℕ) : ℕ := ∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), p

lemma dPart_mul_mPart {n q : ℕ} (hq : Squarefree q) : dPart n q * mPart n q = q := by
  unfold dPart mPart
  rw [Finset.prod_filter_mul_prod_filter_not, Nat.prod_primeFactors_of_squarefree hq]

lemma primeFactors_mPart (n q : ℕ) : (mPart n q).primeFactors = q.primeFactors.filter (fun p => ¬ p ∣ n) :=
  Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1

lemma dPart_pos (n q : ℕ) : 0 < dPart n q :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos

lemma mPart_pos (n q : ℕ) : 0 < mPart n q :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos

lemma mPart_dvd {n q : ℕ} (hq : Squarefree q) : mPart n q ∣ q :=
  ⟨dPart n q, by rw [mul_comm, dPart_mul_mPart hq]⟩

/-- `|gP5 n q| = ∏_{p∣d} 1/(p−1) · μ²(m)/φ(m)²` for squarefree `q`. -/
lemma abs_gP5_split {n q : ℕ} (hq : Squarefree q) :
    |gP5 n q| = (∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), 1 / ((p : ℝ) - 1)) *
      (((ArithmeticFunction.moebius (mPart n q) : ℤ) : ℝ) ^ 2 / (Nat.totient (mPart n q) : ℝ) ^ 2) := by
  have hmq : Squarefree (mPart n q) := hq.squarefree_of_dvd (mPart_dvd hq)
  have hmu : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
  have hmu' : ((ArithmeticFunction.moebius (mPart n q) : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hmq
  rw [abs_gP5_eq, hmu, one_mul, hmu', totient_eq_prod_of_squarefree hmq, primeFactors_mPart,
    ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p => p ∣ n)]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    rw [abs_gam_prime hpp, if_pos (Finset.mem_filter.1 hp).2]
  · rw [← Finset.prod_pow, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    rw [abs_gam_prime hpp, if_neg (Finset.mem_filter.1 hp).2, one_div]

/-- `Σ_{A⊆P(n)} ∏_{p∈A} p/(p−1) = ϱ(n)`. -/
lemma sum_powerset_eq_rho (n : ℕ) :
    ∑ A ∈ n.primeFactors.powerset, ∏ p ∈ A, (p : ℝ) / ((p : ℝ) - 1) = rho n := by
  unfold rho
  rw [← Finset.prod_one_add]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Finite form of Lemma `lem:P4b`(3), first inequality. -/
lemma sum_abs_gP5_tail_le {n : ℕ} (hn : 1 ≤ n) {Q : ℕ} (hQ : 1 ≤ Q) (K : ℕ) :
    ∑ q ∈ (Finset.Icc 1 K).filter (fun q => Q < q), |gP5 n q| ≤ 2 * cT / Q * rho n := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  set S := (Finset.Icc 1 K).filter (fun q => Q < q)
  set T := n.primeFactors.powerset ×ˢ Finset.Icc 1 K
  set F : Finset ℕ × ℕ → ℝ := fun x => (∏ p ∈ x.1, 1 / ((p : ℝ) - 1)) *
    (if (Q : ℝ) / (∏ p ∈ x.1, (p : ℝ)) < (x.2 : ℝ) then
      ((ArithmeticFunction.moebius x.2 : ℤ) : ℝ) ^ 2 / (Nat.totient x.2 : ℝ) ^ 2 else 0)
  set i : ℕ → Finset ℕ × ℕ := fun q => (q.primeFactors.filter (fun p => p ∣ n), mPart n q)
  have hprod_pos : ∀ A ∈ n.primeFactors.powerset, (0 : ℝ) < ∏ p ∈ A, (p : ℝ) := fun A hA =>
    Finset.prod_pos fun p hp => by
      have := Nat.prime_of_mem_primeFactors (Finset.mem_powerset.1 hA hp)
      exact_mod_cast this.pos
  have hinvpos : ∀ A ∈ n.primeFactors.powerset, (0 : ℝ) ≤ ∏ p ∈ A, 1 / ((p : ℝ) - 1) := fun A hA =>
    Finset.prod_nonneg fun p hp => by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.1 hA hp)).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity
  have hF0 : ∀ x ∈ T, 0 ≤ F x := fun x hx => by
    have hA := (Finset.mem_product.1 hx).1
    refine mul_nonneg (hinvpos _ hA) ?_
    split_ifs <;> positivity
  -- step 1: only squarefree `q` contribute; each equals `F (i q)`
  have hstep : ∀ q ∈ S, |gP5 n q| ≤ if Squarefree q then F (i q) else 0 := by
    intro q hqS
    have hQq : Q < q := (Finset.mem_filter.1 hqS).2
    split_ifs with hsq
    · have hd := dPart_mul_mPart (n := n) hsq
      have hdpos : (0 : ℝ) < dPart n q := by exact_mod_cast dPart_pos n q
      have hdcast : ((dPart n q : ℕ) : ℝ) = ∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), (p : ℝ) := by
        unfold dPart; push_cast; rfl
      have hcond : (Q : ℝ) / (∏ p ∈ q.primeFactors.filter (fun p => p ∣ n), (p : ℝ)) < (mPart n q : ℝ) := by
        rw [← hdcast, div_lt_iff₀ hdpos]
        have : (q : ℝ) = (dPart n q : ℝ) * (mPart n q : ℝ) := by exact_mod_cast hd.symm
        have hQq' : (Q : ℝ) < q := by exact_mod_cast hQq
        nlinarith
      simp only [F, i, if_pos hcond]
      rw [abs_gP5_split hsq]
    · have hm : ArithmeticFunction.moebius q = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
      rw [abs_gP5_eq, hm]; simp
  have h1 : ∑ q ∈ S, |gP5 n q| ≤ ∑ q ∈ S.filter Squarefree, F (i q) := by
    exact (Finset.sum_le_sum hstep).trans (le_of_eq (Finset.sum_filter (s := S) Squarefree (fun q => F (i q))).symm)
  -- step 2: injectivity, image in `T`
  have hinj : Set.InjOn i (S.filter Squarefree) := by
    intro q₁ hq₁ q₂ hq₂ h
    have hs₁ := (Finset.mem_filter.1 hq₁).2
    have hs₂ := (Finset.mem_filter.1 hq₂).2
    simp only [i, Prod.mk.injEq] at h
    rw [← dPart_mul_mPart (n := n) hs₁, ← dPart_mul_mPart (n := n) hs₂]
    unfold dPart
    rw [h.1, h.2]
  have hsub : (S.filter Squarefree).image i ⊆ T := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
    have hqS := (Finset.mem_filter.1 hq).1
    have hsq := (Finset.mem_filter.1 hq).2
    have hqK := (Finset.mem_filter.1 hqS).1
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · refine Finset.mem_powerset.2 fun p hp => ?_
      have hp' := Finset.mem_filter.1 hp
      exact Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp'.1, hp'.2, by omega⟩
    · have hle := Nat.le_of_dvd (by simp only [Finset.mem_Icc] at hqK; omega) (mPart_dvd (n := n) hsq)
      have hpos := mPart_pos n q
      simp only [Finset.mem_Icc] at hqK ⊢
      exact ⟨hpos, hle.trans hqK.2⟩
  have h2 : ∑ q ∈ S.filter Squarefree, F (i q) ≤ ∑ x ∈ T, F x := by
    rw [← Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hF0 x hx
  -- step 3: the sum over `T`
  have h3 : ∑ x ∈ T, F x ≤ 2 * cT / Q * rho n := by
    rw [Finset.sum_product, ← sum_powerset_eq_rho, Finset.mul_sum]
    refine Finset.sum_le_sum fun A hA => ?_
    have hpA := hprod_pos A hA
    have hy : (0 : ℝ) < (Q : ℝ) / ∏ p ∈ A, (p : ℝ) := div_pos hQ0 hpA
    have htail := A4d_tail hy K
    have e : ∑ m ∈ Finset.Icc 1 K, F (A, m) = (∏ p ∈ A, 1 / ((p : ℝ) - 1)) *
        ∑ m ∈ (Finset.Icc 1 K).filter (fun m : ℕ => (Q : ℝ) / ∏ p ∈ A, (p : ℝ) < (m : ℝ)),
          ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [F]
      split_ifs <;> simp
    rw [e]
    calc (∏ p ∈ A, 1 / ((p : ℝ) - 1)) *
          ∑ m ∈ (Finset.Icc 1 K).filter (fun m : ℕ => (Q : ℝ) / ∏ p ∈ A, (p : ℝ) < (m : ℝ)),
            ((ArithmeticFunction.moebius m : ℤ) : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2
        ≤ (∏ p ∈ A, 1 / ((p : ℝ) - 1)) * (2 * cT / ((Q : ℝ) / ∏ p ∈ A, (p : ℝ))) :=
          mul_le_mul_of_nonneg_left htail (hinvpos A hA)
      _ = 2 * cT / Q * ∏ p ∈ A, (p : ℝ) / ((p : ℝ) - 1) := by
          have hpm : ∏ p ∈ A, ((p : ℝ) - 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => by
            have h2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.1 hA hp)).two_le
            linarith
          rw [Finset.prod_div_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
          field_simp
  calc ∑ q ∈ S, |gP5 n q| ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3

/-- **Lemma `lem:P4b`(3), first inequality**: `|𝔗_Q(n)| ≤ (2c_T/Q) ϱ(n)` (`Q ≥ 1`, `n ≥ 1`). -/
theorem abs_TQtail_le (N : ℝ) (hQ : 1 ≤ Qn N) {n : ℕ} (hn : 1 ≤ n) :
    |TQtail N n| ≤ 2 * cT / (Qn N : ℝ) * rho n := by
  have hs := P5a_summable hn
  have hsa : Summable fun q : ℕ => ‖(if Qn N < q then gP5 n q else 0)‖ :=
    hs.of_nonneg_of_le (fun q => norm_nonneg _) fun q => by
      split_ifs <;> simp [Real.norm_eq_abs]
  unfold TQtail
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hsa).trans ?_
  refine tsum_le_of_sum_le' (by
    have : (0 : ℝ) ≤ rho n := Finset.prod_nonneg fun p hp => by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      exact div_nonneg (by linarith) this.le
    have : (0 : ℝ) ≤ cT := le_trans zero_le_one one_le_cT
    positivity) fun s => ?_
  set K := s.sup id
  have e : ∑ q ∈ s, ‖(if Qn N < q then gP5 n q else 0)‖ =
      ∑ q ∈ s.filter (fun q => Qn N < q), |gP5 n q| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [Real.norm_eq_abs]
  calc ∑ q ∈ s, ‖(if Qn N < q then gP5 n q else 0)‖
      ≤ ∑ q ∈ (Finset.Icc 1 K).filter (fun q => Qn N < q), |gP5 n q| := by
        rw [e]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => abs_nonneg _)
        intro q hq
        have hq' := Finset.mem_filter.1 hq
        have hle : q ≤ K := Finset.le_sup (f := id) hq'.1
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hle⟩, hq'.2⟩
    _ ≤ 2 * cT / (Qn N : ℝ) * rho n := sum_abs_gP5_tail_le hn hQ K

/-- `ϱ(n) ≥ 0`. -/
lemma rho_nonneg' (n : ℕ) : 0 ≤ rho n :=
  Finset.prod_nonneg fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact div_nonneg (by linarith) this.le

/-- **Lemma `lem:P4b`(3), first inequality, certified constant**: `|𝔗_Q(n)| ≤ (2 c_T^{(10⁴)}/Q) ϱ(n)` with
`c_T ≤ Cert.cTP 10000` (Lemma `lem:A4`(e), M6a). -/
theorem abs_TQtail_le_cert (N : ℝ) (hQ : 1 ≤ Qn N) {n : ℕ} (hn : 1 ≤ n) :
    |TQtail N n| ≤ 2 * Cert.cTP 10000 / (Qn N : ℝ) * rho n := by
  have hQ0 : (0 : ℝ) < Qn N := by exact_mod_cast hQ
  refine (abs_TQtail_le N hQ hn).trans ?_
  have hc := cT_le_cTP (P := 10000) (by norm_num)
  have := rho_nonneg' n
  gcongr

end

end Goldbach.Analytic.LowOrder
