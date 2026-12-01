import Mathlib
import Goldbach.Elementary.ArithSums
import Goldbach.Elementary.SingularSeries
import Goldbach.Analytic.FourierBridge
import Goldbach.Analytic.GaussSums

/-!
# Ramanujan sums and the singular series (Phase 5, Lean M6b, Y2): Lemma P5(a), steps 1–4

Paper: Lemma `lem:P5`(a) (`paper/sections/s9_chebyshev.tex`; notes `lemmas_4b.md` P5(a)). Step 5 (the Euler product
`∏_p(1 + g(p)) = 𝔖(n)`) is `hasProd_singSeries` (`SingularSeries.lean`, step 3 of Phase 5); this file adds:

* `cq q n = Σ_{a∈𝒜_q} e(an/q)` (the paper's Ramanujan sum; `𝒜_q = (range q).filter (·.Coprime q)` as in
  `Analytic/CoreIntegrals.lean`; `e(x) = eAdd x`, not redefined);
* step 1 (Kluyver): `cq_kluyver`, `c_q(n) = Σ_{e∣(q,n)} e μ(q/e) = cqZ q n`;
* step 2: `cqZ_mul` (multiplicative in `q`), `cqZ_prime` (`c_p(n) = p − 1` if `p ∣ n`, `−1` otherwise);
* step 3: `P5a_summable` (`Σ_q μ²(q)|c_q(n)|/φ(q)²` converges; partial sums `≤ (n/φ(n)) c_T`);
* step 4: `P5a`, `Σ_{q≥1} μ²(q)φ(q)^{−2}c_q(n) = 𝔖(n)` (`HasSum`), via the finite expansion
  `Σ_{S ⊆ {p<M}} ∏_{p∈S} g(p) = ∏_{p<M}(1+g(p))` and the tail of the absolutely convergent series;
* M7 bridge `sum_eAdd_neg_eq_cqZ`: `Σ_{a∈𝒜_q} e(−n·a/q) = c_q(|n|)` for `n ∈ ℤ`, in the form of
  `Farey.P2_5_coeff_Msq` (P4b(1)).
-/

namespace Goldbach.Elementary

open Finset

/-! ## Definitions -/

/-- **Ramanujan sum** `c_q(n) = Σ_{a∈𝒜_q} e(an/q)` (paper §2). -/
noncomputable def cq (q n : ℕ) : ℂ :=
  ∑ a ∈ (range q).filter (fun a => a.Coprime q), Goldbach.Analytic.eAdd ((a : ℝ) * n / q)

/-- Kluyver's expression `Σ_{e∣q, e∣n} e μ(q/e)` (an integer). -/
def cqZ (q n : ℕ) : ℤ := ∑ e ∈ q.divisors.filter (· ∣ n), (e : ℤ) * ArithmeticFunction.moebius (q / e)

/-! ## Step 1: Kluyver's formula -/

theorem eAdd_eq_eM (q a n : ℕ) : Goldbach.Analytic.eAdd ((a : ℝ) * n / q) = Goldbach.Analytic.eM q (a * n) := by
  rw [Goldbach.Analytic.LowOrder.eM_eq_eAdd]; push_cast; ring_nf

lemma eM_pow (k m : ℕ) : Goldbach.Analytic.eM k m = Complex.exp (2 * Real.pi * Complex.I / k) ^ m := by
  unfold Goldbach.Analytic.eM; rw [← Complex.exp_nat_mul]; congr 1; ring

/-- `Σ_{b<k} e(bn/k) = k·1_{k∣n}` (`k ≥ 1`). -/
theorem sum_range_eM_mul {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ∑ b ∈ range k, Goldbach.Analytic.eM k (b * n) = if k ∣ n then (k : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp k (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / k) with hζdef
  have h : ∀ b : ℕ, Goldbach.Analytic.eM k (b * n) = (ζ ^ n) ^ b := by
    intro b; rw [← pow_mul, hζdef]; unfold Goldbach.Analytic.eM; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp only [h]
  split_ifs with hdiv
  · rw [(hζ.pow_eq_one_iff_dvd n).2 hdiv]; simp
  · have hne : ζ ^ n ≠ 1 := fun h1 => hdiv ((hζ.pow_eq_one_iff_dvd n).1 h1)
    rw [geom_sum_eq hne]
    have : (ζ ^ n) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [this, sub_self, zero_div]

/-- The sum over multiples of `d` below `d k`. -/
theorem sum_range_filter_dvd (d k : ℕ) (hd : 1 ≤ d) (F : ℕ → ℂ) :
    ∑ a ∈ (range (d * k)).filter (fun a => d ∣ a), F a = ∑ b ∈ range k, F (d * b) := by
  have himg : (range (d * k)).filter (fun a => d ∣ a) = (range k).image (fun b => d * b) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ha, b, rfl⟩
      exact ⟨b, by
        have : d * b < d * k := ha
        exact Nat.lt_of_mul_lt_mul_left this, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hb (by omega), dvd_mul_right d b⟩
  rw [himg, Finset.sum_image]
  intro b₁ _ b₂ _ h
  exact Nat.eq_of_mul_eq_mul_left (by omega) h

/-- **P5(a), step 1 (Kluyver's formula)**: for `q ≥ 1`, `c_q(n) = Σ_{e∣(q,n)} e μ(q/e)`. -/
theorem cq_kluyver {q : ℕ} (hq : 1 ≤ q) (n : ℕ) : cq q n = (cqZ q n : ℂ) := by
  unfold cq
  simp_rw [eAdd_eq_eM]
  rw [Finset.sum_filter]
  have hind : ∀ a ∈ range q, (if a.Coprime q then Goldbach.Analytic.eM q (a * n) else 0) =
      ∑ d ∈ q.divisors, (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
        Goldbach.Analytic.eM q (a * n) := by
    intro a _
    rw [← Finset.sum_mul, ← Goldbach.Analytic.coprime_indicator a q (by omega)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hind, Finset.sum_comm]
  have hd : ∀ d ∈ q.divisors, ∑ a ∈ range q, (if d ∣ a then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) *
      Goldbach.Analytic.eM q (a * n) =
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if q / d ∣ n then ((q / d : ℕ) : ℂ) else 0) := by
    intro d hdq
    have hdq' := Nat.dvd_of_mem_divisors hdq
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hdq
    set k := q / d with hk
    have hqk : q = d * k := (Nat.mul_div_cancel' hdq').symm
    have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdq') (by omega)
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    conv_lhs => rw [hqk]
    rw [sum_range_filter_dvd d k hd1]
    have he : ∀ b, Goldbach.Analytic.eM (d * k) (d * b * n) = Goldbach.Analytic.eM k (b * n) := by
      intro b
      unfold Goldbach.Analytic.eM
      congr 1
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      push_cast
      field_simp
    simp_rw [he]
    exact sum_range_eM_mul hk1 n
  rw [Finset.sum_congr rfl hd]
  unfold cqZ
  push_cast
  rw [Finset.sum_filter]
  conv_rhs => rw [← Nat.sum_div_divisors q]
  refine Finset.sum_congr rfl (fun d hdq => ?_)
  have hdq' := Nat.dvd_of_mem_divisors hdq
  rw [Nat.div_div_self hdq' (by omega)]
  split_ifs <;> push_cast <;> ring

/-! ## Step 2: multiplicativity and prime values -/

/-- `h_n(e) = e · 1_{e∣n}` as an arithmetic function. -/
def hDiv (n : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun e => if e ∣ n then (e : ℤ) else 0, by simp⟩

theorem hDiv_apply (n e : ℕ) : hDiv n e = if e ∣ n then (e : ℤ) else 0 := rfl

theorem isMultiplicative_hDiv (n : ℕ) : (hDiv n).IsMultiplicative := by
  refine ⟨by simp [hDiv_apply], fun {a b} hab => ?_⟩
  simp only [hDiv_apply]
  by_cases ha : a ∣ n <;> by_cases hb : b ∣ n
  · rw [if_pos (hab.mul_dvd_of_dvd_of_dvd ha hb), if_pos ha, if_pos hb]; push_cast; ring
  · rw [if_neg (fun h => hb (dvd_trans (dvd_mul_left b a) h)), if_neg hb, mul_zero]
  · rw [if_neg (fun h => ha (dvd_trans (dvd_mul_right a b) h)), if_neg ha, zero_mul]
  · rw [if_neg (fun h => ha (dvd_trans (dvd_mul_right a b) h)), if_neg ha, zero_mul]

theorem cqZ_eq_mul (q n : ℕ) : cqZ q n = (ArithmeticFunction.moebius * hDiv n) q := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun x y => ArithmeticFunction.moebius x * hDiv n y)]
  unfold cqZ
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [hDiv_apply]
  split_ifs <;> ring

theorem isMultiplicative_cqZ (n : ℕ) :
    (ArithmeticFunction.moebius * hDiv n : ArithmeticFunction ℤ).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_moebius.mul (isMultiplicative_hDiv n)

/-- **P5(a), step 2**: `q ↦ c_q(n)` is multiplicative. -/
theorem cqZ_mul {q₁ q₂ : ℕ} (h : q₁.Coprime q₂) (n : ℕ) : cqZ (q₁ * q₂) n = cqZ q₁ n * cqZ q₂ n := by
  simp only [cqZ_eq_mul]
  exact (isMultiplicative_cqZ n).map_mul_of_coprime h

/-- **P5(a), step 2**: `c_p(n) = p − 1` if `p ∣ n`, `−1` otherwise. -/
theorem cqZ_prime {p : ℕ} (hp : p.Prime) (n : ℕ) : cqZ p n = if p ∣ n then (p : ℤ) - 1 else -1 := by
  unfold cqZ
  rw [Finset.sum_filter, hp.divisors, Finset.sum_insert (by simp [hp.one_lt.ne]), Finset.sum_singleton]
  simp only [one_dvd, ite_true, Nat.cast_one, one_mul, Nat.div_one, Nat.div_self hp.pos,
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
  split_ifs <;> ring

/-- For squarefree `q`, `c_q(n) = ∏_{p∣q} c_p(n)`. -/
theorem cqZ_sqf {q : ℕ} (hq : Squarefree q) (n : ℕ) : cqZ q n = ∏ p ∈ q.primeFactors, cqZ p n := by
  simp only [cqZ_eq_mul]
  exact ((isMultiplicative_cqZ n).prod_primeFactors hq).symm

/-! ## Steps 3–4: the series -/

/-- `γ(p) = c_p(n)/(p−1)²`. -/
noncomputable def gam (n p : ℕ) : ℝ := (cqZ p n : ℝ) / ((p : ℝ) - 1) ^ 2

/-- The terms `g(q) = μ²(q) c_q(n)/φ(q)²` of the series of P5(a). -/
noncomputable def gP5 (n q : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 * (cqZ q n : ℝ)

theorem gP5_eq (n q : ℕ) :
    gP5 n q = ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, gam n p := by
  unfold gP5
  by_cases hq : Squarefree q
  · have hm : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
    rw [hm, cqZ_sqf hq, totient_eq_prod_of_squarefree hq]
    unfold gam
    push_cast
    rw [Finset.prod_div_distrib, ← Finset.prod_pow]
    ring
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]; simp

theorem abs_gP5_eq (n q : ℕ) :
    |gP5 n q| = ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * ∏ p ∈ q.primeFactors, |gam n p| := by
  rw [gP5_eq, abs_mul, Finset.abs_prod, abs_of_nonneg (sq_nonneg _)]

theorem abs_gam_le (n p : ℕ) (hp : p.Prime) :
    1 + |gam n p| ≤ (1 + (if p ∣ n then 1 / ((p : ℝ) - 1) else 0)) * (1 + xT p) := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hxT : 0 ≤ xT p := xT_nonneg p hp
  unfold gam
  rw [cqZ_prime hp]
  split_ifs with h
  · push_cast
    rw [abs_div, abs_of_pos hp1, abs_of_pos (by positivity)]
    have : ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 = 1 / ((p : ℝ) - 1) := by field_simp
    rw [this]
    have : 0 ≤ 1 / ((p : ℝ) - 1) := by positivity
    nlinarith
  · push_cast
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by positivity), add_zero, one_mul]
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ xT p := by
      unfold xT
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- Uniform bound for the Euler partial products of `Σ|g|`: `∏_{p≤X}(1+|γ(p)|) ≤ (n/φ(n)) c_T`. -/
theorem prod_abs_gam_le {n : ℕ} (hn : 1 ≤ n) (X : ℕ) :
    ∏ p ∈ Nat.primesBelow (X + 1), (1 + |gam n p|) ≤ ((n : ℝ) / (Nat.totient n : ℝ)) * cT := by
  have hpr : ∀ p ∈ Nat.primesBelow (X + 1), p.Prime := fun p hp => (Nat.mem_primesBelow.1 hp).2
  have hA : ∀ p ∈ Nat.primesBelow (X + 1), (0 : ℝ) ≤ 1 + (if p ∣ n then 1 / ((p : ℝ) - 1) else 0) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hpr p hp).two_le
    split_ifs
    · have : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
      linarith
    · norm_num
  calc ∏ p ∈ Nat.primesBelow (X + 1), (1 + |gam n p|)
      ≤ ∏ p ∈ Nat.primesBelow (X + 1), ((1 + (if p ∣ n then 1 / ((p : ℝ) - 1) else 0)) * (1 + xT p)) :=
        Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => abs_gam_le n p (hpr p hp))
    _ = (∏ p ∈ Nat.primesBelow (X + 1), (1 + (if p ∣ n then 1 / ((p : ℝ) - 1) else 0))) *
          ∏ p ∈ Nat.primesBelow (X + 1), (1 + xT p) := Finset.prod_mul_distrib
    _ ≤ ((n : ℝ) / (Nat.totient n : ℝ)) * cT := by
        apply mul_le_mul _ (partial_le_cT _) (Finset.prod_nonneg (fun p hp => by
          have := xT_nonneg p (hpr p hp); linarith)) (by positivity)
        rw [q_div_totient_eq hn]
        rw [← Finset.prod_filter_mul_prod_filter_not (Nat.primesBelow (X + 1)) (fun p => p ∣ n)]
        have h1 : ∏ p ∈ (Nat.primesBelow (X + 1)).filter (fun p => ¬ p ∣ n),
            (1 + (if p ∣ n then 1 / ((p : ℝ) - 1) else 0)) = 1 := by
          apply Finset.prod_eq_one
          intro p hp; rw [Finset.mem_filter] at hp; simp [hp.2]
        rw [h1, mul_one]
        have h2 : ∏ p ∈ (Nat.primesBelow (X + 1)).filter (fun p => p ∣ n),
            (1 + (if p ∣ n then 1 / ((p : ℝ) - 1) else 0)) =
            ∏ p ∈ (Nat.primesBelow (X + 1)).filter (fun p => p ∣ n), (1 + 1 / ((p : ℝ) - 1)) := by
          apply Finset.prod_congr rfl
          intro p hp; rw [Finset.mem_filter] at hp; simp [hp.2]
        rw [h2]
        apply Finset.prod_le_prod_of_subset_of_one_le₀
        · intro p hp
          rw [Finset.mem_filter] at hp
          exact Nat.mem_primeFactors.2 ⟨(Nat.mem_primesBelow.1 hp.1).2, hp.2, by omega⟩
        · intro p hp
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hpr p (Finset.mem_filter.1 hp).1).two_le
          have : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
          linarith
        · intro p hp _
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
          linarith

theorem abs_gP5_partial_le {n : ℕ} (hn : 1 ≤ n) (X : ℕ) :
    ∑ q ∈ Icc 1 X, |gP5 n q| ≤ ((n : ℝ) / (Nat.totient n : ℝ)) * cT := by
  simp_rw [abs_gP5_eq]
  exact (sqf_sum_le X (fun p _ => abs_nonneg (gam n p))).trans (prod_abs_gam_le hn X)

theorem gP5_zero (n : ℕ) : gP5 n 0 = 0 := by simp [gP5]

/-- **P5(a), step 3**: for `n ≥ 1`, `Σ_q μ²(q)|c_q(n)|/φ(q)²` converges. -/
theorem P5a_summable {n : ℕ} (hn : 1 ≤ n) : Summable (fun q => |gP5 n q|) := by
  apply summable_of_sum_range_le (c := ((n : ℝ) / (Nat.totient n : ℝ)) * cT) (fun q => abs_nonneg _)
  intro M
  refine le_trans (sum_range_le_Icc _ (fun q => abs_nonneg _) (by simp [gP5_zero]) M) ?_
  exact abs_gP5_partial_le hn M

/-- `1 + γ(p)` is the Euler factor of `𝔖(n)` at a prime `p`. -/
theorem eulerFactorS_eq (n p : ℕ) (hp : p.Prime) : eulerFactorS n p = 1 + gam n p := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  unfold eulerFactorS gam
  rw [if_pos hp, cqZ_prime hp]
  split_ifs
  · push_cast; field_simp; ring
  · push_cast; ring

/-- Finite expansion: `∏_{p<M}(1+γ(p)) = Σ_{S ⊆ {p<M}} g(d_S)`. -/
theorem prod_eulerFactorS_eq_sum (n M : ℕ) :
    ∏ p ∈ range M, eulerFactorS n p =
      ∑ q ∈ (Nat.primesBelow M).powerset.image (fun S => ∏ p ∈ S, p), gP5 n q := by
  have hpr : ∀ S ∈ (Nat.primesBelow M).powerset, ∀ p ∈ S, p.Prime := fun S hS p hp =>
    (Nat.mem_primesBelow.1 ((Finset.mem_powerset.1 hS) hp)).2
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) ↑((Nat.primesBelow M).powerset) := by
    intro A hA B hB h
    simp only at h
    rw [← Nat.primeFactors_prod (hpr A hA), ← Nat.primeFactors_prod (hpr B hB), h]
  rw [Finset.sum_image hinj]
  have hrange : ∏ p ∈ range M, eulerFactorS n p = ∏ p ∈ Nat.primesBelow M, (1 + gam n p) := by
    rw [Nat.primesBelow, Finset.prod_filter]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    by_cases hp : p.Prime
    · rw [if_pos hp, eulerFactorS_eq n p hp]
    · unfold eulerFactorS; rw [if_neg hp, if_neg hp]
  rw [hrange, Finset.prod_one_add]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hsqf : Squarefree (∏ p ∈ S, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hpr S hS a ha) (hpr S hS b hb)).2 hab)
    · intro p hp; exact (hpr S hS p hp).squarefree
  rw [gP5_eq, Nat.primeFactors_prod (hpr S hS)]
  have hm : ((ArithmeticFunction.moebius (∏ p ∈ S, p) : ℤ) : ℝ) ^ 2 = 1 := by
    exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsqf
  rw [hm, one_mul]

/-- **P5(a), step 4**: for `n ≥ 1`, `Σ_{q≥1} μ²(q) φ(q)^{−2} c_q(n) = 𝔖(n)`. -/
theorem P5a {n : ℕ} (hn : 1 ≤ n) : HasSum (fun q => gP5 n q) (singSeries n) := by
  have habs := P5a_summable hn
  have hsum : Summable (fun q => gP5 n q) := habs.of_abs
  set T := ∑' q, gP5 n q
  set Ta := ∑' q, |gP5 n q|
  -- partial sums along `range M`
  have h1 : Filter.Tendsto (fun M => ∑ q ∈ range M, gP5 n q) Filter.atTop (nhds T) :=
    hsum.hasSum.tendsto_sum_nat
  have h1a : Filter.Tendsto (fun M => ∑ q ∈ range M, |gP5 n q|) Filter.atTop (nhds Ta) :=
    habs.hasSum.tendsto_sum_nat
  -- Euler partial products
  have h2 : Filter.Tendsto (fun M => ∏ p ∈ range M, eulerFactorS n p) Filter.atTop (nhds (singSeries n)) :=
    (hasProd_singSeries hn).tendsto_prod_nat
  set Sq : ℕ → Finset ℕ := fun M => (Nat.primesBelow M).powerset.image (fun S => ∏ p ∈ S, p)
  have hrange_sub : ∀ M, ∑ q ∈ range M, gP5 n q = ∑ q ∈ (range M) ∩ Sq M, gP5 n q := by
    intro M
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro q hq hq'
    by_cases hqs : Squarefree q
    · exfalso; apply hq'
      rw [Finset.mem_inter]
      refine ⟨hq, ?_⟩
      rw [Finset.mem_image]
      refine ⟨q.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree hqs⟩
      rw [Finset.mem_powerset]
      intro p hp
      rw [Finset.mem_range] at hq
      exact Nat.mem_primesBelow.2 ⟨lt_of_le_of_lt (Nat.le_of_mem_primeFactors hp) hq,
        Nat.prime_of_mem_primeFactors hp⟩
    · unfold gP5; rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hqs]; simp
  have hdiff : ∀ M, |∑ q ∈ Sq M, gP5 n q - ∑ q ∈ range M, gP5 n q| ≤ Ta - ∑ q ∈ range M, |gP5 n q| := by
    intro M
    rw [hrange_sub M]
    have hsplit : ∑ q ∈ Sq M, gP5 n q = ∑ q ∈ (range M) ∩ Sq M, gP5 n q + ∑ q ∈ Sq M \ range M, gP5 n q := by
      rw [Finset.inter_comm, Finset.sum_inter_add_sum_sdiff]
    rw [hsplit, add_sub_cancel_left]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hdisj : Disjoint (Sq M \ range M) (range M) := Finset.sdiff_disjoint
    have := habs.sum_le_tsum (s := (Sq M \ range M) ∪ range M) (fun q _ => abs_nonneg _)
    rw [Finset.sum_union hdisj] at this
    linarith
  have h3 : Filter.Tendsto (fun M => ∑ q ∈ Sq M, gP5 n q - ∑ q ∈ range M, gP5 n q) Filter.atTop (nhds 0) := by
    apply squeeze_zero_norm (fun M => hdiff M)
    have := h1a.const_sub Ta
    simpa using this
  have h4 : Filter.Tendsto (fun M => ∑ q ∈ Sq M, gP5 n q) Filter.atTop (nhds (singSeries n)) := by
    have : (fun M => ∑ q ∈ Sq M, gP5 n q) = fun M => ∏ p ∈ range M, eulerFactorS n p := by
      funext M; exact (prod_eulerFactorS_eq_sum n M).symm
    rw [this]; exact h2
  have h5 : Filter.Tendsto (fun M => ∑ q ∈ range M, gP5 n q) Filter.atTop (nhds (singSeries n - 0)) := by
    have := h4.sub h3
    refine this.congr (fun M => ?_)
    ring
  rw [sub_zero] at h5
  have hT : T = singSeries n := tendsto_nhds_unique h1 h5
  rw [← hT]
  exact hsum.hasSum

/-! ## M7 bridge -/

theorem eAdd_neg (x : ℝ) : Goldbach.Analytic.eAdd (-x) = starRingEnd ℂ (Goldbach.Analytic.eAdd x) := by
  unfold Goldbach.Analytic.eAdd
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

/-- **M7 bridge** (P4b(1)): for `q ≥ 1` and `n ∈ ℤ`, `Σ_{a∈𝒜_q} e(−n·a/q) = c_q(|n|)`, in the form of
`Farey.P2_5_coeff_Msq`. -/
theorem sum_eAdd_neg_eq_cqZ {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ a ∈ (range q).filter (fun a => a.Coprime q), Goldbach.Analytic.eAdd (-(n : ℝ) * ((a : ℚ) / q : ℚ)) =
      (cqZ q n.natAbs : ℂ) := by
  have hcast : ∀ a : ℕ, (((a : ℚ) / q : ℚ) : ℝ) = (a : ℝ) / q := by intro a; push_cast; ring
  simp_rw [hcast]
  rcases le_or_gt 0 n with h | h
  · have hn : (n : ℝ) = (n.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
    have : ∀ a : ℕ, -(n : ℝ) * ((a : ℝ) / q) = -((a : ℝ) * (n.natAbs : ℝ) / q) := by
      intro a; rw [hn]; ring
    simp_rw [this, eAdd_neg]
    rw [← map_sum, ← cq, cq_kluyver hq, map_intCast]
  · have hn : -(n : ℝ) = (n.natAbs : ℝ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h.le, Int.cast_neg]
    have : ∀ a : ℕ, -(n : ℝ) * ((a : ℝ) / q) = (a : ℝ) * (n.natAbs : ℝ) / q := by
      intro a; rw [hn]; ring
    simp_rw [this]
    rw [← cq, cq_kluyver hq]

end Goldbach.Elementary
