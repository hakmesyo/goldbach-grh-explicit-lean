/-
Faz 5 M6c (W1). Paper §8, Lemma `lem:A1` ("Cores"; notes `lemmas_4c_part2.md` §1.1, Lemma A1 (2), (3)):
for `q ≤ Q` and `|β| ≤ δ_q`, `Σ_{a∈𝒜_q} E(a/q+β) = μ(q)F_{χ₀}(Y) + Θ^Σ_q(Y)` with
`Θ^Σ_q(Y) = Σ_{(n,q)>1} Λ(n)c_q(n)e^{−nY}`, and, for squarefree `q`, `|Θ^Σ_q(Y)| ≤ q(ℓ_λ + c_Θ log q)`.

Canonical definitions (not redefined): `E = Efun`, `F_χ̄ = Fbar` (so `F_{χ₀} = Fbar 1`), `Θ_{q,a} = ThetaQA`,
`S_p = Sp`, `ℓ_λ = ell`, `c_Θ = cTheta`, `Y = Farey.Yb`, `δ_q = Farey.delta`, `c_q(n) = cqZ q n` (M6b, Kluyver form,
`= cq q n` by `cq_kluyver`). New definition: `ThetaSigma` (the paper's `Θ^Σ_q`).

* `sum_ThetaQA_eq`: `Σ_{a∈𝒜_q} Θ_{q,a}(Y) = Θ^Σ_q(Y)` (`Σ_{a∈𝒜_q} e(an/q) = c_q(n)`).
* `lemmaA1`: the core identity, for every `1 ≤ q ≤ Q` (the paper states it for squarefree `q`; for other `q` both
  sides still agree). Proof as in the paper: Lemma 7.1's decomposition `E_arc_decomp` on the core (no gap term),
  `Σ_{a∈𝒜_q} χ̄(a) = φ(q)1_{χ=χ₀}`, `τ(χ₀) = μ(q)`.
* `Elementary.abs_cqZ_prime_pow`: squarefree `q`, `p ∣ q`, `k ≥ 1`: `|c_q(p^k)| = p − 1`.
* `norm_ThetaSigma_le`: `|Θ^Σ_q(Y)| ≤ Σ_{p∣q}(p−1) log p · S_p ≤ q(ℓ_λ + c_Θ log q)` (`Re Y = ν`, `λN ≥ 1`).
No hypothesis (GRH, D1, D2, L11 not used).
-/
import Goldbach.Analytic.ArcBound
import Goldbach.Analytic.CoreIntegrals
import Goldbach.Analytic.GaussOrth
import Goldbach.Elementary.RamanujanSums

open Complex

namespace Goldbach.Elementary

/-- **|c_q(p^k)| = p − 1** for squarefree `q`, `p ∣ q` prime, `k ≥ 1` (paper proof of `lem:A1`). -/
theorem abs_cqZ_prime_pow {q p : ℕ} (hq : Squarefree q) (hp : p ∈ q.primeFactors) {k : ℕ} (hk : 1 ≤ k) :
    |cqZ q (p ^ k)| = (p : ℤ) - 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [cqZ_sqf hq, ← Finset.mul_prod_erase _ _ hp, abs_mul, Finset.abs_prod]
  have h1 : cqZ p (p ^ k) = (p : ℤ) - 1 := by
    rw [cqZ_prime hpp, if_pos (dvd_pow_self p (by omega))]
  have h2 : ∀ p' ∈ q.primeFactors.erase p, |cqZ p' (p ^ k)| = 1 := by
    intro p' hp'
    rw [Finset.mem_erase] at hp'
    have hpp' := Nat.prime_of_mem_primeFactors hp'.2
    have hnd : ¬ p' ∣ p ^ k := by
      intro h
      exact hp'.1 ((Nat.prime_dvd_prime_iff_eq hpp' hpp).1 (hpp'.dvd_of_dvd_pow h))
    rw [cqZ_prime hpp', if_neg hnd, abs_neg, abs_one]
  rw [Finset.prod_congr rfl h2, Finset.prod_const_one, mul_one, h1]
  have : (2 : ℤ) ≤ p := by exact_mod_cast hpp.two_le
  rw [abs_of_nonneg (by linarith)]

end Goldbach.Elementary

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Analytic DirichletCharacter
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt

/-- `Θ^Σ_q(Y) = Σ_{(n,q)>1} Λ(n) c_q(n) e^{−nY}` (paper, `lem:A1`). -/
def ThetaSigma (q : ℕ) (Y : ℂ) : ℂ :=
  ∑' n : ℕ, if n.Coprime q then 0 else (Λ n : ℂ) * (Goldbach.Elementary.cqZ q n : ℂ) * cexp (-((n : ℂ) * Y))

/-- `Σ_{a∈𝒜_q} e(an/q) = c_q(n)` in the `eM` form. -/
theorem sum_eM_coprime {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), eM q (a * n) = (Goldbach.Elementary.cqZ q n : ℂ) := by
  rw [← Goldbach.Elementary.cq_kluyver hq]
  unfold Goldbach.Elementary.cq
  simp_rw [Goldbach.Elementary.eAdd_eq_eM]

/-- `Σ_{a∈𝒜_q} Θ_{q,a}(Y) = Θ^Σ_q(Y)` (`Re Y > 0`). -/
theorem sum_ThetaQA_eq {q : ℕ} (hq : 1 ≤ q) {Y : ℂ} (hY : 0 < Y.re) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), ThetaQA q a Y = ThetaSigma q Y := by
  have hs : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Summable fun n : ℕ =>
      if n.Coprime q then (0 : ℂ) else (Λ n : ℂ) * eM q (a * n) * cexp (-((n : ℂ) * Y)) := by
    intro a _
    have := summable_coef (c := fun n => if n.Coprime q then 0 else eM q (a * n)) (fun n => by
      split_ifs
      · simp
      · exact (norm_eM _ _).le) hY
    refine this.congr fun n => ?_
    split_ifs
    · simp
    · ring
  unfold ThetaQA ThetaSigma
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun n => ?_
  split_ifs with h
  · simp
  · rw [← sum_eM_coprime hq n, Finset.mul_sum, Finset.sum_mul]

/-- `Σ_{a∈𝒜_q} χ̄(a) = φ(q) 1_{χ=χ₀}`. -/
theorem sum_coprime_inv_char {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), χ⁻¹ (a : ZMod q) =
      if χ = 1 then (Nat.totient q : ℂ) else 0 := by
  rw [← sum_inv_mul_char_eq χ 1, sum_zmod_eq_sum_range (fun a => χ⁻¹ a * (1 : DirichletCharacter ℂ q) a),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime b q).2 h), mul_one]
  · rw [MulChar.map_nonunit (1 : DirichletCharacter ℂ q) (by rwa [ZMod.isUnit_iff_coprime]), mul_zero]

/-- **Lemma `lem:A1`, core identity**: for `N ≥ N_*`, `1 ≤ q ≤ Q`, `|β| ≤ δ_q`,
`Σ_{a∈𝒜_q} E(a/q + β) = μ(q) F_{χ₀}(Y) + Θ^Σ_q(Y)`, `Y = ν − 2πiβ`. -/
theorem lemmaA1 {N : ℝ} (hN : Nst ≤ N) {q : ℕ} [NeZero q] (hqQ : q ≤ Qn N) {β : ℝ}
    (hβ : |β| ≤ Farey.delta (Qn N) q) :
    ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Efun N ((a : ℝ) / q + β) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * Fbar (1 : DirichletCharacter ℂ q) (Farey.Yb N β) +
        ThetaSigma q (Farey.Yb N β) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hlamp : 0 < lam * N := by linarith [S1 hN]
  have hQ := S2 hN
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hq0).ne'
  have hYre : 0 < (Farey.Yb N β).re := by rw [Farey.Yb_re]; exact nu_pos_of hlamp
  -- the decomposition at each `a`
  have hdec : ∀ a ∈ (Finset.range q).filter (fun a => a.Coprime q), Efun N ((a : ℝ) / q + β) =
      (Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * Fbar χ (Farey.Yb N β) +
        ThetaQA q a (Farey.Yb N β) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    set x : ℚ := (a : ℚ) / q with hxdef
    have hden : x.den = q := Farey.den_div_of_coprime hq0 ha.2
    have hnum : x.num = a := Farey.num_div_of_coprime hq0 ha.2
    have hx : x ∈ Farey.Fpt (Qn N) := by
      rw [Farey.mem_Fpt, Farey.mem_Fset, hden]
      have hq' : (0 : ℚ) < q := by exact_mod_cast hq0
      have hlt' : (a : ℚ) < q := by exact_mod_cast ha.1
      exact ⟨⟨by positivity, (div_le_one hq').2 hlt'.le, hqQ⟩, (div_lt_one hq').2 hlt'⟩
    have hβ' : |β| ≤ Farey.delta (Qn N) x.den := by rw [hden]; exact hβ
    obtain ⟨h1, h2⟩ := Farey.core_subset_arc hQ hx hβ'
    have h := E_arc_decomp hN hx hden hnum h1 h2
    have hxr : ((x : ℚ) : ℝ) = (a : ℝ) / q := by rw [hxdef]; push_cast; ring
    rw [hxr, if_pos hβ, add_zero] at h
    exact h
  rw [Finset.sum_congr rfl hdec, Finset.sum_add_distrib, sum_ThetaQA_eq (by omega) hYre, ← Finset.mul_sum,
    Finset.sum_comm]
  have hinner : ∀ χ : DirichletCharacter ℂ q,
      ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), χ⁻¹ (a : ZMod q) * tau χ * Fbar χ (Farey.Yb N β) =
        (if χ = 1 then (Nat.totient q : ℂ) else 0) * (tau χ * Fbar χ (Farey.Yb N β)) := by
    intro χ
    rw [← sum_coprime_inv_char χ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hinner, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q), if_pos (Finset.mem_univ _), tau_one]
  field_simp

/-- Weighted form of `norm_tsum_noncoprime_le`: if `|c(p^{k+1})| ≤ p − 1` for `p ∣ q`, then
`|Σ_{(n,q)>1} c(n)Λ(n)e^{−nY}| ≤ Σ_{p∣q} (p−1) log p · S_p` (`Re Y ≥ ν > 0`). -/
theorem norm_tsum_noncoprime_weighted_le {N : ℝ} (hN : 0 < lam * N) {q : ℕ} (hq : q ≠ 0) {c : ℕ → ℂ}
    (hc : ∀ p ∈ q.primeFactors, ∀ k : ℕ, ‖c (p ^ (k + 1))‖ ≤ (p : ℝ) - 1) {Y : ℂ} (hY : nu N ≤ Y.re) :
    ‖∑' n : ℕ, if n.Coprime q then 0 else c n * (Λ n : ℂ) * cexp (-((n : ℂ) * Y))‖ ≤
      ∑ p ∈ q.primeFactors, ((p : ℝ) - 1) * (Real.log p * Sp N p) := by
  have hν := nu_pos_of hN
  set W : ℕ → ℝ := fun n => (n.minFac : ℝ) - 1 with hWdef
  have hW0 : ∀ n, 0 ≤ W n := fun n => by
    simp only [hWdef]; have : (1 : ℝ) ≤ n.minFac := by exact_mod_cast Nat.minFac_pos n
    linarith
  have hminpow : ∀ p k : ℕ, p.Prime → (p ^ (k + 1)).minFac = p := by
    intro p k hp
    have hne : p ^ (k + 1) ≠ 1 := (Nat.one_lt_pow (by omega) hp.one_lt).ne'
    exact (Nat.prime_dvd_prime_iff_eq (Nat.minFac_prime hne) hp).1
      ((Nat.minFac_prime hne).dvd_of_dvd_pow (Nat.minFac_dvd _))
  set G : ℕ → ℝ := fun n => if n.Coprime q then 0 else Λ n * W n * Real.exp (-((n : ℝ) * nu N)) with hGdef
  set F : ℕ → ℂ := fun n => if n.Coprime q then 0 else c n * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)) with hFdef
  have hFG : ∀ n, ‖F n‖ ≤ G n := by
    intro n
    simp only [hFdef, hGdef]
    split_ifs with hcop
    · simp
    · by_cases hΛ : Λ n = 0
      · have hΛc : (Λ n : ℂ) = 0 := by rw [hΛ]; simp
        simp [hΛ, hΛc]
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      have hpq : p ∣ q := by
        by_contra hpq
        exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq))
      have hpmem : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hck := hc p hpmem k'
      have hWp : W (p ^ (k' + 1)) = (p : ℝ) - 1 := by simp only [hWdef, hminpow p k' hp]
      rw [norm_mul, norm_mul, norm_cexp_neg_nat_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, hWp]
      have h1 : Real.exp (-(((p ^ (k' + 1) : ℕ) : ℝ) * Y.re)) ≤ Real.exp (-(((p ^ (k' + 1) : ℕ) : ℝ) * nu N)) :=
        Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg (p ^ (k' + 1)) : (0 : ℝ) ≤ _)])
      have hΛ0 := ArithmeticFunction.vonMangoldt_nonneg (n := p ^ (k' + 1))
      calc ‖c (p ^ (k' + 1))‖ * Λ (p ^ (k' + 1)) * Real.exp (-(((p ^ (k' + 1) : ℕ) : ℝ) * Y.re))
          ≤ ((p : ℝ) - 1) * Λ (p ^ (k' + 1)) * Real.exp (-(((p ^ (k' + 1) : ℕ) : ℝ) * nu N)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hck hΛ0) h1 (Real.exp_pos _).le
              (mul_nonneg (le_trans (norm_nonneg _) hck) hΛ0)
        _ = _ := by ring
  have hG0 : ∀ n, 0 ≤ G n := by
    intro n; simp only [hGdef]; split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hW0 n)) (Real.exp_pos _).le
  have hΛW : ∀ n, Λ n * W n ≤ (n : ℝ) ^ 2 := fun n => by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have hW : W n ≤ n := by
        simp only [hWdef]
        have := Nat.minFac_le h
        have : (n.minFac : ℝ) ≤ n := by exact_mod_cast this
        linarith
      calc Λ n * W n ≤ (n : ℝ) * n := mul_le_mul (vonMangoldt_le_self n) hW (hW0 n) (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ 2 := by ring
  have hGs : Summable G := by
    refine Summable.of_nonneg_of_le hG0 (fun n => ?_) (Real.summable_pow_mul_exp_neg_nat_mul 2 hν)
    simp only [hGdef]
    split_ifs
    · positivity
    · rw [show -nu N * (n : ℝ) = -((n : ℝ) * nu N) by ring]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact hΛW n
  have hFs : Summable fun n => ‖F n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hFG hGs
  refine (norm_tsum_le_tsum_norm hFs).trans ((hFs.tsum_le_tsum hFG hGs).trans (le_of_eq ?_))
  set S := q.primeFactors
  let g : S × ℕ → ℕ := fun x => (x.1 : ℕ) ^ (x.2 + 1)
  have hinj : Function.Injective g := by
    rintro ⟨⟨p, hp⟩, k⟩ ⟨⟨p', hp'⟩, k'⟩ h
    have := Nat.Prime.pow_inj (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hp') h
    obtain ⟨rfl, rfl⟩ := this
    rfl
  have hsupp : Function.support G ⊆ Set.range g := by
    intro n hn
    simp only [Function.mem_support, hGdef] at hn
    split_ifs at hn with hcop
    · exact absurd rfl hn
    · have hΛ : Λ n ≠ 0 := fun h => hn (by rw [h, zero_mul, zero_mul])
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      have hpq : p ∣ q := by
        by_contra hpq
        exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq))
      refine ⟨(⟨p, Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩⟩, k - 1), ?_⟩
      simp only [g]; congr 1; omega
  have hval : ∀ x : S × ℕ, G (g x) = ((x.1 : ℕ) - 1 : ℝ) *
      (Real.log (x.1 : ℕ) * Real.exp (-(((x.1 : ℕ) : ℝ) ^ (x.2 + 1) * nu N))) := by
    rintro ⟨⟨p, hp⟩, k⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq := Nat.dvd_of_mem_primeFactors hp
    have hnc : ¬ (p ^ (k + 1)).Coprime q := by
      intro h
      have h1 : p.Coprime q := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) h
      exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h1 hpq)
    simp only [hGdef, g, hnc, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime hpp, Nat.cast_pow, hWdef, hminpow p k hpp]
    ring
  have hGg : Summable (G ∘ g) := hGs.comp_injective hinj
  rw [← hinj.tsum_eq hsupp]
  have hfib : ∀ b : S, Summable fun k : ℕ => (G ∘ g) (b, k) := fun b => hGg.prod_factor b
  rw [show (∑' c : S × ℕ, G (g c)) = ∑' c : S × ℕ, (G ∘ g) c from rfl, hGg.tsum_prod' hfib, tsum_fintype]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.comp_apply, hval]
  rw [tsum_mul_left, tsum_mul_left]
  rfl

/-- `Σ_{p∈s}(p − 1) ≤ ∏_{p∈s} p − 1` for `p ≥ 1`. -/
theorem sum_sub_one_le_prod_sub_one (s : Finset ℕ) (hs : ∀ p ∈ s, 1 ≤ p) :
    ∑ p ∈ s, ((p : ℝ) - 1) ≤ ∏ p ∈ s, (p : ℝ) - 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs' : ∀ p ∈ s, 1 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
    have h1 := ih hs'
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast hs a (Finset.mem_insert_self a s)
    have hP : (1 : ℝ) ≤ ∏ p ∈ s, (p : ℝ) := Finset.one_le_prod₀ (fun p hp => by exact_mod_cast hs' p hp)
    nlinarith

/-- **Lemma `lem:A1`, bound**: for squarefree `q`, `Re Y = ν`, `λN ≥ 1`: `|Θ^Σ_q(Y)| ≤ q(ℓ_λ + c_Θ log q)`. -/
theorem norm_ThetaSigma_le {N : ℝ} (hN : 1 ≤ lam * N) {q : ℕ} (hq : Squarefree q) {Y : ℂ} (hY : Y.re = nu N) :
    ‖ThetaSigma q Y‖ ≤ q * (ell N + cTheta * Real.log q) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hlamp : 0 < lam * N := by linarith
  have hc : ∀ p ∈ q.primeFactors, ∀ k : ℕ,
      ‖((Goldbach.Elementary.cqZ q (p ^ (k + 1)) : ℤ) : ℂ)‖ ≤ (p : ℝ) - 1 := by
    intro p hp k
    rw [Complex.norm_intCast, ← Int.cast_abs, Goldbach.Elementary.abs_cqZ_prime_pow (k := k + 1) hq hp (by omega)]
    push_cast; exact le_rfl
  have h := norm_tsum_noncoprime_weighted_le hlamp hq0 (c := fun n => ((Goldbach.Elementary.cqZ q n : ℤ) : ℂ))
    hc (Y := Y) hY.ge
  have he : ThetaSigma q Y = ∑' n : ℕ, if n.Coprime q then 0 else
      ((Goldbach.Elementary.cqZ q n : ℤ) : ℂ) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)) := by
    unfold ThetaSigma
    refine tsum_congr fun n => ?_
    split_ifs
    · rfl
    · ring
  rw [he]
  refine h.trans ?_
  have hℓ : 0 ≤ ell N := Real.log_nonneg hN
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hq0)
  have hcT := cTheta_nonneg
  calc ∑ p ∈ q.primeFactors, ((p : ℝ) - 1) * (Real.log p * Sp N p)
      ≤ ∑ p ∈ q.primeFactors, ((p : ℝ) - 1) * (ell N + cTheta * Real.log q) := by
        apply Finset.sum_le_sum
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
          linarith
        apply mul_le_mul_of_nonneg_left _ hp1
        refine (logp_Sp_le hN hpp).trans ?_
        have hlogp : Real.log p ≤ Real.log q :=
          Real.log_le_log (by exact_mod_cast hpp.pos)
            (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.dvd_of_mem_primeFactors hp))
        have : min 1 (cTheta * Real.log p) ≤ cTheta * Real.log q :=
          (min_le_right _ _).trans (mul_le_mul_of_nonneg_left hlogp hcT)
        linarith
    _ = (∑ p ∈ q.primeFactors, ((p : ℝ) - 1)) * (ell N + cTheta * Real.log q) := by rw [Finset.sum_mul]
    _ ≤ (q : ℝ) * (ell N + cTheta * Real.log q) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h1 := sum_sub_one_le_prod_sub_one q.primeFactors
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
        have h2 : ∏ p ∈ q.primeFactors, (p : ℝ) = q := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
        linarith

end

end Goldbach.Analytic.LowOrder
