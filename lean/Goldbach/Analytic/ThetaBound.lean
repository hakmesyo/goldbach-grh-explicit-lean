/-
Faz 5 M5c. Paper §5, Lemma 5.1 (`lem:P3a`, "Character decomposition") and Lemma 5.2(1) (`lem:P3b`(1)).

Definitions (paper §5, as functions of the block size `N`; `ν = 1/(λN)` = `LowOrder.nu`, `ℓ_λ = log(λN)` =
`LowOrder.ell`, `c_Θ = Cert.cTheta`, `Θ^+_q` = `LowOrder.ThetaPlus` of M5b):
* `Sp N p = S_p = ∑_{k≥1} e^{−p^k ν}`, `ThetaAbs N q = Θ^abs_q = ∑_{p∣q} log p · S_p`;
* `ThetaQA q a Y = Θ_{q,a}(Y) = ∑_{(n,q)>1} Λ(n) e(an/q) e^{−nY}`;
* `fGen N α = f(α) = ∑_{n≥1} Λ(n) r^n e(nα)`, `r = e^{−ν}` (paper §2).

Results:
* `logp_Sp_le`: if `λN ≥ 1`, `log p · S_p ≤ ℓ_λ + min(1, c_Θ log p)` for every prime `p` (paper proof of P3a, second
  paragraph). Route for the bound `+1`: with `x = p^{K+1}ν ∈ (1,p]` the paper bounds `G_p(x) = log(x/p) + c₁ log p e^{−x}`
  by a case analysis at the critical points; here the same quantity is bounded directly:
  `log x − log p + log p·c₁e^{−x} ≤ c₁ log x·e^{−x} ≤ c₁(x−1)e^{−x} ≤ c₁/e = 1/(e−1) < 1`, using `c₁e^{−x} < 1`,
  `0 ≤ log x ≤ log p` and `e^x ≥ e·x` (same inequality, shorter proof).
* `ThetaAbs_le_ThetaPlus`: `Θ^abs_q ≤ Θ^+_q` (λN ≥ 1, q ≥ 1).
* `norm_ThetaQA_le_abs`, `norm_ThetaQA_le`: `|Θ_{q,a}(Y)| ≤ Θ^abs_q ≤ Θ^+_q` for `Re Y = ν` (any `a`).
* `P3a_decomp`: for `(a,q) = 1` and `Re Y > 0`,
  `∑_n Λ(n) e(an/q) e^{−nY} = φ(q)^{-1} ∑_χ χ̄(a) τ(χ) f_{χ̄}(Y) + Θ_{q,a}(Y)`; `fGen_arc`: for `α = a/q + β`,
  `f(α) = ∑_n Λ(n) e(an/q) e^{−nY}` with `Y = ν − 2πiβ`; `P3a_main` combines the two (paper's first display).
* `P3b_1`: `|f_χ(Y) − f_{χ*}(Y)| ≤ Θ^abs_q` (`Re Y = ν`), `χ* = χ.primitiveCharacter`.
No hypothesis (GRH, D1, D2, L11 are not used).
-/
import Goldbach.Analytic.GaussSums
import Goldbach.Analytic.LowOrder

open Complex Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert Goldbach.Cert.Sharp Goldbach.Analytic DirichletCharacter
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt

/-! ## Definitions -/

/-- `S_p = ∑_{k ≥ 1} e^{−p^k ν}` (paper §5). -/
def Sp (N : ℝ) (p : ℕ) : ℝ := ∑' k : ℕ, Real.exp (-((p : ℝ) ^ (k + 1) * nu N))

/-- `Θ^abs_q = ∑_{p ∣ q} log p · S_p` (paper §5). -/
def ThetaAbs (N : ℝ) (q : ℕ) : ℝ := ∑ p ∈ q.primeFactors, Real.log p * Sp N p

/-- `Θ_{q,a}(Y) = ∑_{(n,q)>1} Λ(n) e(an/q) e^{−nY}` (paper Lemma 5.1). -/
def ThetaQA (q a : ℕ) (Y : ℂ) : ℂ :=
  ∑' n : ℕ, if n.Coprime q then 0 else (Λ n : ℂ) * eM q (a * n) * cexp (-((n : ℂ) * Y))

/-- `f(α) = ∑_{n ≥ 1} Λ(n) r^n e(nα)`, `r = e^{−ν}` (paper §2). -/
def fGen (N α : ℝ) : ℂ :=
  ∑' n : ℕ, (Λ n : ℂ) * (Real.exp (-((n : ℝ) * nu N)) : ℂ) * cexp (2 * Real.pi * I * (n : ℂ) * (α : ℂ))

/-! ## `log p · S_p ≤ ℓ_λ + min(1, c_Θ log p)` -/

lemma nu_pos_of {N : ℝ} (hN : 0 < lam * N) : 0 < nu N := by unfold nu; positivity

/-- **P3a, second paragraph**: if `λN ≥ 1`, then `log p · S_p ≤ ℓ_λ + min(1, c_Θ log p)` for every prime `p`. -/
theorem logp_Sp_le {N : ℝ} (hN : 1 ≤ lam * N) {p : ℕ} (hp : p.Prime) :
    Real.log p * Sp N p ≤ ell N + min 1 (cTheta * Real.log p) := by
  set P : ℝ := (p : ℝ) with hPdef
  have hP2 : (2 : ℝ) ≤ P := by simp only [hPdef]; exact_mod_cast hp.two_le
  have hP0 : 0 < P := by linarith
  set lp := Real.log P with hlpdef
  have hlp : 0 < lp := Real.log_pos (by linarith)
  set M := lam * N with hMdef
  have hM : 0 < M := by linarith
  have hν : nu N = 1 / M := rfl
  have hνpos : 0 < nu N := by rw [hν]; positivity
  set ℓ := ell N with hℓdef
  have hℓ : ℓ = Real.log M := rfl
  have hℓ0 : 0 ≤ ℓ := by rw [hℓ]; exact Real.log_nonneg hN
  set K := ⌊ℓ / lp⌋₊ with hKdef
  have hK1 : (K : ℝ) * lp ≤ ℓ := by
    have := Nat.floor_le (div_nonneg hℓ0 hlp.le); rwa [le_div_iff₀ hlp] at this
  have hK2 : ℓ < ((K : ℝ) + 1) * lp := by
    have := Nat.lt_floor_add_one (ℓ / lp); rwa [div_lt_iff₀ hlp] at this
  have hPK : P ^ K ≤ M := by
    rw [← Real.exp_log hM, ← Real.exp_log (pow_pos hP0 K), Real.log_pow, ← hℓ]
    exact Real.exp_le_exp.2 hK1
  have hPK1 : M < P ^ (K + 1) := by
    rw [← Real.exp_log hM, ← Real.exp_log (pow_pos hP0 (K + 1)), Real.log_pow, ← hℓ]
    push_cast; exact Real.exp_lt_exp.2 hK2
  set x := P ^ (K + 1) * nu N with hxdef
  have hx1 : 1 < x := by rw [hxdef, hν, mul_one_div, one_lt_div hM]; exact hPK1
  have hx0 : 0 < x := by linarith
  have hxP : x ≤ P := by
    rw [hxdef, hν, mul_one_div, div_le_iff₀ hM, pow_succ]
    calc P ^ K * P ≤ M * P := mul_le_mul_of_nonneg_right hPK hP0.le
      _ = P * M := mul_comm _ _
  set f : ℕ → ℝ := fun k => Real.exp (-((p : ℝ) ^ (k + 1) * nu N)) with hfdef
  have htail : ∀ j : ℕ, f (j + K) = Real.exp (-(x * P ^ j)) := by
    intro j; simp only [hfdef, hxdef]; congr 2
    rw [show j + K + 1 = (K + 1) + j by ring, pow_add]; ring
  have hPj : ∀ j : ℕ, (2 : ℝ) ^ j ≤ P ^ j := fun j => pow_le_pow_left₀ (by norm_num) hP2 j
  have hPjpos : ∀ j : ℕ, 0 < P ^ j := fun j => pow_pos hP0 j
  -- bound (A): `e^{−x p^j} ≤ e^{−2^j}`
  have hA : ∀ j : ℕ, f (j + K) ≤ Real.exp (-(2 : ℝ) ^ j) := by
    intro j; rw [htail]; apply Real.exp_le_exp.2
    have : (2 : ℝ) ^ j ≤ x * P ^ j := by
      calc (2 : ℝ) ^ j ≤ P ^ j := hPj j
        _ = 1 * P ^ j := (one_mul _).symm
        _ ≤ x * P ^ j := mul_le_mul_of_nonneg_right hx1.le (hPjpos j).le
    linarith
  -- bound (B): `e^{−x p^j} ≤ e^{−x} u^j`, `u = e^{−1}`
  set u := Real.exp (-1) with hudef
  have hu0 : 0 ≤ u := (Real.exp_pos _).le
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hu_half : u < 1 / 2 := by
    rw [hudef, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hu1 : u < 1 := by linarith
  have hB : ∀ j : ℕ, f (j + K) ≤ Real.exp (-x) * u ^ j := by
    intro j
    rw [htail, hudef, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h2j : (j : ℝ) + 1 ≤ 2 ^ j := by
      have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
      exact_mod_cast this
    have : x + j ≤ x * P ^ j := by
      calc x + j ≤ x * ((j : ℝ) + 1) := by nlinarith
        _ ≤ x * 2 ^ j := mul_le_mul_of_nonneg_left h2j hx0.le
        _ ≤ x * P ^ j := mul_le_mul_of_nonneg_left (hPj j) hx0.le
    linarith
  have hsumB : Summable (fun j : ℕ => Real.exp (-x) * u ^ j) :=
    (summable_geometric_of_lt_one hu0 hu1).mul_left _
  have hf0 : ∀ k, 0 ≤ f k := fun k => (Real.exp_pos _).le
  have hsumtail : Summable (fun j => f (j + K)) :=
    Summable.of_nonneg_of_le (fun j => hf0 _) hB hsumB
  have hsum : Summable f := (summable_nat_add_iff K).1 hsumtail
  have hsplit : Sp N p = ∑ k ∈ range K, f k + ∑' j, f (j + K) := (hsum.sum_add_tsum_nat_add K).symm
  have hpre : ∑ k ∈ range K, f k ≤ K := by
    calc ∑ k ∈ range K, f k ≤ ∑ _k ∈ range K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          simp only [hfdef]; rw [Real.exp_le_one_iff]
          have : 0 ≤ (p : ℝ) ^ (k + 1) * nu N := by positivity
          linarith
      _ = K := by simp
  have hTA : ∑' j, f (j + K) ≤ cTheta := by
    unfold cTheta; exact hsumtail.tsum_le_tsum hA cTheta_summable
  have hTB : ∑' j, f (j + K) ≤ Real.exp (-x) / (1 - u) := by
    calc ∑' j, f (j + K) ≤ ∑' j : ℕ, Real.exp (-x) * u ^ j := hsumtail.tsum_le_tsum hB hsumB
      _ = Real.exp (-x) / (1 - u) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hu0 hu1, div_eq_mul_inv]
  have hT0 : 0 ≤ ∑' j, f (j + K) := tsum_nonneg fun j => hf0 _
  rw [hsplit, ← min_add_add_left]
  refine le_min ?_ ?_
  · -- `+1`
    have hlogx : ((K : ℝ) + 1) * lp = Real.log x + ℓ := by
      rw [hxdef, hν, Real.log_mul (pow_pos hP0 _).ne' (by positivity), Real.log_pow, one_div,
        Real.log_inv, hℓ]
      push_cast; ring
    have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlxP : Real.log x ≤ lp := Real.log_le_log hx0 hxP
    have hlx1 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    set E := Real.exp (-x) with hEdef
    have hE0 : 0 < E := Real.exp_pos _
    have hEu : E ≤ u := Real.exp_le_exp.2 (by linarith)
    have hEx : E * x ≤ u := by
      have h1 : x ≤ Real.exp (x - 1) := by have := Real.add_one_le_exp (x - 1); linarith
      calc E * x ≤ E * Real.exp (x - 1) := mul_le_mul_of_nonneg_left h1 hE0.le
        _ = u := by rw [hEdef, hudef, ← Real.exp_add]; ring_nf
    have h1u : 0 < 1 - u := by linarith
    set c := E / (1 - u) with hcdef
    have hc1 : c < 1 := by rw [hcdef, div_lt_one h1u]; linarith
    have hc0 : 0 ≤ c := div_nonneg hE0.le h1u.le
    -- main inequality: `K lp + lp c ≤ ℓ + 1`
    have hKlp : (K : ℝ) * lp = Real.log x + ℓ - lp := by linarith
    have hkey : Real.log x - lp + lp * c ≤ 1 := by
      have s1 : lp * (c - 1) ≤ Real.log x * (c - 1) :=
        mul_le_mul_of_nonpos_right hlxP (by linarith)
      have s2 : Real.log x * c ≤ (x - 1) * c := mul_le_mul_of_nonneg_right hlx1 hc0
      have s3 : (x - 1) * c ≤ u / (1 - u) := by
        rw [hcdef, ← mul_div_assoc, div_le_div_iff_of_pos_right h1u]
        nlinarith
      have s4 : u / (1 - u) < 1 := by rw [div_lt_one h1u]; linarith
      nlinarith
    calc lp * (∑ k ∈ range K, f k + ∑' j, f (j + K))
        ≤ lp * (K + E / (1 - u)) := mul_le_mul_of_nonneg_left (add_le_add hpre hTB) hlp.le
      _ = (K : ℝ) * lp + lp * c := by rw [hcdef]; ring
      _ ≤ ℓ + 1 := by rw [hKlp]; linarith
  · -- `+ c_Θ log p`
    calc lp * (∑ k ∈ range K, f k + ∑' j, f (j + K))
        ≤ lp * (K + cTheta) := mul_le_mul_of_nonneg_left (add_le_add hpre hTA) hlp.le
      _ = (K : ℝ) * lp + cTheta * lp := by ring
      _ ≤ ℓ + cTheta * lp := by linarith

/-- **P3a, last sentence**: if `λN ≥ 1`, then `Θ^abs_q ≤ Θ^+_q` (`q ≥ 1`). -/
theorem ThetaAbs_le_ThetaPlus {N : ℝ} (hN : 1 ≤ lam * N) {q : ℕ} (hq : q ≠ 0) :
    ThetaAbs N q ≤ ThetaPlus N q := by
  unfold ThetaAbs ThetaPlus
  have h1 : ∑ p ∈ q.primeFactors, Real.log p * Sp N p ≤
      ∑ p ∈ q.primeFactors, (ell N + min 1 (cTheta * Real.log p)) :=
    Finset.sum_le_sum fun p hp => logp_Sp_le hN (Nat.prime_of_mem_primeFactors hp)
  refine h1.trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← cardDistinctFactors_eq_card_primeFactors]
  gcongr
  have hlog : ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
    rw [← Real.log_prod (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos; positivity)]
    apply Real.log_le_log
    · exact Finset.prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq) (Nat.prod_primeFactors_dvd q)
      rw [← Nat.cast_prod]; exact_mod_cast this
  refine le_min ?_ ?_
  · calc ∑ p ∈ q.primeFactors, min 1 (cTheta * Real.log p) ≤ ∑ _p ∈ q.primeFactors, (1 : ℝ) :=
          Finset.sum_le_sum fun p _ => min_le_left _ _
      _ = (ω q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, cardDistinctFactors_eq_card_primeFactors]
  · calc ∑ p ∈ q.primeFactors, min 1 (cTheta * Real.log p)
        ≤ ∑ p ∈ q.primeFactors, cTheta * Real.log p := Finset.sum_le_sum fun p _ => min_le_right _ _
      _ = cTheta * ∑ p ∈ q.primeFactors, Real.log p := by rw [Finset.mul_sum]
      _ ≤ cTheta * Real.log q := mul_le_mul_of_nonneg_left hlog cTheta_nonneg

/-! ## Summability and the `(n,q) > 1` part -/

lemma norm_cexp_neg_nat_mul (n : ℕ) (Y : ℂ) : ‖cexp (-((n : ℂ) * Y))‖ = Real.exp (-((n : ℝ) * Y.re)) := by
  rw [Complex.norm_exp]; simp

lemma vonMangoldt_le_self (n : ℕ) : Λ n ≤ (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))

/-- A series `∑ F(n)` with `|F(n)| ≤ Λ(n) e^{−n Re Y}`, `Re Y > 0`, converges absolutely. -/
lemma summable_of_norm_le_vonMangoldt {F : ℕ → ℂ} {σ : ℝ} (hσ : 0 < σ)
    (hF : ∀ n, ‖F n‖ ≤ Λ n * Real.exp (-((n : ℝ) * σ))) : Summable fun n => ‖F n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((Real.summable_pow_mul_exp_neg_nat_mul 1 hσ))
  refine (hF n).trans ?_
  rw [pow_one, show -σ * (n : ℝ) = -((n : ℝ) * σ) by ring]
  exact mul_le_mul_of_nonneg_right (vonMangoldt_le_self n) (Real.exp_pos _).le

lemma norm_eM (M b : ℕ) : ‖eM M b‖ = 1 := by
  unfold eM
  have : 2 * (Real.pi : ℂ) * I * (b : ℂ) / (M : ℂ) = ((2 * Real.pi * b / M : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-- For coefficients `|c(n)| ≤ 1` and `Re Y ≥ ν > 0`:
`|∑_{(n,q)>1} c(n) Λ(n) e^{−nY}| ≤ Θ^abs_q`. -/
theorem norm_tsum_noncoprime_le {N : ℝ} (hN : 0 < lam * N) {q : ℕ} (hq : q ≠ 0) {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) {Y : ℂ} (hY : nu N ≤ Y.re) :
    ‖∑' n : ℕ, if n.Coprime q then 0 else c n * (Λ n : ℂ) * cexp (-((n : ℂ) * Y))‖ ≤ ThetaAbs N q := by
  have hν := nu_pos_of hN
  set G : ℕ → ℝ := fun n => if n.Coprime q then 0 else Λ n * Real.exp (-((n : ℝ) * nu N)) with hGdef
  set F : ℕ → ℂ := fun n => if n.Coprime q then 0 else c n * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)) with hFdef
  have hFG : ∀ n, ‖F n‖ ≤ G n := by
    intro n
    simp only [hFdef, hGdef]
    split_ifs
    · simp
    · rw [norm_mul, norm_mul, norm_cexp_neg_nat_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have h1 : Real.exp (-((n : ℝ) * Y.re)) ≤ Real.exp (-((n : ℝ) * nu N)) :=
        Real.exp_le_exp.2 (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      calc ‖c n‖ * Λ n * Real.exp (-((n : ℝ) * Y.re)) ≤ 1 * Λ n * Real.exp (-((n : ℝ) * nu N)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hc n) ArithmeticFunction.vonMangoldt_nonneg) h1
              (Real.exp_pos _).le (by linarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)])
        _ = _ := by ring
  have hG0 : ∀ n, 0 ≤ G n := by
    intro n; simp only [hGdef]; split_ifs
    · exact le_rfl
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
  have hGs : Summable G := by
    have := summable_of_norm_le_vonMangoldt (F := fun n => (G n : ℂ)) hν (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hG0 n)]
      simp only [hGdef]; split_ifs
      · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
      · exact le_rfl)
    simpa [Real.norm_eq_abs, abs_of_nonneg (hG0 _)] using this
  have hFs : Summable fun n => ‖F n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hFG hGs
  refine (norm_tsum_le_tsum_norm hFs).trans ((hFs.tsum_le_tsum hFG hGs).trans (le_of_eq ?_))
  -- `∑' G = ∑_{p ∣ q} log p · S_p`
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
    · have hΛ : Λ n ≠ 0 := fun h => hn (by rw [h, zero_mul])
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 (ArithmeticFunction.vonMangoldt_ne_zero_iff.1 hΛ)
      have hpq : p ∣ q := by
        by_contra hpq
        exact hcop (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpq))
      refine ⟨(⟨p, Nat.mem_primeFactors.2 ⟨hp, hpq, hq⟩⟩, k - 1), ?_⟩
      simp only [g]; congr 1; omega
  have hval : ∀ x : S × ℕ, G (g x) = Real.log (x.1 : ℕ) * Real.exp (-(((x.1 : ℕ) : ℝ) ^ (x.2 + 1) * nu N)) := by
    rintro ⟨⟨p, hp⟩, k⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpq := Nat.dvd_of_mem_primeFactors hp
    have hnc : ¬ (p ^ (k + 1)).Coprime q := by
      intro h
      have h1 : p.Coprime q := Nat.Coprime.coprime_dvd_left (dvd_pow_self p (Nat.succ_ne_zero k)) h
      exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h1 hpq)
    simp only [hGdef, g, hnc, ↓reduceIte, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
      ArithmeticFunction.vonMangoldt_apply_prime hpp, Nat.cast_pow]
  have hGg : Summable (G ∘ g) := hGs.comp_injective hinj
  rw [← hinj.tsum_eq hsupp]
  have hfib : ∀ b : S, Summable fun k : ℕ => (G ∘ g) (b, k) := fun b => hGg.prod_factor b
  rw [show (∑' c : S × ℕ, G (g c)) = ∑' c : S × ℕ, (G ∘ g) c from rfl, hGg.tsum_prod' hfib, tsum_fintype]
  unfold ThetaAbs
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Function.comp_apply, hval]
  rw [tsum_mul_left]
  rfl

/-- **P3a**: `|Θ_{q,a}(Y)| ≤ Θ^abs_q` for `Re Y = ν` (`q ≥ 1`, any `a`). -/
theorem norm_ThetaQA_le_abs {N : ℝ} (hN : 0 < lam * N) {q : ℕ} (hq : q ≠ 0) (a : ℕ) {Y : ℂ}
    (hY : Y.re = nu N) : ‖ThetaQA q a Y‖ ≤ ThetaAbs N q := by
  have h := norm_tsum_noncoprime_le hN hq (c := fun n => eM q (a * n)) (fun n => (norm_eM _ _).le)
    (Y := Y) hY.ge
  have he : ThetaQA q a Y = ∑' n : ℕ, if n.Coprime q then 0 else
      eM q (a * n) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)) := by
    unfold ThetaQA
    refine tsum_congr fun n => ?_
    split_ifs
    · rfl
    · ring
  rw [he]; exact h

/-- **P3a**: `|Θ_{q,a}(Y)| ≤ Θ^+_q` for `Re Y = ν` and `λN ≥ 1`. -/
theorem norm_ThetaQA_le {N : ℝ} (hN : 1 ≤ lam * N) {q : ℕ} (hq : q ≠ 0) (a : ℕ) {Y : ℂ}
    (hY : Y.re = nu N) : ‖ThetaQA q a Y‖ ≤ ThetaPlus N q :=
  (norm_ThetaQA_le_abs (by linarith) hq a hY).trans (ThetaAbs_le_ThetaPlus hN hq)

/-! ## The character decomposition -/

lemma summable_coef {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) {Y : ℂ} (hY : 0 < Y.re) :
    Summable fun n : ℕ => c n * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)) := by
  refine Summable.of_norm (summable_of_norm_le_vonMangoldt hY fun n => ?_)
  rw [norm_mul, norm_mul, norm_cexp_neg_nat_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  calc ‖c n‖ * Λ n * Real.exp (-((n : ℝ) * Y.re)) ≤ 1 * Λ n * Real.exp (-((n : ℝ) * Y.re)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hc n) ArithmeticFunction.vonMangoldt_nonneg)
          (Real.exp_pos _).le
    _ = _ := by ring

/-- **Lemma 5.1 (P3a), decomposition**: for `q ≥ 1`, `(a,q) = 1`, `Re Y > 0`,
`∑_n Λ(n) e(an/q) e^{−nY} = φ(q)^{-1} ∑_{χ mod q} χ̄(a) τ(χ) f_{χ̄}(Y) + Θ_{q,a}(Y)`. -/
theorem P3a_decomp {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) {Y : ℂ} (hY : 0 < Y.re) :
    ∑' n : ℕ, (Λ n : ℂ) * eM q (a * n) * cexp (-((n : ℂ) * Y)) =
      (Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * fchi χ⁻¹ Y +
        ThetaQA q a Y := by
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  -- each `f_{χ̄}` series converges
  have hs : ∀ χ : DirichletCharacter ℂ q, Summable fun n : ℕ =>
      χ⁻¹ (a : ZMod q) * tau χ * (χ⁻¹ (n : ZMod q) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y))) := fun χ =>
    (summable_coef (fun n => DirichletCharacter.norm_le_one χ⁻¹ _) hY).mul_left _
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ * fchi χ⁻¹ Y =
      ∑' n : ℕ, if n.Coprime q then (Nat.totient q : ℂ) * (eM q (a * n) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)))
        else 0 := by
    unfold fchi
    simp only [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun χ _ => hs χ)]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · have hu : (a * n).Coprime q := Nat.coprime_mul_iff_left.2 ⟨ha, hn⟩
      have h := sum_inv_mul_tau_nat (N := q) hu
      push_cast at h
      calc ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ *
            (χ⁻¹ (n : ZMod q) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)))
          = (∑ χ : DirichletCharacter ℂ q, χ⁻¹ ((a : ZMod q) * (n : ZMod q)) * tau χ) *
              ((Λ n : ℂ) * cexp (-((n : ℂ) * Y))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun χ _ => ?_; rw [map_mul]; ring
        _ = _ := by rw [h]; ring
    · have hnu : ¬ IsUnit (n : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      refine Finset.sum_eq_zero fun χ _ => ?_
      rw [MulChar.map_nonunit _ hnu]; ring
  have hc1 : Summable fun n : ℕ => if n.Coprime q then eM q (a * n) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y))
      else 0 := by
    have := summable_coef (c := fun n => if n.Coprime q then eM q (a * n) else 0) (fun n => by
      split_ifs
      · exact (norm_eM _ _).le
      · simp) hY
    refine this.congr fun n => ?_
    split_ifs <;> simp
  have hc2 : Summable fun n : ℕ => if n.Coprime q then 0 else (Λ n : ℂ) * eM q (a * n) *
      cexp (-((n : ℂ) * Y)) := by
    have := summable_coef (c := fun n => if n.Coprime q then 0 else eM q (a * n)) (fun n => by
      split_ifs
      · simp
      · exact (norm_eM _ _).le) hY
    refine this.congr fun n => ?_
    split_ifs
    · simp
    · ring
  rw [hsum]
  have hmul : (Nat.totient q : ℂ)⁻¹ * ∑' n : ℕ, (if n.Coprime q then (Nat.totient q : ℂ) *
      (eM q (a * n) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y))) else 0) =
      ∑' n : ℕ, if n.Coprime q then eM q (a * n) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)) else 0 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    split_ifs
    · field_simp
    · simp
  rw [hmul, ThetaQA, ← hc1.tsum_add hc2]
  refine tsum_congr fun n => ?_
  split_ifs <;> ring

/-- `f(a/q + β) = ∑_n Λ(n) e(an/q) e^{−nY}` with `Y = ν − 2πiβ` (paper proof of P3a, first line). -/
theorem fGen_arc (N : ℝ) {q : ℕ} (hq : q ≠ 0) (a : ℕ) (β : ℝ) :
    fGen N ((a : ℝ) / q + β) = ∑' n : ℕ, (Λ n : ℂ) * eM q (a * n) *
      cexp (-((n : ℂ) * ((nu N : ℂ) - 2 * Real.pi * I * β))) := by
  unfold fGen
  refine tsum_congr fun n => ?_
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have key : ((Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) *
      cexp (2 * Real.pi * I * (n : ℂ) * (((a : ℝ) / q + β : ℝ) : ℂ)) =
      eM q (a * n) * cexp (-((n : ℂ) * ((nu N : ℂ) - 2 * Real.pi * I * β))) := by
    unfold eM
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [mul_assoc, key, ← mul_assoc]

/-- **Lemma 5.1 (P3a)**, the paper's first display: for `q ≥ 1`, `(a,q) = 1`, `β ∈ ℝ`, `Y = ν − 2πiβ`, `ν > 0`:
`f(a/q + β) = φ(q)^{-1} ∑_χ χ̄(a) τ(χ) f_{χ̄}(Y) + Θ_{q,a}(Y)`. -/
theorem P3a_main {N : ℝ} (hN : 0 < lam * N) {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) (β : ℝ) :
    fGen N ((a : ℝ) / q + β) =
      (Nat.totient q : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * tau χ *
          fchi χ⁻¹ ((nu N : ℂ) - 2 * Real.pi * I * β) +
        ThetaQA q a ((nu N : ℂ) - 2 * Real.pi * I * β) := by
  rw [fGen_arc N (NeZero.ne q)]
  refine P3a_decomp ha ?_
  simp [nu_pos_of hN]

/-! ## P3b(1) -/

/-- **P3b(1)**: `|f_χ(Y) − f_{χ*}(Y)| ≤ Θ^abs_q` for `Re Y = ν` (`χ* = χ.primitiveCharacter`). -/
theorem P3b_1 {N : ℝ} (hN : 0 < lam * N) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {Y : ℂ}
    (hY : Y.re = nu N) :
    ‖fchi χ Y - fchi χ.primitiveCharacter Y‖ ≤ ThetaAbs N q := by
  have hYpos : 0 < Y.re := by rw [hY]; exact nu_pos_of hN
  have h1 := summable_coef (fun n => DirichletCharacter.norm_le_one χ (n : ZMod q)) hYpos
  have h2 := summable_coef (fun n => DirichletCharacter.norm_le_one χ.primitiveCharacter
    (n : ZMod χ.conductor)) hYpos
  have hdiff : fchi χ Y - fchi χ.primitiveCharacter Y = ∑' n : ℕ, if n.Coprime q then 0 else
      (-(χ.primitiveCharacter (n : ZMod χ.conductor))) * (Λ n : ℂ) * cexp (-((n : ℂ) * Y)) := by
    unfold fchi
    rw [← h1.tsum_sub h2]
    refine tsum_congr fun n => ?_
    have hv : χ (n : ZMod q) = if n.Coprime q then χ.primitiveCharacter (n : ZMod χ.conductor) else 0 := by
      conv_lhs => rw [← changeLevel_primitiveCharacter χ]
      exact changeLevel_natCast _ _ n
    rw [hv]
    split_ifs <;> ring
  rw [hdiff]
  exact norm_tsum_noncoprime_le hN (NeZero.ne q) (fun n => by
    rw [norm_neg]; exact DirichletCharacter.norm_le_one _ _) hY.ge

end

end Goldbach.Analytic.LowOrder
