import Mathlib
import Goldbach.Cert.EulerProducts

/-!
# Singular series and the twin prime constant (Phase 5, step 3) — Lemma P5 of `lemmas_4b.md`

Paper source: `code/notes/lemmas_4b.md` (Revision 1), §0 Conventions and Lemma P5.

* §0: `C₂ = ∏_{p≥3} (1 − (p−1)^{−2})` (OEIS A005597 normalisation) and, for `n ≥ 1`,
  `𝔖(n) = 2C₂ ∏_{p∣n, p>2} (p−1)/(p−2)` if `n` is even, `𝔖(n) = 0` if `n` is odd.
* P5(b): for even `n`, `𝔖(n) ≥ 2C₂`.
* P5(c): for every integer `P ≥ 2`, `C₂ ≥ (1 − 1/P) ∏_{3≤p≤P} (1 − (p−1)^{−2})`
  (the paper states it for `2C₂`; the factor 2 cancels).

Lean definitions.
* `C2` is the (unconditional) infinite product `∏' n : ℕ, c2Factor n`, where `c2Factor n` is
  `1 − 1/(n−1)^2` at primes `n ≥ 3` and `1` elsewhere — the Euler product of the paper.
  Its value is the infimum of the finite partial products (`hasProd_C2`), and it is the limit of the
  partial products `∏_{n<P} c2Factor n` (`tendsto_C2`).
* `singSeries n` is the closed form of §0 (the definition of `𝔖(n)` used in P5(b), P7). For `n = 0`
  the formula gives `2C₂` (empty product); `n = 0` never enters (`V(N)` sums over `n ≥ 1`, and its
  `n = 0` term vanishes, `Elementary/Chebyshev.lean`).
* P5(a) (Ramanujan-sum series `Σ_q μ²(q)φ(q)^{−2}c_q(n) = 𝔖(n)`) is **not** formalised here; it is
  used only in P4b (inside Proposition K̄*), not in P7.

The link to step 2a: `C2mP P` (`Cert/EulerProducts.lean`) is the finite lower bound of P5(c); at
`P = 10^4` it is `≥ 165025569918963/250000000000000` (`C2m_ge`), hence `C₂ ≥ C2mP 10000 > 0`
(`C2mP_le_C2`, `C2m_le_C2`, `C2_pos`). This closes the open item "`C₂⁻ ≤ C₂` only on paper"
(limits.md L4, `TheoremA.lean` docstring).
-/

namespace Goldbach.Elementary

open Finset Real Filter Topology

/-- The factor of the twin prime constant at `n`: `1 − 1/(n−1)^2` if `n` is a prime `≥ 3`, else `1`. -/
noncomputable def c2Factor (n : ℕ) : ℝ :=
  if n.Prime ∧ 3 ≤ n then 1 - 1 / ((n : ℝ) - 1) ^ 2 else 1

/-- **Twin prime constant** (lemmas_4b §0): `C₂ = ∏_{p≥3} (1 − (p−1)^{−2})`, as the unconditional
infinite product (`tprod`) over `ℕ` of `c2Factor` (factor `1` at non-primes and at `2`). -/
noncomputable def C2 : ℝ := ∏' n : ℕ, c2Factor n

/-- `1 − 1/(x−1)² ∈ [3/4, 1]` for real `x ≥ 3`. -/
theorem one_sub_inv_sq_bounds {x : ℝ} (hx : 3 ≤ x) :
    3 / 4 ≤ 1 - 1 / (x - 1) ^ 2 ∧ 1 - 1 / (x - 1) ^ 2 ≤ 1 := by
  have h4 : (4 : ℝ) ≤ (x - 1) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (x - 1) ^ 2 := by linarith
  constructor
  · have : 1 / (x - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  · have : 0 ≤ 1 / (x - 1) ^ 2 := by positivity
    linarith

theorem c2Factor_pos (n : ℕ) : 0 < c2Factor n := by
  unfold c2Factor
  split_ifs with h
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h.2
    linarith [(one_sub_inv_sq_bounds h3).1]
  · norm_num

theorem c2Factor_le_one (n : ℕ) : c2Factor n ≤ 1 := by
  unfold c2Factor
  split_ifs with h
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h.2
    exact (one_sub_inv_sq_bounds h3).2
  · exact le_rfl

/-- The finite partial products of `C₂` decrease along inclusion of finite sets. -/
theorem c2_partial_antitone : Antitone (fun s : Finset ℕ => ∏ n ∈ s, c2Factor n) := by
  intro s t hst
  exact Cert.prod_superset_le_prod c2Factor hst (fun i _ => (c2Factor_pos i).le)
    (fun i _ => c2Factor_le_one i)

/-- **Euler product, existence.** `∏ c2Factor` converges (unconditionally) to the infimum of its finite
partial products. -/
theorem hasProd_C2 : HasProd c2Factor (⨅ s : Finset ℕ, ∏ n ∈ s, c2Factor n) := by
  have hbdd : BddBelow (Set.range (fun s : Finset ℕ => ∏ n ∈ s, c2Factor n)) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg (fun i _ => (c2Factor_pos i).le)⟩
  exact tendsto_atTop_ciInf c2_partial_antitone hbdd

theorem C2_eq_iInf : C2 = ⨅ s : Finset ℕ, ∏ n ∈ s, c2Factor n := hasProd_C2.tprod_eq

/-- `C₂` is the limit of the partial products `∏_{n<P} c2Factor n = ∏_{3≤p<P} (1 − (p−1)^{−2})`. -/
theorem tendsto_C2 :
    Tendsto (fun P : ℕ => ∏ n ∈ range P, c2Factor n) atTop (𝓝 C2) := by
  rw [C2_eq_iInf]; exact hasProd_C2.tendsto_prod_nat

theorem C2_le_partial (s : Finset ℕ) : C2 ≤ ∏ n ∈ s, c2Factor n := by
  rw [C2_eq_iInf]
  exact ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact Finset.prod_nonneg (fun i _ => (c2Factor_pos i).le)⟩ s

theorem C2_le_one : C2 ≤ 1 := by
  simpa using C2_le_partial ∅

/-- Telescoping (P5(c) step 3): for `P ≥ 2`, `M ≥ P`,
`∏_{P<n≤M} (1 − 1/(n−1)²) = (P−1)M / (P(M−1))`. -/
theorem tele_prod {P : ℕ} (hP : 2 ≤ P) :
    ∀ M : ℕ, P ≤ M → ∏ n ∈ Ioc P M, (1 - 1 / ((n : ℝ) - 1) ^ 2) =
      ((P : ℝ) - 1) * M / ((P : ℝ) * ((M : ℝ) - 1)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.prod_empty]
    have h1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
    field_simp
  | succ M hPM ih =>
    rw [Finset.prod_Ioc_succ_top hPM, ih]
    have h1 : (2 : ℝ) ≤ M := by exact_mod_cast (le_trans hP hPM)
    have h2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
    have hM1 : (M : ℝ) - 1 ≠ 0 := by linarith
    have hM0 : (M : ℝ) ≠ 0 := by linarith
    have hP0 : (P : ℝ) ≠ 0 := by linarith
    push_cast
    have hMM : ((M : ℝ) + 1 - 1) = M := by ring
    rw [hMM]
    field_simp
    ring

/-- P5(c) step 2–3: the factors at `n > P` contribute at least `1 − 1/P`. -/
theorem tail_ge {P : ℕ} (hP : 2 ≤ P) (s : Finset ℕ) :
    1 - 1 / (P : ℝ) ≤ ∏ n ∈ s.filter (fun n => ¬ n ≤ P), c2Factor n := by
  set M := max P (s.sup id)
  have hPM : P ≤ M := le_max_left _ _
  have hsub : s.filter (fun n => ¬ n ≤ P) ⊆ Ioc P M := by
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_Ioc]
    refine ⟨by omega, le_trans ?_ (le_max_right _ _)⟩
    exact Finset.le_sup (f := id) hn.1
  have hge : ∀ n ∈ Ioc P M, (1 - 1 / ((n : ℝ) - 1) ^ 2) ≤ c2Factor n := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    unfold c2Factor
    split_ifs with h
    · exact le_rfl
    · exact (one_sub_inv_sq_bounds h3).2
  have hnn : ∀ n ∈ Ioc P M, 0 ≤ 1 - 1 / ((n : ℝ) - 1) ^ 2 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith [(one_sub_inv_sq_bounds h3).1]
  have hle1 : ∀ n ∈ Ioc P M, 1 - 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    exact (one_sub_inv_sq_bounds h3).2
  calc 1 - 1 / (P : ℝ)
      ≤ ((P : ℝ) - 1) * M / ((P : ℝ) * ((M : ℝ) - 1)) := by
        have h2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
        have hM : (P : ℝ) ≤ M := by exact_mod_cast hPM
        rw [le_div_iff₀ (by nlinarith)]
        have : (1 - 1 / (P : ℝ)) * ((P : ℝ) * ((M : ℝ) - 1)) = ((P : ℝ) - 1) * ((M : ℝ) - 1) := by
          field_simp
        rw [this]
        nlinarith
    _ = ∏ n ∈ Ioc P M, (1 - 1 / ((n : ℝ) - 1) ^ 2) := (tele_prod hP M hPM).symm
    _ ≤ ∏ n ∈ s.filter (fun n => ¬ n ≤ P), (1 - 1 / ((n : ℝ) - 1) ^ 2) :=
        Cert.prod_superset_le_prod _ hsub hnn hle1
    _ ≤ ∏ n ∈ s.filter (fun n => ¬ n ≤ P), c2Factor n :=
        Finset.prod_le_prod₀ (fun n hn => hnn n (hsub hn)) (fun n hn => hge n (hsub hn))

/-- The finite product of `C2mP P` written with `c2Factor`. -/
theorem C2mP_prod_eq (P : ℕ) :
    ∏ p ∈ (Nat.primesBelow (P + 1)).filter (fun p => 3 ≤ p), (1 - 1 / ((p : ℝ) - 1) ^ 2) =
      ∏ n ∈ range (P + 1), c2Factor n := by
  unfold c2Factor
  rw [← Finset.prod_filter, Nat.primesBelow, Finset.filter_filter]

/-- **Lemma P5(c)** (lemmas_4b): for every integer `P ≥ 2`,
`C₂ ≥ (1 − 1/P) ∏_{3≤p≤P} (1 − (p−1)^{−2}) = C2mP P`. -/
theorem C2mP_le_C2 {P : ℕ} (hP : 2 ≤ P) : Cert.C2mP P ≤ C2 := by
  rw [C2_eq_iInf]
  apply le_ciInf
  intro s
  unfold Cert.C2mP
  rw [C2mP_prod_eq, ← Finset.prod_filter_mul_prod_filter_not s (fun n => n ≤ P)]
  have hhead : ∏ n ∈ range (P + 1), c2Factor n ≤ ∏ n ∈ s.filter (fun n => n ≤ P), c2Factor n := by
    apply Cert.prod_superset_le_prod c2Factor
    · intro n hn
      rw [Finset.mem_filter] at hn
      rw [Finset.mem_range]; omega
    · exact fun i _ => (c2Factor_pos i).le
    · exact fun i _ => c2Factor_le_one i
  have h0 : 0 ≤ ∏ n ∈ range (P + 1), c2Factor n :=
    Finset.prod_nonneg (fun i _ => (c2Factor_pos i).le)
  have h1 : (0 : ℝ) ≤ 1 - 1 / (P : ℝ) := by
    have h2 : (2 : ℝ) ≤ P := by exact_mod_cast hP
    have : 1 / (P : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  rw [mul_comm]
  exact mul_le_mul hhead (tail_ge hP s) h1
    (Finset.prod_nonneg (fun i _ => (c2Factor_pos i).le))

/-- `C₂⁻(10⁴) ≤ C₂` (P5(c) at the cut `P = 10^4` used by the certificates of step 2a). -/
theorem C2m_le_C2 : Cert.C2mP 10000 ≤ C2 := C2mP_le_C2 (by norm_num)

/-- `C₂ ≥ 165025569918963/250000000000000 ≈ 0.6601` (step 2a certificate `C2m_ge` + P5(c)). -/
theorem C2_ge : (165025569918963 / 250000000000000 : ℝ) ≤ C2 := Cert.C2m_ge.trans C2m_le_C2

theorem C2mP_10000_pos : 0 < Cert.C2mP 10000 :=
  lt_of_lt_of_le (by norm_num) Cert.C2m_ge

theorem C2_pos : 0 < C2 := lt_of_lt_of_le C2mP_10000_pos C2m_le_C2

/-! ## The singular series -/

/-- **Singular series** (lemmas_4b §0): for `n ≥ 1`,
`𝔖(n) = 2C₂ ∏_{p∣n, p>2} (p−1)/(p−2)` if `n` is even and `𝔖(n) = 0` if `n` is odd.
(`n.primeFactors` = the primes dividing `n`; for `n = 0` the formula gives `2C₂`, never used.) -/
noncomputable def singSeries (n : ℕ) : ℝ :=
  if Even n then 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 0

theorem factor_ge_one {p : ℕ} (hp : 2 < p) : 1 ≤ ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [le_div_iff₀ (by linarith)]; linarith

theorem factor_le_self {p : ℕ} (hp : 2 < p) : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ p := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [div_le_iff₀ (by linarith)]; nlinarith

/-- **Lemma P5(b)** (lemmas_4b): for even `n`, `𝔖(n) ≥ 2C₂`. -/
theorem singSeries_ge {n : ℕ} (hn : Even n) : 2 * C2 ≤ singSeries n := by
  unfold singSeries
  simp only [hn, ite_true]
  have hC : 0 ≤ 2 * C2 := by linarith [C2_pos]
  have : (1 : ℝ) ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
    Finset.one_le_prod₀ (fun p hp => factor_ge_one (Finset.mem_filter.1 hp).2)
  nlinarith

theorem singSeries_nonneg (n : ℕ) : 0 ≤ singSeries n := by
  unfold singSeries
  split_ifs
  · have := C2_pos
    refine mul_nonneg (by linarith) (Finset.prod_nonneg (fun p hp => ?_))
    exact le_trans zero_le_one (factor_ge_one (Finset.mem_filter.1 hp).2)
  · exact le_rfl

/-- Crude size bound (for the convergence of `V(N)`, lemmas_4b P7 Setting): `𝔖(n) ≤ 2n` for `n ≥ 1`
(each factor `(p−1)/(p−2) ≤ p`, `∏_{p∣n} p ≤ n`, `C₂ ≤ 1`). -/
theorem singSeries_le {n : ℕ} (hn : 1 ≤ n) : singSeries n ≤ 2 * n := by
  unfold singSeries
  split_ifs
  · have hprod : ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ n := by
      calc ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
          ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), (p : ℝ) :=
            Finset.prod_le_prod₀ (fun p hp => le_trans zero_le_one
              (factor_ge_one (Finset.mem_filter.1 hp).2))
              (fun p hp => factor_le_self (Finset.mem_filter.1 hp).2)
        _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) := by
            apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.filter_subset _ _)
            · intro p _; positivity
            · intro p hp _
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
        _ = ((∏ p ∈ n.primeFactors, p : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ n := by
            exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    have hp0 : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) :=
      Finset.prod_nonneg (fun p hp => le_trans zero_le_one (factor_ge_one (Finset.mem_filter.1 hp).2))
    have h1 := C2_le_one
    have h0 := C2_pos
    calc 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
        ≤ 2 * 1 * n := by
          apply mul_le_mul (by linarith) hprod hp0 (by norm_num)
      _ = 2 * n := by ring
  · positivity


/-! ## P5(a), step 5: the Euler product of `𝔖(n)` -/

/-- The Euler factor of `𝔖(n)` at `p` (lemmas_4b P5(a), proof step 5): `1 + g(p)` with
`g(q) = μ²(q)c_q(n)/φ(q)²`, i.e. `p/(p−1)` if `p ∣ n` and `1 − 1/(p−1)²` if `p ∤ n` (`p` prime);
`1` at non-primes. -/
noncomputable def eulerFactorS (n p : ℕ) : ℝ :=
  if p.Prime then (if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2) else 1

/-- **P5(a), Euler-product form** (lemmas_4b P5(a) step 5): for every `n ≥ 1`,
`∏_p (1 + g(p)) = 𝔖(n)` (unconditional infinite product; for odd `n` the factor at `p = 2` is `0`;
for even `n` the product is `2 ∏_{p∣n,p>2} p/(p−1) ∏_{p∤n,p>2}(1−(p−1)^{−2}) = 2C₂∏_{p∣n,p>2}(p−1)/(p−2)`).
The identification of this product with the Ramanujan-sum series `Σ_q μ²(q)φ(q)^{−2}c_q(n)`
(P5(a) steps 1–4) is not formalised. -/
theorem hasProd_singSeries {n : ℕ} (hn : 1 ≤ n) : HasProd (eulerFactorS n) (singSeries n) := by
  by_cases hev : Even n
  · -- even n: eulerFactorS n = u * c2Factor with u = 1 outside the prime factors of n
    set u : ℕ → ℝ := fun p => if p ∈ n.primeFactors then eulerFactorS n p / c2Factor p else 1 with hu
    have hu1 : ∀ p ∉ n.primeFactors, u p = 1 := by
      intro p hp; simp only [hu, hp, ↓reduceIte]
    have hU : HasProd u (∏ p ∈ n.primeFactors, u p) := hasProd_prod_of_ne_finset_one hu1
    have hprod := hU.mul hasProd_C2
    rw [← C2_eq_iInf] at hprod
    have hfun : (fun p => u p * c2Factor p) = eulerFactorS n := by
      funext p
      by_cases hp : p ∈ n.primeFactors
      · simp only [hu, hp, ↓reduceIte]
        field_simp [(c2Factor_pos p).ne']
      · simp only [hu, hp, ↓reduceIte, one_mul]
        rw [Nat.mem_primeFactors] at hp
        unfold c2Factor eulerFactorS
        by_cases hpr : p.Prime
        · have hnd : ¬ p ∣ n := fun h => hp ⟨hpr, h, by omega⟩
          have h3 : 3 ≤ p := by
            rcases hpr.eq_two_or_odd' with h2 | hodd
            · subst h2; exact absurd (even_iff_two_dvd.1 hev) hnd
            · have := hpr.two_le
              rcases Nat.lt_or_ge p 3 with h | h
              · interval_cases p; exact absurd hodd (by decide)
              · exact h
          simp [hpr, hnd, h3]
        · simp [hpr]
    rw [hfun] at hprod
    convert hprod using 1
    -- value: ∏_{p∣n} u p * C2 = 2 C2 ∏_{p∣n,p>2} (p-1)/(p-2)
    unfold singSeries
    simp only [hev, ite_true]
    rw [← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => 2 < p)]
    have h2mem : (n.primeFactors.filter (fun p => ¬ 2 < p)) = {2} := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hp, _, _⟩, hle⟩; have := hp.two_le; omega
      · rintro rfl; exact ⟨⟨Nat.prime_two, even_iff_two_dvd.1 hev, by omega⟩, by omega⟩
    rw [h2mem, Finset.prod_singleton]
    have hu2 : u 2 = 2 := by
      have hm : 2 ∈ n.primeFactors :=
        Nat.mem_primeFactors.2 ⟨Nat.prime_two, even_iff_two_dvd.1 hev, by omega⟩
      simp only [hu, hm, ↓reduceIte]
      unfold eulerFactorS c2Factor
      simp [Nat.prime_two, even_iff_two_dvd.1 hev]
      norm_num
    have hrest : ∀ p ∈ n.primeFactors.filter (fun p => 2 < p),
        u p = ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hpf := hp.1
      rw [Nat.mem_primeFactors] at hpf
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp.2
      simp only [hu, hp.1, ↓reduceIte]
      unfold eulerFactorS c2Factor
      simp only [hpf.1, hpf.2.1, ite_true, true_and, show 3 ≤ p by omega]
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hq : (1 : ℝ) - 1 / ((p : ℝ) - 1) ^ 2 = (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2 := by
        field_simp; ring
      rw [hq]
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp
    rw [Finset.prod_congr rfl hrest, hu2]
    ring
  · -- odd n: the factor at 2 is 0
    have hnd : ¬ 2 ∣ n := fun h => hev (even_iff_two_dvd.2 h)
    have h0 : eulerFactorS n 2 = 0 := by
      unfold eulerFactorS; simp [Nat.prime_two, hnd]; norm_num
    have hval : singSeries n = 0 := by unfold singSeries; simp [hev]
    rw [hval]
    have hev2 : ∀ᶠ s : Finset ℕ in Filter.atTop, ∏ p ∈ s, eulerFactorS n p = 0 := by
      filter_upwards [Filter.eventually_ge_atTop ({2} : Finset ℕ)] with s hs
      exact Finset.prod_eq_zero (hs (Finset.mem_singleton_self 2)) h0
    exact tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev2)

theorem singSeries_eq_tprod {n : ℕ} (hn : 1 ≤ n) : singSeries n = ∏' p : ℕ, eulerFactorS n p :=
  (hasProd_singSeries hn).tprod_eq.symm

end Goldbach.Elementary
