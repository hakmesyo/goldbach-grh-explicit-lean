import Mathlib
import Goldbach.Elementary.ArithSums

/-!
# Lower bounds for `Σ μ²(q)/φ(q)` (Phase 5, Lean M6b, Y3): Lemma A4(a) (= L8(c)) and L8(a)

Paper: Lemma `lem:A4`(a) (`paper/sections/s8_variance.tex`; notes `lemmas_4c_part2.md` §1.4 (a), `lemmas_4b.md` L8(a)):
for an integer `Q ≥ 2`, `Σ_{q≤Q} μ²(q)/φ(q) ≥ H_Q + 1/4 − 1/(4Q) ≥ log Q + γ + 1/4 − 1/(4Q)`.

Proof as in the paper, with finite sets only: for squarefree `q`, `Σ_{m∈F, rad m = q} 1/m ≤ 1/φ(q)` for every finite
set `F` (`fiber_sum_le`, from `Σ_{n∈N} 1/n ≤ ∏_{p∈S} p/(p−1)` for finite sets `N` of `S`-smooth numbers,
`smooth_sum_le`); hence `Σ_{m∈G} 1/m ≤ Σ_{q≤Q} μ²(q)/φ(q)` for every finite `G` with `rad m ≤ Q` (`sum_inv_le_mu_sq`).
`G = {1,…,Q}` gives L8(a) (`L8a`). For A4(a), `G` adds, for each odd `k ≤ Q/2`, the numbers `2^j k > Q` with
`1 ≤ j ≤ J`; their sum is `≥ 1/Q − 1/(2^J k)` (`sum_two_pow_ge`, the finite form of the paper's
`Σ_{j≥j_k} 1/(2^j k) = 2/(2^{j_k}k) ≥ 1/Q`); there are at least `(Q−1)/4` such `k`; `J → ∞`.
`H_Q = Σ_{m≤Q} 1/m`; `H_Q ≥ log Q + γ` is Mathlib's `eulerMascheroniConstant_lt_eulerMascheroniSeq'`.
-/

namespace Goldbach.Elementary

open Finset Real

/-! ## Smooth numbers and the fibres of the radical -/

/-- `Σ_{n∈N} 1/n ≤ ∏_{p∈S}(1 + 1/(p−1))` for a finite set `N` of positive integers with prime factors in `S`. -/
theorem smooth_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ N : Finset ℕ, (∀ n ∈ N, n ≠ 0 ∧ n.primeFactors ⊆ S) →
      ∑ n ∈ N, (1 : ℝ) / n ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    intro N hN
    simp only [Finset.prod_empty]
    have hsub : N ⊆ {1} := by
      intro n hn
      obtain ⟨h0, hpf⟩ := hN n hn
      have h1 : n.primeFactors = ∅ := Finset.subset_empty.1 hpf
      rw [Nat.primeFactors_eq_empty] at h1
      rcases h1 with h | h
      · exact absurd h h0
      · simp [h]
    calc ∑ n ∈ N, (1 : ℝ) / n ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | insert p S hpS ih =>
    intro N hN
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    set e : ℕ → ℕ := fun n => n.factorization p with he
    set m : ℕ → ℕ := fun n => n / p ^ (n.factorization p) with hm
    have hdecomp : ∀ n, p ^ e n * m n = n := fun n => Nat.ordProj_mul_ordCompl_eq_self n p
    have hm0 : ∀ n ∈ N, m n ≠ 0 := fun n hn => (Nat.ordCompl_pos p (hN n hn).1).ne'
    have hmpf : ∀ n ∈ N, m n ≠ 0 ∧ (m n).primeFactors ⊆ S := by
      intro n hn
      refine ⟨hm0 n hn, fun q hq => ?_⟩
      have hqm := hq
      rw [Nat.mem_primeFactors] at hqm
      have hqn : q ∈ n.primeFactors :=
        Nat.mem_primeFactors.2 ⟨hqm.1, dvd_trans hqm.2.1 (Nat.ordCompl_dvd n p), (hN n hn).1⟩
      have hqne : q ≠ p := by
        rintro rfl
        exact Nat.not_dvd_ordCompl hqm.1 (hN n hn).1 hqm.2.1
      have := (hN n hn).2 hqn
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · exact absurd h hqne
      · exact h
    have hinj : Set.InjOn (fun n => (e n, m n)) ↑N := by
      intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      rw [← hdecomp a, ← hdecomp b, h.1, h.2]
    set E := N.image e
    set M := N.image m
    have hpr : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hr0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
    have hr1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hpr
    have hgeom : ∑ i ∈ E, (1 / (p : ℝ)) ^ i ≤ 1 + 1 / ((p : ℝ) - 1) := by
      calc ∑ i ∈ E, (1 / (p : ℝ)) ^ i ≤ ∑' i : ℕ, (1 / (p : ℝ)) ^ i :=
            Summable.sum_le_tsum E (fun i _ => by positivity) (summable_geometric_of_lt_one hr0 hr1)
        _ = (1 - 1 / (p : ℝ))⁻¹ := tsum_geometric_of_lt_one hr0 hr1
        _ = 1 + 1 / ((p : ℝ) - 1) := by
            have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
            have h0 : (p : ℝ) ≠ 0 := by linarith
            field_simp
            ring
    have hM : ∀ j ∈ M, j ≠ 0 ∧ j.primeFactors ⊆ S := by
      intro j hj
      rw [Finset.mem_image] at hj
      obtain ⟨n, hn, rfl⟩ := hj
      exact hmpf n hn
    have hIH := ih hS' M hM
    have hS0 : 0 ≤ ∑ j ∈ M, (1 : ℝ) / j := Finset.sum_nonneg (fun _ _ => by positivity)
    calc ∑ n ∈ N, (1 : ℝ) / n
        = ∑ x ∈ N.image (fun n => (e n, m n)), (1 : ℝ) / ((p : ℝ) ^ x.1 * x.2) := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl (fun n _ => ?_)
          congr 1
          conv_lhs => rw [← hdecomp n]
          push_cast; ring
      _ ≤ ∑ x ∈ E ×ˢ M, (1 : ℝ) / ((p : ℝ) ^ x.1 * x.2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            rw [Finset.mem_image] at hx
            obtain ⟨n, hn, rfl⟩ := hx
            exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hn, Finset.mem_image_of_mem _ hn⟩
          · intro _ _ _; positivity
      _ = (∑ i ∈ E, (1 / (p : ℝ)) ^ i) * ∑ j ∈ M, (1 : ℝ) / j := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [div_pow, one_pow, one_div_mul_one_div]
      _ ≤ (1 + 1 / ((p : ℝ) - 1)) * ∏ q ∈ S, (1 + 1 / ((q : ℝ) - 1)) :=
          mul_le_mul hgeom hIH hS0 (by
            have : 0 ≤ 1 / ((p : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
            linarith)
      _ = ∏ q ∈ insert p S, (1 + 1 / ((q : ℝ) - 1)) := by rw [Finset.prod_insert hpS]

/-- **Fibre of the radical**: for squarefree `q` and a finite set `F` of positive `m` with the same prime factors as
`q`, `Σ_{m∈F} 1/m ≤ 1/φ(q)`. -/
theorem fiber_sum_le {q : ℕ} (hq : Squarefree q) (F : Finset ℕ)
    (hF : ∀ m ∈ F, m ≠ 0 ∧ m.primeFactors = q.primeFactors) :
    ∑ m ∈ F, (1 : ℝ) / m ≤ 1 / (Nat.totient q : ℝ) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq0
  have hqdvd : ∀ m ∈ F, q ∣ m := by
    intro m hm
    rw [← Nat.prod_primeFactors_of_squarefree hq, ← (hF m hm).2]
    exact Nat.prod_primeFactors_dvd m
  have hinj : Set.InjOn (fun m => m / q) ↑F := by
    intro a ha b hb h
    simp only at h
    rw [← Nat.div_mul_cancel (hqdvd a ha), ← Nat.div_mul_cancel (hqdvd b hb), h]
  have hN : ∀ n ∈ F.image (fun m => m / q), n ≠ 0 ∧ n.primeFactors ⊆ q.primeFactors := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨m, hm, rfl⟩ := hn
    have hm0 := (hF m hm).1
    have hdiv : m / q ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (hqdvd m hm)) (by omega)
      omega
    refine ⟨hdiv, ?_⟩
    rw [← (hF m hm).2]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (hqdvd m hm)) hm0
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq1
  calc ∑ m ∈ F, (1 : ℝ) / m = (1 / (q : ℝ)) * ∑ n ∈ F.image (fun m => m / q), (1 : ℝ) / n := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hm0 := (hF m hm).1
        have h := Nat.div_mul_cancel (hqdvd m hm)
        have hmq : (m : ℝ) = ((m / q : ℕ) : ℝ) * q := by exact_mod_cast h.symm
        rw [hmq, one_div_mul_one_div, mul_comm]
    _ ≤ (1 / (q : ℝ)) * ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left
          (smooth_sum_le q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) _ hN) (by positivity)
    _ = 1 / (Nat.totient q : ℝ) := by
        rw [← q_div_totient_eq hq1]
        have : (Nat.totient q : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 (by omega)).ne'
        field_simp

/-- A product of distinct primes is squarefree. -/
theorem squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hS a ha) (hS b hb)).2 hab)
  · intro p hp; exact (hS p hp).squarefree

/-- `Σ_{m∈G} 1/m ≤ Σ_{q≤Q} μ²(q)/φ(q)` for a finite set `G` of positive integers with `rad m ≤ Q`. -/
theorem sum_inv_le_mu_sq (Q : ℕ) (G : Finset ℕ) (hG : ∀ m ∈ G, m ≠ 0 ∧ ∏ p ∈ m.primeFactors, p ≤ Q) :
    ∑ m ∈ G, (1 : ℝ) / m ≤
      ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) := by
  set r : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p with hr
  set t := (Icc 1 Q).filter Squarefree
  have hrsqf : ∀ m, Squarefree (r m) := fun m =>
    squarefree_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hmaps : ∀ m ∈ G, r m ∈ t := by
    intro m hm
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos), (hG m hm).2⟩, hrsqf m⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hRHS : ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) =
      ∑ q ∈ t, (1 : ℝ) / (Nat.totient q : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    split_ifs with hq
    · have : ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
      rw [this]
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]; simp
  rw [hRHS]
  apply Finset.sum_le_sum
  intro q hq
  have hqs : Squarefree q := (Finset.mem_filter.1 hq).2
  apply fiber_sum_le hqs
  intro m hm
  rw [Finset.mem_filter] at hm
  refine ⟨(hG m hm.1).1, ?_⟩
  rw [← hm.2]
  exact (Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors hp)).symm

theorem rad_le_self {m : ℕ} (hm : m ≠ 0) : ∏ p ∈ m.primeFactors, p ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-! ## L8(a) -/

/-- **L8(a)**: for `Q ≥ 1`, `log(Q+1) ≤ Σ_{m≤Q} 1/m ≤ Σ_{q≤Q} μ²(q)/φ(q)`. -/
theorem L8a (Q : ℕ) :
    Real.log ((Q : ℝ) + 1) ≤ ∑ m ∈ Icc 1 Q, (1 : ℝ) / m ∧
      ∑ m ∈ Icc 1 Q, (1 : ℝ) / m ≤
        ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) := by
  constructor
  · have h := log_add_one_le_harmonic Q
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [one_div] using h
  · apply sum_inv_le_mu_sq
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨by omega, le_trans (rad_le_self (by omega)) hm.2⟩

/-! ## A4(a) -/

/-- For odd `k ≤ Q` and every `J`: `Σ_{1≤j≤J, 2^j k > Q} 1/(2^j k) ≥ 1/Q − 1/(2^J k)`. -/
theorem sum_two_pow_ge {Q k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hkQ : k ≤ Q) (J : ℕ) :
    1 / (Q : ℝ) - 1 / ((2 : ℝ) ^ J * k) ≤
      ∑ j ∈ (Icc 1 J).filter (fun j => Q < 2 ^ j * k), (1 : ℝ) / ((2 : ℝ) ^ j * k) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  induction J with
  | zero =>
    simp only [pow_zero, one_mul]
    have : 1 / (Q : ℝ) ≤ 1 / (k : ℝ) := one_div_le_one_div_of_le hk' (by exact_mod_cast hkQ)
    have h0 : (Icc 1 0).filter (fun j => Q < 2 ^ j * k) = ∅ := by
      ext j; simp
    rw [h0, Finset.sum_empty]
    linarith
  | succ J ih =>
    have hsplit : (Icc 1 (J + 1)).filter (fun j => Q < 2 ^ j * k) =
        insert (J + 1) ((Icc 1 J).filter (fun j => Q < 2 ^ j * k)) ∨
        (Icc 1 (J + 1)).filter (fun j => Q < 2 ^ j * k) = (Icc 1 J).filter (fun j => Q < 2 ^ j * k) := by
      by_cases h : Q < 2 ^ (J + 1) * k
      · left
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases Nat.lt_or_ge j (J + 1) with hj | hj
          · right; exact ⟨⟨h1, by omega⟩, h3⟩
          · left; omega
        · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
          · exact ⟨⟨by omega, le_rfl⟩, h⟩
          · exact ⟨⟨h1, by omega⟩, h3⟩
      · right
        ext j
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨⟨h1, ?_⟩, h3⟩
          rcases Nat.lt_or_ge j (J + 1) with hj | hj
          · omega
          · have : j = J + 1 := by omega
            subst this; exact absurd h3 h
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨⟨h1, by omega⟩, h3⟩
    have hpow : (2 : ℝ) ^ (J + 1) * k = 2 * ((2 : ℝ) ^ J * k) := by ring
    by_cases h : Q < 2 ^ (J + 1) * k
    · rcases hsplit with hs | hs
      · have hnot : J + 1 ∉ (Icc 1 J).filter (fun j => Q < 2 ^ j * k) := by
          simp [Finset.mem_Icc]
        rw [hs, Finset.sum_insert hnot]
        rw [hpow]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ J * k := by positivity
        have : 1 / (2 * ((2 : ℝ) ^ J * k)) = 1 / ((2 : ℝ) ^ J * k) - 1 / (2 * ((2 : ℝ) ^ J * k)) := by
          field_simp; ring
        linarith
      · exfalso
        have hm : J + 1 ∈ (Icc 1 (J + 1)).filter (fun j => Q < 2 ^ j * k) := by
          simp [Finset.mem_Icc, h]
        rw [hs] at hm
        simp [Finset.mem_Icc] at hm
    · have hle : ((2 : ℝ) ^ (J + 1) * k) ≤ Q := by
        have : 2 ^ (J + 1) * k ≤ Q := by omega
        exact_mod_cast this
      have h1 : 1 / (Q : ℝ) ≤ 1 / ((2 : ℝ) ^ (J + 1) * k) := one_div_le_one_div_of_le (by positivity) hle
      have h0 : 0 ≤ ∑ j ∈ (Icc 1 (J + 1)).filter (fun j => Q < 2 ^ j * k), (1 : ℝ) / ((2 : ℝ) ^ j * k) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      linarith

/-- The odd `k` with `2k ≤ Q`. -/
def oddK (Q : ℕ) : Finset ℕ := (Icc 1 Q).filter (fun k => Odd k ∧ 2 * k ≤ Q)

theorem card_oddK_ge (Q : ℕ) : ((Q : ℝ) - 1) / 4 ≤ ((oddK Q).card : ℝ) := by
  set t := (Q + 2) / 4
  have hsub : (range t).image (fun i => 2 * i + 1) ⊆ oddK Q := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    rw [Finset.mem_range] at hi
    unfold oddK
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩, by omega⟩
  have hcard : t ≤ (oddK Q).card := by
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun a b h => by simp at h; omega), Finset.card_range] at this
    exact this
  have h4 : Q + 2 ≤ 4 * t + 3 := by omega
  have h4' : ((Q : ℝ) + 2) ≤ 4 * (t : ℝ) + 3 := by exact_mod_cast h4
  have hc : (t : ℝ) ≤ ((oddK Q).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- The extra numbers `2^j k > Q` (`k ∈ oddK Q`, `1 ≤ j ≤ J`). -/
def extraSet (Q J : ℕ) : Finset ℕ :=
  ((oddK Q ×ˢ Icc 1 J).filter (fun x => Q < 2 ^ x.2 * x.1)).image (fun x => 2 ^ x.2 * x.1)

theorem two_pow_mul_odd_inj {j j' k k' : ℕ} (hk : Odd k) (hk' : Odd k') (h : 2 ^ j * k = 2 ^ j' * k') :
    j = j' ∧ k = k' := by
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exfalso
    have : k = 2 ^ (j' - j) * k' := by
      have h2 : 2 ^ j' = 2 ^ j * 2 ^ (j' - j) := by rw [← pow_add]; congr 1; omega
      rw [h2, mul_assoc] at h
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h
    have heven : Even k := by
      rw [this]
      exact (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right k'
    exact (Nat.not_even_iff_odd.2 hk) heven
  · subst heq
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩
  · exfalso
    have : k' = 2 ^ (j - j') * k := by
      have h2 : 2 ^ j = 2 ^ j' * 2 ^ (j - j') := by rw [← pow_add]; congr 1; omega
      rw [h2, mul_assoc] at h
      exact (Nat.eq_of_mul_eq_mul_left (by positivity) h).symm
    have heven : Even k' := by
      rw [this]
      exact (Nat.even_pow.2 ⟨even_two, by omega⟩).mul_right k
    exact (Nat.not_even_iff_odd.2 hk') heven

theorem sum_extraSet (Q J : ℕ) :
    ∑ m ∈ extraSet Q J, (1 : ℝ) / m =
      ∑ k ∈ oddK Q, ∑ j ∈ (Icc 1 J).filter (fun j => Q < 2 ^ j * k), (1 : ℝ) / ((2 : ℝ) ^ j * k) := by
  unfold extraSet
  rw [Finset.sum_image]
  · rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> push_cast <;> rfl
  · intro x hx y hy h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hx hy
    have hkx : Odd x.1 := (Finset.mem_filter.1 hx.1.1).2.1
    have hky : Odd y.1 := (Finset.mem_filter.1 hy.1.1).2.1
    obtain ⟨h1, h2⟩ := two_pow_mul_odd_inj hkx hky h
    exact Prod.ext h2 h1

theorem extraSet_props {Q J : ℕ} {m : ℕ} (hm : m ∈ extraSet Q J) :
    Q < m ∧ m ≠ 0 ∧ ∏ p ∈ m.primeFactors, p ≤ Q := by
  unfold extraSet at hm
  rw [Finset.mem_image] at hm
  obtain ⟨⟨k, j⟩, hx, rfl⟩ := hm
  rw [Finset.mem_filter, Finset.mem_product] at hx
  obtain ⟨⟨hk, hj⟩, hQ⟩ := hx
  unfold oddK at hk
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  rw [Finset.mem_Icc] at hj
  obtain ⟨⟨hk1, _⟩, hodd, h2k⟩ := hk
  simp only at hQ ⊢
  refine ⟨hQ, by positivity, ?_⟩
  have hk0 : k ≠ 0 := by omega
  have hpf : (2 ^ j * k).primeFactors ⊆ insert 2 k.primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hk0, Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
    intro p hp
    rw [Finset.mem_union] at hp
    rcases hp with h | h
    · rw [Finset.mem_singleton] at h; rw [h]; exact Finset.mem_insert_self 2 _
    · exact Finset.mem_insert_of_mem h
  have h2nk : 2 ∉ k.primeFactors := by
    intro h
    rw [Nat.mem_primeFactors] at h
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 h.2.1)
  calc ∏ p ∈ (2 ^ j * k).primeFactors, p ≤ ∏ p ∈ insert 2 k.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le' hpf
          (fun p hp _ => by
            rcases Finset.mem_insert.1 hp with h | h
            · rw [h]; norm_num
            · exact (Nat.prime_of_mem_primeFactors h).one_lt.le)
    _ = 2 * ∏ p ∈ k.primeFactors, p := Finset.prod_insert h2nk
    _ ≤ 2 * k := Nat.mul_le_mul_left 2 (rad_le_self hk0)
    _ ≤ Q := h2k

/-- **Lemma A4(a)**, first inequality: for `Q ≥ 2`, `Σ_{q≤Q} μ²(q)/φ(q) ≥ H_Q + 1/4 − 1/(4Q)`. -/
theorem A4a {Q : ℕ} (hQ : 2 ≤ Q) :
    ∑ m ∈ Icc 1 Q, (1 : ℝ) / m + 1 / 4 - 1 / (4 * (Q : ℝ)) ≤
      ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) := by
  set H := ∑ m ∈ Icc 1 Q, (1 : ℝ) / m
  set c : ℝ := ((oddK Q).card : ℝ)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  -- for every J
  have hJ : ∀ J : ℕ, H + c / Q - c * (1 / 2) ^ J ≤
      ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) := by
    intro J
    have hdisj : Disjoint (Icc 1 Q) (extraSet Q J) := by
      rw [Finset.disjoint_left]
      intro m hm hm'
      have := (extraSet_props hm').1
      rw [Finset.mem_Icc] at hm
      omega
    have hG : ∀ m ∈ Icc 1 Q ∪ extraSet Q J, m ≠ 0 ∧ ∏ p ∈ m.primeFactors, p ≤ Q := by
      intro m hm
      rw [Finset.mem_union] at hm
      rcases hm with h | h
      · rw [Finset.mem_Icc] at h; exact ⟨by omega, le_trans (rad_le_self (by omega)) h.2⟩
      · exact (extraSet_props h).2
    have hmain := sum_inv_le_mu_sq Q _ hG
    rw [Finset.sum_union hdisj, sum_extraSet] at hmain
    have hk : ∀ k ∈ oddK Q, 1 / (Q : ℝ) - (1 / 2) ^ J ≤
        ∑ j ∈ (Icc 1 J).filter (fun j => Q < 2 ^ j * k), (1 : ℝ) / ((2 : ℝ) ^ j * k) := by
      intro k hkK
      unfold oddK at hkK
      rw [Finset.mem_filter, Finset.mem_Icc] at hkK
      have h := sum_two_pow_ge (Q := Q) (k := k) (by omega) hkK.1.1 hkK.1.2 J
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkK.1.1
      have : 1 / ((2 : ℝ) ^ J * k) ≤ (1 / 2) ^ J := by
        rw [div_pow, one_pow]
        apply one_div_le_one_div_of_le (by positivity)
        have : (0 : ℝ) < 2 ^ J := by positivity
        nlinarith
      linarith
    have hsumk := Finset.sum_le_sum hk
    rw [Finset.sum_const, nsmul_eq_mul] at hsumk
    have : c * (1 / (Q : ℝ) - (1 / 2) ^ J) = c / Q - c * (1 / 2) ^ J := by ring
    linarith
  -- J → ∞
  have hlim : Filter.Tendsto (fun J : ℕ => H + c / Q - c * (1 / 2) ^ J) Filter.atTop (nhds (H + c / Q - c * 0)) := by
    apply Filter.Tendsto.sub tendsto_const_nhds
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul c
  rw [mul_zero, sub_zero] at hlim
  have hle := le_of_tendsto' hlim hJ
  have hc := card_oddK_ge Q
  have : ((Q : ℝ) - 1) / 4 / Q ≤ c / Q := div_le_div_of_nonneg_right hc hQ'.le
  have e : ((Q : ℝ) - 1) / 4 / Q = 1 / 4 - 1 / (4 * (Q : ℝ)) := by field_simp
  linarith

/-- **Lemma A4(a)**, second inequality: `Σ_{q≤Q} μ²(q)/φ(q) ≥ log Q + γ + 1/4 − 1/(4Q)` for `Q ≥ 2`. -/
theorem A4a_log {Q : ℕ} (hQ : 2 ≤ Q) :
    Real.log Q + Real.eulerMascheroniConstant + 1 / 4 - 1 / (4 * (Q : ℝ)) ≤
      ∑ q ∈ Icc 1 Q, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) := by
  have hH : Real.log Q + Real.eulerMascheroniConstant ≤ ∑ m ∈ Icc 1 Q, (1 : ℝ) / m := by
    have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' Q
    unfold Real.eulerMascheroniSeq' at h
    rw [if_neg (by omega), harmonic_eq_sum_Icc] at h
    push_cast at h
    simp only [one_div]
    linarith
  linarith [A4a hQ]

end Goldbach.Elementary
