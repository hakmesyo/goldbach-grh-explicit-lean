/-
Faz 5 M5e. Paper §4, Lemma 4.3(5) (`lem:P2`(5)) and its three uses in §8 (s4:82-84: Lemmas `lem:P4a`, `lem:P4e`,
`lem:P4b`).

Notation (M5d): `Q = Qn N`, Farey points of `𝕋` = `Fpt Q` (`x = a/q`, `q = x.den`, `a ∈ 𝒜_q`), `δ_q = delta Q q`,
core `𝔐₀(q,a) = core Q x`, `𝔐 = Mfun N`, `Y(β) = Yb N β`, `e(·) = eAdd`; `𝒜_q = {0 ≤ a < q : (a,q) = 1}` is
`(Finset.range q).filter (·.Coprime q)`.

* `sum_Fpt`: `∑_{x ∈ Fpt Q} F(x, den x) = ∑_{1≤q≤Q} ∑_{a∈𝒜_q} F(a/q, q)`.
* **(5), first sentence**: `δ_q = delta Q q` is a function of `q` only (definition), and `Mfun_core0` /
  `Mfun_indep`: for `|β| ≤ δ_q`, `𝔐(a/q + β) = μ(q)/(φ(q) Y(β))` does not depend on `a ∈ 𝒜_q`.
* `integral_cores` (the principle behind (5)): if `Φ` is `1`-periodic, integrable on `[0,1]` and `0` off the cores,
  `∫_0^1 Φ = ∑_{x ∈ Fpt Q} ∫_{−δ_q}^{δ_q} Φ(x+β) dβ` (the cores are disjoint, Lemma 4.3(3); each core meets a period
  `[x − 1/2, x + 1/2]` in `[x − δ_q, x + δ_q]`, `δ_q ≤ 1/4`).
* `P2_5_cross` (**(5), the formula**; use in Lemma `lem:P4a`(1) with `G = E`): for `G ∈ L¹(𝕋)`,
  `∫_0^1 G 𝔐̄ = ∑_{q≤Q} μ(q)/φ(q) ∫_{|β|≤δ_q} Ȳ(β)^{−1} ∑_{a∈𝒜_q} G(a/q+β) dβ`.
* `P2_5_weight_sq` (use in Lemma `lem:P4e`(1), `G = |E|²`): `∫_0^1 G |𝔐|² = ∑_q μ²(q)/φ(q)² ∫_{|β|≤δ_q} |Y|^{−2}
  ∑_a G(a/q+β) dβ`.
* `P2_5_coeff_Msq` (use in Lemma `lem:P4b`(1)): `(𝔐²)^(n) = ∑_q μ²(q)/φ(q)² (∑_a e(−an/q)) ∫_{|β|≤δ_q} Y^{−2} e(−nβ) dβ`.
* `P2_5_L2` (**(5), last identity**; use in Lemma `lem:P4a`(4)): `∫_0^1 |𝔐|² = ∑_{q≤Q} μ²(q)/φ(q) · (λN/π)
  arctan(πλN/(qQ))` (Lemma 4.2, `integral_core_normYb_sq`).
Standing conditions `λN > 0`, `Q ≥ 2`. No hypothesis (GRH, D1, D2, L11 not used).
-/
import Goldbach.Analytic.ParsevalP1
import Goldbach.Analytic.Laplace

open Complex MeasureTheory Set

namespace Goldbach.Analytic.Farey

noncomputable section

open Goldbach.Analytic.LowOrder Goldbach.Cert.Sharp Goldbach.Analytic

/-! ## Reindexing the Farey points -/

lemma den_div_of_coprime {a q : ℕ} (hq : 0 < q) (h : a.Coprime q) : ((a : ℚ) / q).den = q := by
  have := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq) (by simpa using h)
  push_cast at this
  exact_mod_cast this

lemma num_div_of_coprime {a q : ℕ} (hq : 0 < q) (h : a.Coprime q) : ((a : ℚ) / q).num = a := by
  have := Rat.num_div_eq_of_coprime (a := (a : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq) (by simpa using h)
  push_cast at this
  exact this

/-- `∑_{x ∈ Fpt Q} F(x, den x) = ∑_{1≤q≤Q} ∑_{a∈𝒜_q} F(a/q, q)`. -/
theorem sum_Fpt {M : Type*} [AddCommMonoid M] (Q : ℕ) (F : ℚ → ℕ → M) :
    ∑ x ∈ Fpt Q, F x x.den =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), F ((a : ℚ) / q) q := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.den, x.num.toNat⟩) (fun p => (p.2 : ℚ) / p.1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [mem_Fpt, mem_Fset] at hx
    obtain ⟨⟨h0, -, hQ⟩, h1⟩ := hx
    have hnum0 : 0 ≤ x.num := Rat.num_nonneg.2 h0
    have hlt : x.num < x.den := by
      have e : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
      have : (x.num : ℚ) < x.den := by
        rw [e]; have : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
        nlinarith
      exact_mod_cast this
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    refine ⟨⟨x.den_pos, hQ⟩, by omega, ?_⟩
    have hr := x.reduced
    rwa [show x.num.natAbs = x.num.toNat by omega] at hr
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hq1, hqQ⟩, hlt, hcop⟩ := hp
    rw [mem_Fpt, mem_Fset, den_div_of_coprime (by omega) hcop]
    have hq : (0 : ℚ) < p.1 := by exact_mod_cast (by omega : 0 < p.1)
    have hlt' : (p.2 : ℚ) < p.1 := by exact_mod_cast hlt
    refine ⟨⟨by positivity, (div_le_one hq).2 hlt'.le, hqQ⟩, (div_lt_one hq).2 hlt'⟩
  · intro x hx
    rw [mem_Fpt, mem_Fset] at hx
    have hnum0 : 0 ≤ x.num := Rat.num_nonneg.2 hx.1.1
    show ((x.num.toNat : ℕ) : ℚ) / (x.den : ℚ) = x
    rw [show ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hnum0]
    exact Rat.num_div_den x
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨⟨hq1, -⟩, -, hcop⟩ := hp
    have h1 := den_div_of_coprime (by omega) hcop
    have h2 := num_div_of_coprime (by omega) hcop
    simp only [h1, h2, Int.toNat_natCast]
  · intro x hx
    rw [mem_Fpt, mem_Fset] at hx
    have hnum0 : 0 ≤ x.num := Rat.num_nonneg.2 hx.1.1
    show F x x.den = F (((x.num.toNat : ℕ) : ℚ) / (x.den : ℚ)) x.den
    rw [show ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) by exact_mod_cast Int.toNat_of_nonneg hnum0,
      Rat.num_div_den x]

/-! ## Lemma 4.3(5), first sentence -/

/-- On the core: `𝔐(a/q + β) = μ(q)/(φ(q) Y(β))` for `|β| ≤ δ_q`. -/
theorem Mfun_core0 {N : ℝ} (hQ : 2 ≤ Qn N) {x : ℚ} (hx : x ∈ Fpt (Qn N)) {β : ℝ}
    (hβ : |β| ≤ delta (Qn N) x.den) :
    Mfun N (x + β) = ((ArithmeticFunction.moebius x.den : ℤ) : ℂ) / (Nat.totient x.den : ℂ) * (Yb N β)⁻¹ :=
  Mfun_core hQ hx hβ (k := 0) (by simp)

/-- **Lemma 4.3(5), first sentence**: `β ↦ 𝔐(a/q + β)` (`|β| ≤ δ_q`) does not depend on `a ∈ 𝒜_q`
(`δ_q = delta Q q` depends on `q` only by definition). -/
theorem Mfun_indep {N : ℝ} (hQ : 2 ≤ Qn N) {x x' : ℚ} (hx : x ∈ Fpt (Qn N)) (hx' : x' ∈ Fpt (Qn N))
    (hden : x.den = x'.den) {β : ℝ} (hβ : |β| ≤ delta (Qn N) x.den) :
    Mfun N (x + β) = Mfun N (x' + β) := by
  rw [Mfun_core0 hQ hx hβ, Mfun_core0 hQ hx' (hden ▸ hβ), hden]

/-! ## Integrals over the cores -/

lemma delta_pos {Q : ℕ} (hQ : 1 ≤ Q) {q : ℕ} (hq : 1 ≤ q) : 0 < delta Q q := by
  unfold delta
  have : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  positivity

lemma measurableSet_core (Q : ℕ) (x : ℚ) : MeasurableSet (core Q x) := by
  have h : core Q x = ⋃ k : ℤ, {α : ℝ | |α - x - k| ≤ delta Q x.den} := by
    ext α; simp [core]
  rw [h]
  exact MeasurableSet.iUnion fun k => measurableSet_le (by fun_prop) measurable_const

lemma core_add_one {Q : ℕ} {x : ℚ} {α : ℝ} : α + 1 ∈ core Q x ↔ α ∈ core Q x := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k - 1, by push_cast; rwa [show α - x - (k - 1) = α + 1 - x - k by ring]⟩
  · rintro ⟨k, hk⟩; exact ⟨k + 1, by push_cast; rwa [show α + 1 - x - (k + 1) = α - x - k by ring]⟩

/-- In the period `(x − 1/2, x + 1/2]`, the core of `x` is `[x − δ, x + δ]`. -/
lemma mem_core_iff_local {Q : ℕ} (hQ : 2 ≤ Q) {x : ℚ} {α : ℝ} (h1 : (x : ℝ) - 1 / 2 < α)
    (h2 : α ≤ (x : ℝ) + 1 / 2) : α ∈ core Q x ↔ α ∈ Icc ((x : ℝ) - delta Q x.den) ((x : ℝ) + delta Q x.den) := by
  have hd := delta_le_quarter hQ x.den_pos
  constructor
  · rintro ⟨k, hk⟩
    rw [abs_le] at hk
    have hk1 : (k : ℝ) < 1 := by linarith
    have hk2 : (-1 : ℝ) < k := by linarith
    have hk0 : k = 0 := by
      have a1 : k < 1 := by exact_mod_cast hk1
      have a2 : -1 < k := by exact_mod_cast hk2
      omega
    subst hk0
    simp only [Int.cast_zero, sub_zero] at hk
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨a1, a2⟩
    exact ⟨0, by simp only [Int.cast_zero, sub_zero]; rw [abs_le]; constructor <;> linarith⟩

/-- **The core decomposition** behind Lemma 4.3(5): for `Φ` `1`-periodic, integrable on `[0,1]` and `0` off the cores,
`∫_0^1 Φ = ∑_{x ∈ Fpt Q} ∫_{−δ_q}^{δ_q} Φ(x+β) dβ`. -/
theorem integral_cores {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Q : ℕ} (hQ : 2 ≤ Q) {Φ : ℝ → F} (hper : Function.Periodic Φ 1)
    (hint : IntervalIntegrable Φ volume 0 1) (hzero : ∀ α, (∀ x ∈ Fpt Q, α ∉ core Q x) → Φ α = 0) :
    ∫ α in (0 : ℝ)..1, Φ α = ∑ x ∈ Fpt Q, ∫ β in (-delta Q x.den)..(delta Q x.den), Φ (x + β) := by
  have hint' : ∀ a b : ℝ, IntervalIntegrable Φ volume a b := fun a b =>
    hper.intervalIntegrable₀ one_ne_zero (by simpa using hint) a b
  -- pointwise decomposition
  have hdec : ∀ α, Φ α = ∑ x ∈ Fpt Q, (core Q x).indicator Φ α := by
    intro α
    by_cases h : ∃ x ∈ Fpt Q, α ∈ core Q x
    · obtain ⟨x0, hx0, hα⟩ := h
      rw [Finset.sum_eq_single x0]
      · rw [Set.indicator_of_mem hα]
      · intro x hx hne
        rw [Set.indicator_of_notMem]
        intro h'
        exact hne (core_disjoint hQ hx hx0 h' hα)
      · intro h'; exact absurd hx0 h'
    · push_neg at h
      rw [hzero α h]
      exact (Finset.sum_eq_zero fun x hx => Set.indicator_of_notMem (h x hx) _).symm
  have hII : ∀ x : ℚ, ∀ a b : ℝ, IntervalIntegrable ((core Q x).indicator Φ) volume a b := fun x a b =>
    ⟨(hint' a b).1.indicator (measurableSet_core Q x), (hint' a b).2.indicator (measurableSet_core Q x)⟩
  rw [intervalIntegral.integral_congr (g := fun α => ∑ x ∈ Fpt Q, (core Q x).indicator Φ α)
    (fun α _ => hdec α), intervalIntegral.integral_finset_sum fun x _ => hII x 0 1]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hd := delta_le_quarter hQ x.den_pos
  have hd0 := delta_pos (by omega : 1 ≤ Q) x.den_pos
  set δ := delta Q x.den with hδ
  -- periodicity: move to the period `(x − 1/2, x + 1/2]`
  have hP : Function.Periodic ((core Q x).indicator Φ) 1 := by
    intro α
    by_cases h : α ∈ core Q x
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (core_add_one.2 h), hper α]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun h' => h (core_add_one.1 h'))]
  have e1 := hP.intervalIntegral_add_eq 0 ((x : ℝ) - 1 / 2)
  rw [zero_add, show (x : ℝ) - 1 / 2 + 1 = (x : ℝ) + 1 / 2 by ring] at e1
  rw [e1, intervalIntegral.integral_of_le (by linarith)]
  rw [setIntegral_congr_fun measurableSet_Ioc (g := (Icc ((x : ℝ) - δ) ((x : ℝ) + δ)).indicator Φ)
    (fun α hα => by
      by_cases h : α ∈ core Q x
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((mem_core_iff_local hQ hα.1 hα.2).1 h)]
      · rw [Set.indicator_of_notMem h,
          Set.indicator_of_notMem (fun h' => h ((mem_core_iff_local hQ hα.1 hα.2).2 h'))])]
  rw [setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.2 (Icc_subset_Ioc_iff (by linarith) |>.2 ⟨by linarith, by linarith⟩),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_left (fun β => Φ β) (x : ℝ)]
  congr 1

/-! ## Lemma 4.3(5): the formula, and its uses in §8 -/

lemma Mfun_eq_zero_off {N : ℝ} (hQ : 2 ≤ Qn N) {α : ℝ} (h : ∀ x ∈ Fpt (Qn N), α ∉ core (Qn N) x) :
    Mfun N α = 0 :=
  Mfun_eq_zero fun x hx h' => h x hx ((mem_core_iff hQ x α).2 h')

lemma intervalIntegrable_comp_add {F : Type*} [NormedAddCommGroup F] {G : ℝ → F}
    (hint : ∀ a b : ℝ, IntervalIntegrable G volume a b) (c a b : ℝ) :
    IntervalIntegrable (fun x => G (c + x)) volume a b := by
  have := (hint (c + a) (c + b)).comp_add_left c
  simpa using this

lemma mem_uIcc_abs {δ β : ℝ} (hδ : 0 ≤ δ) (h : β ∈ uIcc (-δ) δ) : |β| ≤ δ := by
  rw [uIcc_of_le (by linarith)] at h
  exact abs_le.2 h

/-- The core sum regrouped by denominators: `∑_{x∈Fpt} ∫_{−δ}^{δ} Φ(x+β) = ∑_q ∑_a ∫_{−δ_q}^{δ_q} Φ(a/q+β)`. -/
lemma sum_cores_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (Q : ℕ)
    (Φ : ℚ → ℕ → ℝ → F) :
    ∑ x ∈ Fpt Q, ∫ β in (-delta Q x.den)..(delta Q x.den), Φ x x.den β =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        ∫ β in (-delta Q q)..(delta Q q), Φ ((a : ℚ) / q) q β :=
  sum_Fpt Q (fun x q => ∫ β in (-delta Q q)..(delta Q q), Φ x q β)

/-- **Lemma 4.3(5)** (use: Lemma `lem:P4a`(1), `G = E`): for `G ∈ L¹(𝕋)`,
`∫_0^1 G 𝔐̄ = ∑_{q≤Q} μ(q)/φ(q) ∫_{|β|≤δ_q} Ȳ(β)^{−1} ∑_{a∈𝒜_q} G(a/q+β) dβ`. -/
theorem P2_5_cross {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) {G : ℝ → ℂ} (hper : Function.Periodic G 1)
    (hint : IntervalIntegrable G volume 0 1) :
    ∫ α in (0 : ℝ)..1, G α * (starRingEnd ℂ) (Mfun N α) =
      ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
        ∫ β in (-delta (Qn N) q)..(delta (Qn N) q), ((starRingEnd ℂ) (Yb N β))⁻¹ *
          ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), G ((a : ℚ) / q + β) := by
  have hint' : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b =>
    hper.intervalIntegrable₀ one_ne_zero (by simpa using hint) a b
  have hMb : ∀ α, ‖(starRingEnd ℂ) (Mfun N α)‖ ≤ lam * N := fun α => by
    rw [Complex.norm_conj]; exact norm_Mfun_le hN hQ α
  have hPhi : IntervalIntegrable (fun α => G α * (starRingEnd ℂ) (Mfun N α)) volume 0 1 := by
    refine ⟨?_, ?_⟩
    · exact (hint' 0 1).1.mul_bdd ((Complex.continuous_conj.measurable.comp (measurable_Mfun N)).aestronglyMeasurable) (ae_of_all _ hMb)
    · exact (hint' 0 1).2.mul_bdd ((Complex.continuous_conj.measurable.comp (measurable_Mfun N)).aestronglyMeasurable) (ae_of_all _ hMb)
  rw [integral_cores hQ (fun α => by rw [hper α, Mfun_periodic N α]) hPhi
    (fun α h => by rw [Mfun_eq_zero_off hQ h, map_zero, mul_zero])]
  have hstep : ∀ x ∈ Fpt (Qn N),
      ∫ β in (-delta (Qn N) x.den)..(delta (Qn N) x.den), G (x + β) * (starRingEnd ℂ) (Mfun N (x + β)) =
      ∫ β in (-delta (Qn N) x.den)..(delta (Qn N) x.den), ((ArithmeticFunction.moebius x.den : ℤ) : ℂ) /
        (Nat.totient x.den : ℂ) * (((starRingEnd ℂ) (Yb N β))⁻¹ * G (x + β)) := by
    intro x hx
    refine intervalIntegral.integral_congr fun β hβ => ?_
    have hd0 := delta_pos (by omega : 1 ≤ Qn N) x.den_pos
    rw [Mfun_core0 hQ hx (mem_uIcc_abs hd0.le hβ), map_mul, map_div₀, map_intCast, map_natCast, map_inv₀]
    ring
  rw [Finset.sum_congr rfl hstep]
  rw [sum_cores_eq (Qn N) (fun x q β => ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) *
    (((starRingEnd ℂ) (Yb N β))⁻¹ * G ((x : ℝ) + β)))]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
  have hcY : ContinuousOn (fun β : ℝ => ((starRingEnd ℂ) (Yb N β))⁻¹) (uIcc (-delta (Qn N) q) (delta (Qn N) q)) :=
    (Continuous.continuousOn (by
      refine Continuous.inv₀ (by unfold Yb; fun_prop) fun β h => ?_
      rw [map_eq_zero] at h; exact Yb_ne_zero hN β h))
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finset_sum]
  · congr 1
    refine intervalIntegral.integral_congr fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring_nf
  · intro a _
    exact (intervalIntegrable_comp_add hint' _ _ _).continuousOn_mul hcY

/-- **Lemma 4.3(5), weighted by `|𝔐|²`** (use: Lemma `lem:P4e`(1), `G = |E|²`): for real `G ∈ L¹(𝕋)`,
`∫_0^1 G |𝔐|² = ∑_q μ²(q)/φ(q)² ∫_{|β|≤δ_q} |Y|^{−2} ∑_{a∈𝒜_q} G(a/q+β) dβ`. -/
theorem P2_5_weight_sq {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) {G : ℝ → ℝ} (hper : Function.Periodic G 1)
    (hint : IntervalIntegrable G volume 0 1) :
    ∫ α in (0 : ℝ)..1, G α * ‖Mfun N α‖ ^ 2 =
      ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
        ∫ β in (-delta (Qn N) q)..(delta (Qn N) q), (‖Yb N β‖ ^ 2)⁻¹ *
          ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), G ((a : ℚ) / q + β) := by
  have hint' : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b =>
    hper.intervalIntegrable₀ one_ne_zero (by simpa using hint) a b
  have hMb : ∀ α, ‖‖Mfun N α‖ ^ 2‖ ≤ (lam * N) ^ 2 := fun α => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_Mfun_le hN hQ α) 2
  have hmeas : AEStronglyMeasurable (fun α => ‖Mfun N α‖ ^ 2) volume :=
    ((measurable_Mfun N).norm.pow_const 2).aestronglyMeasurable
  have hPhi : IntervalIntegrable (fun α => G α * ‖Mfun N α‖ ^ 2) volume 0 1 :=
    ⟨(hint' 0 1).1.mul_bdd hmeas.restrict (ae_of_all _ hMb), (hint' 0 1).2.mul_bdd hmeas.restrict (ae_of_all _ hMb)⟩
  rw [integral_cores hQ (fun α => by rw [hper α, Mfun_periodic N α]) hPhi
    (fun α h => by rw [Mfun_eq_zero_off hQ h, norm_zero]; ring)]
  have hstep : ∀ x ∈ Fpt (Qn N),
      ∫ β in (-delta (Qn N) x.den)..(delta (Qn N) x.den), G (x + β) * ‖Mfun N (x + β)‖ ^ 2 =
      ∫ β in (-delta (Qn N) x.den)..(delta (Qn N) x.den),
        ((ArithmeticFunction.moebius x.den : ℤ) : ℝ) ^ 2 / (Nat.totient x.den : ℝ) ^ 2 *
          ((‖Yb N β‖ ^ 2)⁻¹ * G (x + β)) := by
    intro x hx
    refine intervalIntegral.integral_congr fun β hβ => ?_
    have hd0 := delta_pos (by omega : 1 ≤ Qn N) x.den_pos
    rw [Mfun_core0 hQ hx (mem_uIcc_abs hd0.le hβ), norm_mul, norm_div, norm_inv, Complex.norm_intCast,
      Complex.norm_natCast, mul_pow, div_pow, sq_abs, inv_pow]
    ring
  rw [Finset.sum_congr rfl hstep]
  rw [sum_cores_eq (Qn N) (fun x q β => ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2 *
    ((‖Yb N β‖ ^ 2)⁻¹ * G ((x : ℝ) + β)))]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hcY : ContinuousOn (fun β : ℝ => (‖Yb N β‖ ^ 2)⁻¹) (uIcc (-delta (Qn N) q) (delta (Qn N) q)) :=
    (Continuous.continuousOn (by
      refine Continuous.inv₀ (by unfold Yb; fun_prop) fun β h => ?_
      exact Yb_ne_zero hN β (by simpa using h)))
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.mul_sum, ← intervalIntegral.integral_finset_sum]
  · congr 1
    refine intervalIntegral.integral_congr fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast; ring_nf
  · intro a _
    exact (intervalIntegrable_comp_add hint' _ _ _).continuousOn_mul hcY

/-- `e(−n(α + 1)) = e(−nα)` for `n ∈ ℤ`. -/
lemma eAdd_neg_int_add_one (n : ℤ) (α : ℝ) : eAdd (-(n : ℝ) * (α + 1)) = eAdd (-(n : ℝ) * α) := by
  rw [show -(n : ℝ) * (α + 1) = -(n : ℝ) * α + ((-n : ℤ) : ℝ) by push_cast; ring, ← eAdd_add]
  have : eAdd ((-n : ℤ) : ℝ) = 1 := by
    unfold eAdd
    rw [show 2 * (Real.pi : ℂ) * I * (((-n : ℤ) : ℝ) : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [this, mul_one]

/-- **Lemma 4.3(5), for the Fourier coefficients of `𝔐²`** (use: Lemma `lem:P4b`(1)):
`(𝔐²)^(n) = ∑_q μ²(q)/φ(q)² (∑_{a∈𝒜_q} e(−an/q)) ∫_{|β|≤δ_q} Y(β)^{−2} e(−nβ) dβ`. -/
theorem P2_5_coeff_Msq {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) (n : ℤ) :
    fourierCoeffOn (zero_lt_one' ℝ) (fun α => Mfun N α ^ 2) n =
      ∑ q ∈ Finset.Icc 1 (Qn N), (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) ^ 2 *
        ((∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q), eAdd (-(n : ℝ) * ((a : ℚ) / q : ℚ))) *
          ∫ β in (-delta (Qn N) q)..(delta (Qn N) q), (Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β)) := by
  rw [fourierCoeffOn_eq_integral_eAdd]
  have hcont : Continuous fun α : ℝ => eAdd (-(n : ℝ) * α) :=
    continuous_eAdd.comp (continuous_const.mul continuous_id)
  have hMb : ∀ α, ‖Mfun N α ^ 2‖ ≤ (lam * N) ^ 2 := fun α => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_Mfun_le hN hQ α) 2
  have hPhi : IntervalIntegrable (fun α => eAdd (-(n : ℝ) * α) * Mfun N α ^ 2) volume 0 1 := by
    refine (intervalIntegrable_of_bound ?_ (C := (lam * N) ^ 2) hMb 0 1).continuousOn_mul hcont.continuousOn
    exact ((measurable_Mfun N).pow_const 2).aestronglyMeasurable
  rw [integral_cores hQ (fun α => by rw [eAdd_neg_int_add_one n α, Mfun_periodic N α]) hPhi
    (fun α h => by rw [Mfun_eq_zero_off hQ h]; ring)]
  have hstep : ∀ x ∈ Fpt (Qn N),
      ∫ β in (-delta (Qn N) x.den)..(delta (Qn N) x.den), eAdd (-(n : ℝ) * ((x : ℝ) + β)) * Mfun N (x + β) ^ 2 =
      ∫ β in (-delta (Qn N) x.den)..(delta (Qn N) x.den),
        (((ArithmeticFunction.moebius x.den : ℤ) : ℂ) / (Nat.totient x.den : ℂ)) ^ 2 *
          (eAdd (-(n : ℝ) * (x : ℝ)) * ((Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β))) := by
    intro x hx
    refine intervalIntegral.integral_congr fun β hβ => ?_
    have hd0 := delta_pos (by omega : 1 ≤ Qn N) x.den_pos
    rw [Mfun_core0 hQ hx (mem_uIcc_abs hd0.le hβ),
      show -(n : ℝ) * ((x : ℝ) + β) = -(n : ℝ) * (x : ℝ) + -(n : ℝ) * β by ring, ← eAdd_add]
    ring
  rw [Finset.sum_congr rfl hstep]
  rw [sum_cores_eq (Qn N) (fun x q β => (((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ)) ^ 2 *
    (eAdd (-(n : ℝ) * (x : ℝ)) * ((Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β))))]
  refine Finset.sum_congr rfl fun q hq => ?_
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- **Lemma 4.3(5), last identity** (use: Lemma `lem:P4a`(4)):
`∫_0^1 |𝔐|² = ∑_{q≤Q} μ²(q)/φ(q) · (λN/π) arctan(πλN/(qQ))`. -/
theorem P2_5_L2 {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) :
    ∫ α in (0 : ℝ)..1, ‖Mfun N α‖ ^ 2 =
      ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 / (Nat.totient q : ℝ) *
        (lam * N / Real.pi * Real.arctan (Real.pi * (lam * N) / ((q : ℝ) * (Qn N : ℝ)))) := by
  have h := P2_5_weight_sq hN hQ (G := fun _ => (1 : ℝ)) (fun _ => rfl) intervalIntegrable_const
  simp only [one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
  have hcard : ((Finset.range q).filter (fun a => a.Coprime q)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext a; simp [Nat.coprime_comm]
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  rw [intervalIntegral.integral_mul_const, integral_core_normYb_sq hN]
  have hν := nu_pos_of hN
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hQ0 : (0 : ℝ) < Qn N := by exact_mod_cast (by omega : 0 < Qn N)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have harg : 2 * Real.pi * delta (Qn N) q / nu N = Real.pi * (lam * N) / ((q : ℝ) * (Qn N : ℝ)) := by
    unfold delta nu; field_simp
  rw [harg]
  have hnu : nu N = 1 / (lam * N) := rfl
  rw [hnu]
  field_simp

end

end Goldbach.Analytic.Farey
