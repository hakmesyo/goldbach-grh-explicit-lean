/-
Faz 5 M2. **Lemma W (W3)** — paper Lemma 5.6 (`lem:W`, "Window counts"), s5_explicit.tex; notes
`code/notes/lemmas_4c_part3.md` §11 (Lemma W). Hypotheses: only `D1_used` (for `q > 1`; definitions.md
Sürüm 1.4, implied by `D1_BMOR` via `Goldbach.D1_BMOR_imp_D1_used`) and `D2_BW` (for `q = 1`); GRH is not used.

Notation (paper §2, `s2_inputs.tex`): `𝒵(χ)` = zeros `ρ = β + iγ` of `L(s,χ)` with `0 < β < 1`,
with multiplicity; `ℓ_q(t) = log(q(t+2)/(2π))`, `M_q(t) = (t/π) log(qt/(2πe))`,
`𝓔(ℓ) = 0.22737ℓ + 2log(1+ℓ) − 0.5`, `R₂(t) = 0.11200 log t + 0.12567 log log t + 3.77417`.

The constant `c_χ = cW q` is explicit (it depends only on `q`):
* `q > 1`: `cW q = max((4/π + 6)(1 + log q), K_q / log 8)` with
  `B₀(q) = max(6, 2π e^{1.567}/q − 1)` and `K_q = max(0, M_q(B₀+3) + 1/4 + 𝓔(ℓ_q(B₀+3)))`
  (the (D1) bound for `N(B₀+3, χ)`, which the paper calls "finite by (W1)");
* `q = 1`: `cW 1 = max(4/π + 4(0.11200 + 0.12567 + 3.77417), K_1 / log 8)` with
  `K_1 = 2 max(0, M_ζ(9) + R₂(9))`, `M_ζ(t) = (t/2π) log(t/(2πe))` (the (D2) bound for
  `N(9, 𝟏) = 2 N_ζ(9)`).
The coefficients `(4/π + 6)(1 + log q)` and `4/π + 4(0.11200 + 0.12567 + 3.77417)` are the
paper's. `dist(0, [a,b]) = max(0, a, −b)` for `a ≤ b` (`distZero`, `distZero_eq_infDist`).
-/
import Goldbach.Analytic.ZeroSets

open Complex Set Metric Filter Topology

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

/-! ## Window sets and counts -/

/-- The zeros of `L(·,χ)` in `0 < Re < 1` with ordinate in `[a, b]`. -/
def zeroWindow {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℝ) : Set ℂ :=
  {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ a ≤ ρ.im ∧ ρ.im ≤ b ∧ LFunction χ ρ = 0}

/-- Number of ordinates of `𝒵(χ)` in `[a, b]`, counted with multiplicity. -/
def windowCount {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℝ) : ℕ :=
  ∑ᶠ ρ ∈ zeroWindow χ a b, analyticOrderNatAt (LFunction χ) ρ

/-- `dist(0, [a, b])` for `a ≤ b`. -/
def distZero (a b : ℝ) : ℝ := max 0 (max a (-b))

lemma distZero_nonneg (a b : ℝ) : 0 ≤ distZero a b := le_max_left _ _

/-- `distZero a b` is the distance from `0` to the interval `[a, b]` (`a ≤ b`). -/
theorem distZero_eq_infDist {a b : ℝ} (hab : a ≤ b) :
    distZero a b = Metric.infDist (0 : ℝ) (Icc a b) := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.2 hab
  apply le_antisymm
  · rw [Metric.le_infDist hne]  -- distZero ≤ dist 0 t for all t
    intro t ht
    rw [Real.dist_eq, zero_sub, abs_neg]
    simp only [distZero]
    refine max_le (abs_nonneg t) (max_le ?_ ?_)
    · exact le_trans ht.1 (le_abs_self t)
    · exact le_trans (neg_le_neg ht.2) (neg_le_abs t)
  · simp only [distZero]
    rcases le_or_gt a 0 with ha | ha
    · rcases le_or_gt 0 b with hb | hb
      · have : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
        rw [Metric.infDist_zero_of_mem this]; exact le_max_left _ _
      · refine le_trans (Metric.infDist_le_dist_of_mem (right_mem_Icc.2 hab)) ?_
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_neg hb]
        exact le_trans (le_max_right a (-b)) (le_max_right _ _)
    · refine le_trans (Metric.infDist_le_dist_of_mem (left_mem_Icc.2 hab)) ?_
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos ha]
      exact le_trans (le_max_left a (-b)) (le_max_right _ _)

lemma abs_le_distZero_add {a b t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) :
    |t| ≤ distZero a b + (b - a) := by
  simp only [distZero]
  rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · rcases le_or_gt a 0 with ha | ha
    · nlinarith [le_max_left 0 (max a (-b))]
    · nlinarith [le_max_left a (-b), le_max_right 0 (max a (-b))]
  · rcases le_or_gt 0 b with hb | hb
    · nlinarith [le_max_left 0 (max a (-b))]
    · nlinarith [le_max_right a (-b), le_max_right 0 (max a (-b))]

lemma distZero_le_abs {a b t : ℝ} (h1 : a ≤ t) (h2 : t ≤ b) : distZero a b ≤ |t| := by
  simp only [distZero]
  refine max_le (abs_nonneg t) (max_le ?_ ?_)
  · exact le_trans h1 (le_abs_self t)
  · exact le_trans (neg_le_neg h2) (neg_le_abs t)

/-! ## Finite sums over finite sets of naturals -/

lemma finsum_mem_le_of_subset {α : Type*} {f : α → ℕ} {s t : Set α} (h : s ⊆ t)
    (ht : t.Finite) : ∑ᶠ i ∈ s, f i ≤ ∑ᶠ i ∈ t, f i := by
  have := finsum_mem_union (f := f) (Set.disjoint_sdiff_right (s := s) (t := t))
    (ht.subset h) (ht.sdiff)
  rw [Set.union_sdiff_cancel h] at this
  rw [this]; exact Nat.le_add_right _ _

lemma finsum_mem_add_le {α : Type*} {f : α → ℕ} {s t u : Set α} (hst : Disjoint s t)
    (hsub : s ∪ t ⊆ u) (hu : u.Finite) :
    ∑ᶠ i ∈ s, f i + ∑ᶠ i ∈ t, f i ≤ ∑ᶠ i ∈ u, f i := by
  rw [← finsum_mem_union hst (hu.subset (subset_union_left.trans hsub))
    (hu.subset (subset_union_right.trans hsub))]
  exact finsum_mem_le_of_subset hsub hu

/-! ## Window sets inside the counting sets -/

variable {q : ℕ} [NeZero q]

lemma windowCount_le_zeroCountL {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {a b T : ℝ}
    (h : ∀ t, a ≤ t → t ≤ b → |t| ≤ T) : windowCount χ a b ≤ Goldbach.zeroCountL χ T := by
  refine finsum_mem_le_of_subset ?_ (bmorZeroSet_finite hχ T)
  rintro ρ ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h ρ.im h3 h4, h5⟩

lemma zeroCountL_add_windowCount_le {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {a b T₁ T₂ : ℝ} (hlow : ∀ t, a ≤ t → t ≤ b → T₁ < |t|) (hup : ∀ t, a ≤ t → t ≤ b → |t| ≤ T₂)
    (h12 : T₁ ≤ T₂) :
    Goldbach.zeroCountL χ T₁ + windowCount χ a b ≤ Goldbach.zeroCountL χ T₂ := by
  refine finsum_mem_add_le ?_ ?_ (bmorZeroSet_finite hχ T₂)
  · rw [Set.disjoint_left]
    rintro ρ ⟨-, -, h3, -⟩ ⟨-, -, h3', h4', -⟩
    linarith [hlow ρ.im h3' h4']
  · rintro ρ (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact ⟨h1, h2, le_trans h3 h12, h4⟩
    · exact ⟨h1, h2, hup ρ.im h3 h4, h5⟩

lemma windowCount_modOne (χ : DirichletCharacter ℂ 1) (a b : ℝ) :
    windowCount χ a b = ∑ᶠ ρ ∈ zeroWindow χ a b, analyticOrderNatAt riemannZeta ρ := by
  unfold windowCount; rw [LFunction_modOne_eq]

lemma zeroCountZeta_add_windowCount_le (χ : DirichletCharacter ℂ 1) {a b T₁ T₂ : ℝ}
    (ha : T₁ < a) (hb : b ≤ T₂) (h0 : 0 ≤ T₁) (h12 : T₁ ≤ T₂) :
    Goldbach.zeroCountZeta T₁ + windowCount χ a b ≤ Goldbach.zeroCountZeta T₂ := by
  rw [windowCount_modOne]
  refine finsum_mem_add_le ?_ ?_ (bwZeroSet_finite T₂)
  · rw [Set.disjoint_left]
    rintro ρ ⟨-, -, -, h4, -⟩ ⟨-, -, h3', -, -⟩
    linarith
  · rintro ρ (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact ⟨h1, h2, h3, le_trans h4 h12, h5⟩
    · refine ⟨h1, h2, by linarith, le_trans h4 hb, ?_⟩
      simpa [LFunction_modOne_eq] using h5

/-- Conjugation symmetry of window counts for `ζ`. -/
lemma windowCount_modOne_neg (χ : DirichletCharacter ℂ 1) (a b : ℝ) :
    windowCount χ a b = windowCount χ (-b) (-a) := by
  have hS : zeroWindow χ (-b) (-a) = (starRingEnd ℂ) '' zeroWindow χ a b := by
    ext ρ
    simp only [zeroWindow, LFunction_modOne_eq, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨starRingEnd ℂ ρ, ⟨by simpa using h1, by simpa using h2, ?_, ?_, ?_⟩, by simp⟩
      · simp only [conj_im]; linarith
      · simp only [conj_im]; linarith
      · rw [riemannZeta_conj, h5, map_zero]
    · rintro ⟨σ, ⟨h1, h2, h3, h4, h5⟩, rfl⟩
      refine ⟨by simpa using h1, by simpa using h2, ?_, ?_, ?_⟩
      · simp only [conj_im]; linarith
      · simp only [conj_im]; linarith
      · rw [riemannZeta_conj, h5, map_zero]
  have hinj : InjOn (starRingEnd ℂ) (zeroWindow χ a b) := fun x _ y _ h => by
    simpa using congrArg (starRingEnd ℂ) h
  rw [windowCount_modOne, windowCount_modOne, hS, finsum_mem_image hinj]
  refine finsum_mem_congr rfl fun ρ hρ => ?_
  have hρ1 : ρ ≠ 1 := fun h => by
    obtain ⟨-, h2, -⟩ := hρ; rw [h] at h2; simp at h2
  exact (analyticOrderNatAt_riemannZeta_conj ρ hρ1).symm

/-! ## The functions of (D1), (D2) -/

/-- `M_q(T) = (T/π) log(qT/(2πe))` (exactly the expression inside `D1_BMOR` and `D1_used`). -/
def Mq (q : ℝ) (T : ℝ) : ℝ := (T / Real.pi) * Real.log (q * T / (2 * Real.pi * Real.exp 1))

/-- `𝓔(ℓ) = 0.22737ℓ + 2 log(1+ℓ) − 0.5`. -/
def Ecal (ℓ : ℝ) : ℝ := 22737 / 100000 * ℓ + 2 * Real.log (1 + ℓ) - 1 / 2

/-- `M_ζ(T) = (T/2π) log(T/(2πe))` (exactly the expression inside `D2_BW`). -/
def Mz (T : ℝ) : ℝ := T / (2 * Real.pi) * Real.log (T / (2 * Real.pi * Real.exp 1))

/-- `R₂(T) = 0.11200 log T + 0.12567 log log T + 3.77417`. -/
def R2 (T : ℝ) : ℝ :=
  14 / 125 * Real.log T + 12567 / 100000 * Real.log (Real.log T) + 377417 / 100000

/-- `0.11200 + 0.12567 + 3.77417`. -/
def SW : ℝ := 14 / 125 + 12567 / 100000 + 377417 / 100000

/-- `B₀(q) = max(6, 2π e^{1.567}/q − 1)`. -/
def B0 (q : ℕ) : ℝ := max 6 (2 * Real.pi * Real.exp (1567 / 1000) / q - 1)

/-- (D1) bound for `N(B₀(q)+3, χ)`: `max(0, M_q(T) + 1/4 + 𝓔(ℓ_q(T)))`, `T = B₀(q)+3`. -/
def KD1 (q : ℕ) : ℝ := max 0 (Mq q (B0 q + 3) + 1 / 4 + Ecal (Goldbach.bmorEll q (B0 q + 3)))

/-- (D2) bound for `N(9, 𝟏) = 2 N_ζ(9)`: `2 max(0, M_ζ(9) + R₂(9))`. -/
def KZ : ℝ := 2 * max 0 (Mz 9 + R2 9)

/-- **The explicit constant `c_χ` of Lemma W (W3)** (depends only on `q`). -/
def cW (q : ℕ) : ℝ :=
  if q = 1 then max (4 / Real.pi + 4 * SW) (KZ / Real.log 8)
  else max ((4 / Real.pi + 6) * (1 + Real.log q)) (KD1 q / Real.log 8)

/-! ## Real-variable estimates -/

lemma xlog_diff {κ T₁ T₂ : ℝ} (hκ : 0 < κ) (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    T₂ * (Real.log (κ * T₂) - 1) - T₁ * (Real.log (κ * T₁) - 1) ≤
      (T₂ - T₁) * Real.log (κ * T₂) := by
  have h2 : 0 < T₂ := lt_of_lt_of_le h1 h12
  have hlog : Real.log (κ * T₂) - Real.log (κ * T₁) ≤ T₂ / T₁ - 1 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    have : κ * T₂ / (κ * T₁) = T₂ / T₁ := by field_simp
    rw [this]; exact Real.log_le_sub_one_of_pos (by positivity)
  have h3 : T₁ * (Real.log (κ * T₂) - Real.log (κ * T₁)) ≤ T₂ - T₁ := by
    have := mul_le_mul_of_nonneg_left hlog h1.le
    have e : T₁ * (T₂ / T₁ - 1) = T₂ - T₁ := by field_simp
    rw [mul_sub]; linarith
  nlinarith [h3]

lemma log_div_two_pi_e {x : ℝ} (hx : 0 < x) :
    Real.log (x / (2 * Real.pi * Real.exp 1)) = Real.log (x / (2 * Real.pi)) - 1 := by
  rw [show x / (2 * Real.pi * Real.exp 1) = x / (2 * Real.pi) / Real.exp 1 by ring,
    Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]

lemma Mq_diff {q T₁ T₂ : ℝ} (hq : 0 < q) (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    Mq q T₂ - Mq q T₁ ≤ (T₂ - T₁) / Real.pi * Real.log (q / (2 * Real.pi) * T₂) := by
  have h2 : 0 < T₂ := lt_of_lt_of_le h1 h12
  have hk : 0 < q / (2 * Real.pi) := by positivity
  have e1 : ∀ T, 0 < T → Mq q T = T * (Real.log (q / (2 * Real.pi) * T) - 1) / Real.pi := by
    intro T hT
    unfold Mq
    rw [log_div_two_pi_e (by positivity),
      show q * T / (2 * Real.pi) = q / (2 * Real.pi) * T by ring]
    ring
  rw [e1 T₂ h2, e1 T₁ h1, ← sub_div]
  exact le_trans (div_le_div_of_nonneg_right (xlog_diff hk h1 h12) Real.pi_pos.le)
    (le_of_eq (by ring))

lemma Mz_diff {T₁ T₂ : ℝ} (h1 : 0 < T₁) (h12 : T₁ ≤ T₂) :
    Mz T₂ - Mz T₁ ≤ (T₂ - T₁) / (2 * Real.pi) * Real.log (1 / (2 * Real.pi) * T₂) := by
  have h2 : 0 < T₂ := lt_of_lt_of_le h1 h12
  have hk : 0 < 1 / (2 * Real.pi) := by positivity
  have e1 : ∀ T, 0 < T →
      Mz T = T * (Real.log (1 / (2 * Real.pi) * T) - 1) / (2 * Real.pi) := by
    intro T hT
    unfold Mz
    rw [log_div_two_pi_e hT, show T / (2 * Real.pi) = 1 / (2 * Real.pi) * T by ring]
    ring
  rw [e1 T₂ h2, e1 T₁ h1, ← sub_div]
  exact le_trans (div_le_div_of_nonneg_right (xlog_diff hk h1 h12) (by positivity))
    (le_of_eq (by ring))

lemma Ecal_le {ℓ : ℝ} (h : 0 ≤ ℓ) : Ecal ℓ ≤ 3 * ℓ := by
  unfold Ecal
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + ℓ by linarith)
  linarith

/-- `𝓔(ℓ) + 1/4 ≤ 3ℓ` for `ℓ ≥ 0` (`𝓔(ℓ) ≤ 2.22737ℓ − 1/2`). Used in (W3) with `D1_used`, where the parity
terms `−χ(−1)/4` no longer cancel and `+1/2` appears (`reviews/20261127-2320-critic.md` (b)). -/
lemma Ecal_add_quarter_le {ℓ : ℝ} (h : 0 ≤ ℓ) : Ecal ℓ + 1 / 4 ≤ 3 * ℓ := by
  unfold Ecal
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + ℓ by linarith)
  linarith

lemma one_le_log_add_eight {B : ℝ} (hB : 0 ≤ B) : 1 ≤ Real.log (B + 8) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

lemma R2_le {T B : ℝ} (hT : Real.exp 1 ≤ T) (hTB : T ≤ B + 8) (hB : 0 ≤ B) :
    R2 T ≤ SW * Real.log (B + 8) := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  have hlogT : 1 ≤ Real.log T := by rwa [Real.le_log_iff_exp_le hT0]
  have hlB : Real.log T ≤ Real.log (B + 8) := Real.log_le_log hT0 hTB
  have hll : Real.log (Real.log T) ≤ Real.log T := by
    have := Real.log_le_sub_one_of_pos (show 0 < Real.log T by linarith); linarith
  have h8 := one_le_log_add_eight hB
  unfold R2 SW
  nlinarith

/-! ## (D1), (D2) in real form -/

/-- (D1) in real form (`D1_used`, definitions.md Sürüm 1.4): for `ℓ > 1.567`,
`M_q(T) − 1/4 − 𝓔(ℓ) ≤ N(T,χ) ≤ max(0, M_q(T) + 1/4 + 𝓔(ℓ))`. (Before Sürüm 1.4 this lemma stated
`|N − (M_q − Re χ(−1)/4)| ≤ 𝓔(ℓ)` from `D1_BMOR`; geçersiz.) -/
lemma D1_two_sided (hD1 : Goldbach.D1_used) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T) (hℓ : 1567 / 1000 < Goldbach.bmorEll q T) :
    Mq q T - 1 / 4 - Ecal (Goldbach.bmorEll q T) ≤ (Goldbach.zeroCountL χ T : ℝ) ∧
      (Goldbach.zeroCountL χ T : ℝ) ≤ max 0 (Mq q T + 1 / 4 + Ecal (Goldbach.bmorEll q T)) :=
  ⟨(hD1 q χ hχ hq T hT).2 hℓ, (hD1 q χ hχ hq T hT).1⟩

/-- Upper half of (D1) (`D1_used`), every `ℓ`: `N(T,χ) ≤ max(0, M_q(T) + 1/4 + 𝓔(ℓ))`. -/
lemma D1_upper (hD1 : Goldbach.D1_used) {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T) :
    (Goldbach.zeroCountL χ T : ℝ) ≤ max 0 (Mq q T + 1 / 4 + Ecal (Goldbach.bmorEll q T)) :=
  (hD1 q χ hχ hq T hT).1

lemma D2_two_sided (hD2 : Goldbach.D2_BW) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    |(Goldbach.zeroCountZeta T : ℝ) - Mz T| ≤ R2 T :=
  hD2 T hT

/-! ## Lemma W (W3) -/

lemma cW_nonneg (q : ℕ) : 0 ≤ cW q := by
  unfold cW; split_ifs
  · exact le_max_of_le_left (by unfold SW; positivity)
  · exact le_max_of_le_left (mul_nonneg (by positivity)
      (by have := Real.log_natCast_nonneg q; linarith))

lemma le_cW_log (q : ℕ) {K : ℝ} (hK : K / Real.log 8 ≤ cW q) {B : ℝ} (hB : 0 ≤ B) :
    K ≤ cW q * Real.log (B + 8) := by
  have hl8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have : K ≤ cW q * Real.log 8 := by rwa [div_le_iff₀ hl8] at hK
  exact le_trans this (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by norm_num) (by linarith)) (cW_nonneg q))

/-- (W3) for `q > 1` (uses only (D1) in the form `D1_used`; the lower half is used only at `T = B − 1` with
`ℓ > 1.567`). -/
theorem lemmaW3_gt_one (hD1 : Goldbach.D1_used) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 1 < q) {a b : ℝ} (_hab : a ≤ b) (hlen : b - a ≤ 3) :
    (windowCount χ a b : ℝ) ≤ cW q * Real.log (distZero a b + 8) := by
  have hB0 : 0 ≤ distZero a b := distZero_nonneg a b
  have hq1 : q ≠ 1 := by omega
  have hcW : cW q = max ((4 / Real.pi + 6) * (1 + Real.log q)) (KD1 q / Real.log 8) := by
    simp [cW, hq1]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rcases le_or_gt (distZero a b) (B0 q) with hsmall | hbig
  · have h1 : windowCount χ a b ≤ Goldbach.zeroCountL χ (B0 q + 3) :=
      windowCount_le_zeroCountL hχ (fun t ht1 ht2 => by
        have := abs_le_distZero_add ht1 ht2; linarith)
    have h6 : (6 : ℝ) ≤ B0 q := le_max_left _ _
    have h2 := D1_upper hD1 hχ hq (T := B0 q + 3) (by linarith)
    have h3 : (windowCount χ a b : ℝ) ≤ KD1 q := le_trans (by exact_mod_cast h1) h2
    exact le_trans h3 (le_cW_log q (by rw [hcW]; exact le_max_right _ _) hB0)
  · set B := distZero a b with hBdef
    have h6 : (6 : ℝ) < B := lt_of_le_of_lt (le_max_left _ _) hbig
    have hcount := zeroCountL_add_windowCount_le hχ (a := a) (b := b) (T₁ := B - 1) (T₂ := B + 3)
      (fun t ht1 ht2 => by have := distZero_le_abs ht1 ht2; linarith)
      (fun t ht1 ht2 => by have := abs_le_distZero_add ht1 ht2; linarith) (by linarith)
    have hl1 : 1567 / 1000 < Goldbach.bmorEll q (B - 1) := by
      unfold Goldbach.bmorEll
      have hB1 : 0 < B - 1 + 2 := by linarith
      rw [Real.lt_log_iff_exp_lt (by positivity), lt_div_iff₀ (by positivity)]
      have h' : 2 * Real.pi * Real.exp (1567 / 1000) / q < B + 1 := by
        have := lt_of_le_of_lt (le_max_right _ _) hbig; linarith
      rw [div_lt_iff₀ hqpos] at h'
      rw [show (q : ℝ) * (B - 1 + 2) = (B + 1) * q by ring]
      linarith
    have hl2 : 1567 / 1000 < Goldbach.bmorEll q (B + 3) := by
      refine lt_of_lt_of_le hl1 ?_
      unfold Goldbach.bmorEll
      have hB1 : 0 < B - 1 + 2 := by linarith
      exact Real.log_le_log (by positivity) (by gcongr; linarith)
    have hD₁ := (D1_two_sided hD1 hχ hq (T := B - 1) (by linarith) hl1).1
    have hD₂ := D1_upper hD1 hχ hq (T := B + 3) (by linarith)
    have hc3 : (Goldbach.zeroCountL χ (B - 1) : ℝ) + windowCount χ a b ≤
        Goldbach.zeroCountL χ (B + 3) := by exact_mod_cast hcount
    have hN1 : (0 : ℝ) ≤ Goldbach.zeroCountL χ (B - 1) := Nat.cast_nonneg _
    have hB8 : 0 ≤ Real.log (B + 8) := le_trans zero_le_one (one_le_log_add_eight hB0)
    rcases le_or_gt (Mq q (B + 3) + 1 / 4 + Ecal (Goldbach.bmorEll q (B + 3))) 0 with hneg | hpos
    · -- the upper bound at `B + 3` is `0`: no zeros up to height `B + 3`
      rw [max_eq_left hneg] at hD₂
      have : (windowCount χ a b : ℝ) ≤ 0 := by linarith
      exact le_trans this (mul_nonneg (cW_nonneg q) hB8)
    rw [max_eq_right hpos.le] at hD₂
    have hW : (windowCount χ a b : ℝ) ≤ Mq q (B + 3) - Mq q (B - 1) +
        (Ecal (Goldbach.bmorEll q (B + 3)) + 1 / 4) + (Ecal (Goldbach.bmorEll q (B - 1)) + 1 / 4) := by
      linarith
    have hlq : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    set X := Real.log q + Real.log (B + 8) with hX
    have hlogle : ∀ y : ℝ, 0 < y → y ≤ B + 8 →
        Real.log ((q : ℝ) * y / (2 * Real.pi)) ≤ X := by
      intro y hy hyB
      rw [hX, ← Real.log_mul hqpos.ne' (by linarith)]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 : (q : ℝ) * y ≤ q * (B + 8) := mul_le_mul_of_nonneg_left hyB hqpos.le
      have h2 : (q : ℝ) * (B + 8) ≤ q * (B + 8) * (2 * Real.pi) :=
        le_mul_of_one_le_right (mul_nonneg hqpos.le (by linarith)) h2pi
      linarith
    have hM := Mq_diff hqpos (T₁ := B - 1) (T₂ := B + 3) (by linarith) (by linarith)
    have hMq : Mq q (B + 3) - Mq q (B - 1) ≤ 4 / Real.pi * X := by
      refine le_trans hM ?_
      rw [show B + 3 - (B - 1) = 4 by ring,
        show (q : ℝ) / (2 * Real.pi) * (B + 3) = q * (B + 3) / (2 * Real.pi) by ring]
      exact mul_le_mul_of_nonneg_left (hlogle (B + 3) (by linarith) (by linarith))
        (by positivity)
    have hE : ∀ T : ℝ, 1567 / 1000 < Goldbach.bmorEll q T → 0 < T → T + 2 ≤ B + 8 →
        Ecal (Goldbach.bmorEll q T) + 1 / 4 ≤ 3 * X := by
      intro T hT hT0 hTB
      refine le_trans (Ecal_add_quarter_le (by linarith)) ?_
      have := hlogle (T + 2) (by linarith) hTB
      unfold Goldbach.bmorEll; linarith
    have hE1 := hE (B - 1) hl1 (by linarith) (by linarith)
    have hE2 := hE (B + 3) hl2 (by linarith) (by linarith)
    have h8 := one_le_log_add_eight hB0
    have key : (windowCount χ a b : ℝ) ≤ (4 / Real.pi + 6) * X := by
      have e : (4 / Real.pi + 6) * X = 4 / Real.pi * X + 6 * X := by ring
      rw [e]; linarith
    have hfin : (4 / Real.pi + 6) * X ≤
        (4 / Real.pi + 6) * (1 + Real.log q) * Real.log (B + 8) := by
      have : X ≤ (1 + Real.log q) * Real.log (B + 8) := by rw [hX]; nlinarith
      calc (4 / Real.pi + 6) * X ≤ (4 / Real.pi + 6) * ((1 + Real.log q) * Real.log (B + 8)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring
    have hc : (4 / Real.pi + 6) * (1 + Real.log q) ≤ cW q := by
      rw [hcW]; exact le_max_left _ _
    calc (windowCount χ a b : ℝ) ≤ (4 / Real.pi + 6) * X := key
      _ ≤ _ := hfin
      _ ≤ cW q * Real.log (B + 8) := mul_le_mul_of_nonneg_right hc (by linarith)

/-- (W3) for `q = 1`, window on the positive side (uses only (D2)). -/
lemma lemmaW3_one_pos (hD2 : Goldbach.D2_BW) (χ : DirichletCharacter ℂ 1) {a b : ℝ}
    (_hab : a ≤ b) (hlen : b - a ≤ 3) (ha : 6 < a) :
    (windowCount χ a b : ℝ) ≤ (4 / Real.pi + 4 * SW) * Real.log (a + 8) := by
  have hcount := zeroCountZeta_add_windowCount_le χ (a := a) (b := b) (T₁ := a - 1)
    (T₂ := a + 3) (by linarith) (by linarith) (by linarith) (by linarith)
  have he := Real.exp_one_lt_d9
  have hD₁ := abs_le.1 (D2_two_sided hD2 (T := a - 1) (by linarith))
  have hD₂ := abs_le.1 (D2_two_sided hD2 (T := a + 3) (by linarith))
  have hW : (windowCount χ a b : ℝ) ≤ Mz (a + 3) - Mz (a - 1) + R2 (a + 3) + R2 (a - 1) := by
    have : (Goldbach.zeroCountZeta (a - 1) : ℝ) + windowCount χ a b ≤
        Goldbach.zeroCountZeta (a + 3) := by exact_mod_cast hcount
    linarith [hD₁.1, hD₂.2]
  have ha0 : (0 : ℝ) ≤ a := by linarith
  set L := Real.log (a + 8) with hL
  have h8 : 1 ≤ L := one_le_log_add_eight ha0
  have hR1 := R2_le (T := a - 1) (B := a) (by linarith) (by linarith) ha0
  have hR2 := R2_le (T := a + 3) (B := a) (by linarith) (by linarith) ha0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hMz : Mz (a + 3) - Mz (a - 1) ≤ 4 / Real.pi * L := by
    refine le_trans (Mz_diff (T₁ := a - 1) (T₂ := a + 3) (by linarith) (by linarith)) ?_
    have hlog : Real.log (1 / (2 * Real.pi) * (a + 3)) ≤ L := by
      refine Real.log_le_log (by positivity) ?_
      have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
      nlinarith
    rw [show a + 3 - (a - 1) = 4 by ring]
    calc 4 / (2 * Real.pi) * Real.log (1 / (2 * Real.pi) * (a + 3)) ≤ 4 / (2 * Real.pi) * L :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 4 / Real.pi * L := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          rw [div_le_div_iff₀ (by positivity) hpi]; nlinarith
  have hSW : 0 ≤ SW := by unfold SW; positivity
  have e : (4 / Real.pi + 4 * SW) * L = 4 / Real.pi * L + 4 * (SW * L) := by ring
  rw [e]
  nlinarith

lemma distZero_neg (a b : ℝ) : distZero (-b) (-a) = distZero a b := by
  unfold distZero; rw [neg_neg, max_comm (-b) a]

/-- (W3) for `q = 1` (uses only (D2)). -/
theorem lemmaW3_one (hD2 : Goldbach.D2_BW) (χ : DirichletCharacter ℂ 1) {a b : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 3) :
    (windowCount χ a b : ℝ) ≤ cW 1 * Real.log (distZero a b + 8) := by
  have hB0 : 0 ≤ distZero a b := distZero_nonneg a b
  have hcW : cW 1 = max (4 / Real.pi + 4 * SW) (KZ / Real.log 8) := by simp [cW]
  have hprim : χ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    exact Nat.eq_one_of_dvd_one (DirichletCharacter.conductor_dvd_level χ)
  rcases le_or_gt (distZero a b) 6 with hsmall | hbig
  · have h1 : windowCount χ a b ≤ Goldbach.zeroCountL χ 9 :=
      windowCount_le_zeroCountL hprim (fun t ht1 ht2 => by
        have := abs_le_distZero_add ht1 ht2; linarith)
    rw [lemmaW2] at h1
    have he := Real.exp_one_lt_d9
    have hD := abs_le.1 (D2_two_sided hD2 (T := 9) (by linarith))
    have h3 : (windowCount χ a b : ℝ) ≤ KZ := by
      have : (windowCount χ a b : ℝ) ≤ 2 * (Goldbach.zeroCountZeta 9 : ℝ) := by
        exact_mod_cast h1
      unfold KZ
      linarith [le_max_right 0 (Mz 9 + R2 9)]
    exact le_trans h3 (le_cW_log 1 (by rw [hcW]; exact le_max_right _ _) hB0)
  · have hc : 4 / Real.pi + 4 * SW ≤ cW 1 := by rw [hcW]; exact le_max_left _ _
    have hL : 0 ≤ Real.log (distZero a b + 8) :=
      le_trans zero_le_one (one_le_log_add_eight hB0)
    rcases lt_or_ge 0 a with ha | ha
    · have hBa : distZero a b = a := by
        unfold distZero
        rw [max_eq_left (show -b ≤ a by linarith), max_eq_right (le_of_lt ha)]
      rw [hBa] at hbig hL ⊢
      exact le_trans (lemmaW3_one_pos hD2 χ hab hlen hbig)
        (mul_le_mul_of_nonneg_right hc hL)
    · have hb : b < 0 := by
        by_contra hb; push Not at hb
        have : distZero a b = 0 := by
          unfold distZero; rw [max_eq_left (max_le ha (by linarith))]
        linarith
      have hBb : distZero a b = -b := by
        unfold distZero
        rw [max_eq_right (show a ≤ -b by linarith), max_eq_right (show (0 : ℝ) ≤ -b by linarith)]
      rw [windowCount_modOne_neg χ a b, hBb]
      rw [hBb] at hbig hL
      exact le_trans (lemmaW3_one_pos hD2 χ (by linarith) (by linarith) hbig)
        (mul_le_mul_of_nonneg_right hc hL)

/-- **Lemma W (W3)** — paper Lemma 5.6 (W3), `lem:W`: assume (D1) (in the form `D1_used`, definitions.md
Sürüm 1.4) and (D2)
(`D2_BW`); no hypothesis on the real parts of zeros (no GRH). Let `χ` be primitive of conductor
`q ≥ 1`. Then every closed interval `I = [a, b] ⊂ ℝ` of length at most `3` contains at most
`c_χ log(dist(0, I) + 8)` ordinates of `𝒵(χ)`, counted with multiplicity, where
`c_χ = cW q` is explicit and depends only on `q` (see the module docstring), and
`dist(0, I) = distZero a b` (`distZero_eq_infDist`). -/
theorem lemmaW3 (hD1 : Goldbach.D1_used) (hD2 : Goldbach.D2_BW) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {a b : ℝ} (hab : a ≤ b) (hlen : b - a ≤ 3) :
    (windowCount χ a b : ℝ) ≤ cW q * Real.log (distZero a b + 8) := by
  by_cases hq : q = 1
  · subst hq; exact lemmaW3_one hD2 χ hab hlen
  · exact lemmaW3_gt_one hD1 hχ (by have := NeZero.ne q; omega) hab hlen

end

end Goldbach.Analytic
