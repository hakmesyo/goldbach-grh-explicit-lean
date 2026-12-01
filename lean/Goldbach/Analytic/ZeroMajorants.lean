/-
Faz 5 M4 (part 1). Paper §2 (`sec:zerocount`, the majorants `N⁺_q`, `N⁺_ζ`), Lemma 6.2(4)–(5) first sentences
(`lem:P3d`) and Lemma 6.3 (`lem:Gprime`, "Growth constants"); notes `lemmas_4c_part1.md` P3d, `lemmas_4c_part3.md` §4R.

The majorants are the **certificate's own objects** `Cert.Box.NplusD1`, `Cert.Box.NplusZeta` (`Cert/BoxN0.lean`), not
copies; the constants are `Cert.Box.n0D1 = Estar.Ifin.n0D1`, `Cert.Box.n0Zeta = Estar.Ifin.n0z` (`Cert/Close2d.lean`).

* `zeroCountL_le_NplusD1` : (D1) (in the form `Goldbach.D1_used`, definitions.md Sürüm 1.4; only its upper half
  is used here) ⇒ `N(t,χ) ≤ N⁺_q(t)` for χ primitive mod `q > 1` and **every real** `t`
  (paper: `q ≥ 3`, `t ≥ 0`; a primitive character mod `q > 1` has `q ≥ 3`, `not_isPrimitive_two`);
* `zeroCountZeta_le_NplusZeta` : (D2) ⇒ `N_ζ(t) ≤ N⁺_ζ(t)` for every real `t`;
  `zeroCountL_one_le` : `N(t,𝟏) = 2N_ζ(t) ≤ 2N⁺_ζ(t)`;
* `NplusD1_mono_q` : `q ↦ N⁺_q(t)` is nondecreasing on `[3,∞)` (as in the paper), every real `t` (Sürüm 1.4:
  restricted from `(0,∞)` to `q₁ ≥ 3`, so that `1 + ℓ_{q₁} > 0` and no `Real.log` junk value enters);
* Lemma G′: (1) `GD1_iff`, `Gzeta_iff` (admissible ⇔ `𝔯 ≤ n` everywhere); (2) `n0D1_lower`, `n0Zeta_lower`
  (lower bounds for admissible constants); (3) is `Cert.Box.G_D1`, `Cert.Box.G_zeta` (step 2b), here composed with
  (D1)/(D2): `zeroCountL_le_growth`, `two_zeroCountZeta_le_growth`, `zeroCountL_one_le_growth`.
-/
import Goldbach.Analytic.WindowCount
import Goldbach.Cert.Close2cBasic

open Complex Set Filter Topology

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

variable {q : ℕ} [NeZero q]

/-! ## Monotonicity of the counting functions -/

/-- `T ↦ N(T,χ)` is nondecreasing (χ primitive). -/
theorem zeroCountL_mono {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {T₁ T₂ : ℝ}
    (h : T₁ ≤ T₂) : Goldbach.zeroCountL χ T₁ ≤ Goldbach.zeroCountL χ T₂ := by
  refine finsum_mem_le_of_subset ?_ (bmorZeroSet_finite hχ T₂)
  rintro ρ ⟨h1, h2, h3, h4⟩
  exact ⟨h1, h2, h3.trans h, h4⟩

/-- `T ↦ N_ζ(T)` is nondecreasing. -/
theorem zeroCountZeta_mono {T₁ T₂ : ℝ} (h : T₁ ≤ T₂) :
    Goldbach.zeroCountZeta T₁ ≤ Goldbach.zeroCountZeta T₂ := by
  refine finsum_mem_le_of_subset ?_ (bwZeroSet_finite T₂)
  rintro ρ ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, h2, h3, h4.trans h, h5⟩

/-! ## No primitive character mod 2 -/

/-- There is no primitive Dirichlet character mod `2` (paper §2: "a primitive character of conductor `q > 1` has
`q ≥ 3`"). -/
theorem not_isPrimitive_two (χ : DirichletCharacter ℂ 2) : ¬ χ.IsPrimitive := by
  intro h
  have h1 : χ = 1 := by
    ext a
    have : a = 1 := Subsingleton.elim a 1
    rw [this]; simp
  rw [DirichletCharacter.IsPrimitive, h1, DirichletCharacter.conductor_one] at h
  exact absurd h (by norm_num)

/-- A primitive character mod `q > 1` has `q ≥ 3`. -/
theorem three_le_of_isPrimitive {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (hq : 1 < q) :
    3 ≤ q := by
  rcases Nat.lt_or_ge q 3 with h | h
  · have h2 : q = 2 := by omega
    subst h2
    exact absurd hχ (not_isPrimitive_two χ)
  · exact h

/-! ## (D1) ⇒ `N(t,χ) ≤ N⁺_q(t)` -/

/-- The branch `t ≥ 5/7` of `N⁺_q` (Sürüm 1.4: `max(0, 𝒫_q(T))`, the upper half of `D1_used`). -/
lemma zeroCountL_le_NplusD1_branch (hD1 : Goldbach.D1_used) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 1 < q) {T : ℝ} (hT : 5 / 7 ≤ T) :
    (Goldbach.zeroCountL χ T : ℝ) ≤ max 0 (Cert.Box.PD1 q T) :=
  D1_upper hD1 hχ hq hT

/-- **(D1) ⇒ `N(t,χ) ≤ N⁺_q(t)`** (paper §2 and Lemma 6.2(4), first half): for χ primitive mod `q > 1` and every
real `t`, `N(t,χ) ≤ Cert.Box.NplusD1 q t` (the certificate's `N⁺_q`). Paper: `q ≥ 3`, `t ≥ 0`. -/
theorem zeroCountL_le_NplusD1 (hD1 : Goldbach.D1_used) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 1 < q) (t : ℝ) :
    (Goldbach.zeroCountL χ t : ℝ) ≤ Cert.Box.NplusD1 q t := by
  unfold Cert.Box.NplusD1
  by_cases h : 5 / 7 ≤ t
  · simp only [h, ↓reduceIte]; exact zeroCountL_le_NplusD1_branch hD1 hχ hq h
  · simp only [h, ↓reduceIte]
    push Not at h
    exact (Nat.cast_le.2 (zeroCountL_mono hχ h.le)).trans
      (zeroCountL_le_NplusD1_branch hD1 hχ hq le_rfl)

/-! ## (D2) ⇒ `N_ζ(t) ≤ N⁺_ζ(t)` -/

lemma BZ_eq_Mz_add_R2 (T : ℝ) : Cert.Box.BZ T = Mz T + R2 T := by
  unfold Cert.Box.BZ Mz R2; ring

lemma zeroCountZeta_le_max_BZ (hD2 : Goldbach.D2_BW) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    (Goldbach.zeroCountZeta T : ℝ) ≤ max 0 (Cert.Box.BZ T) := by
  have h := abs_le.1 (D2_two_sided hD2 hT)
  refine le_max_of_le_right ?_
  rw [BZ_eq_Mz_add_R2]
  linarith [h.2]

/-- **(D2) ⇒ `N_ζ(t) ≤ N⁺_ζ(t)`** (paper §2 and Lemma 6.2(4)): for every real `t`,
`N_ζ(t) ≤ Cert.Box.NplusZeta t` (the certificate's `N⁺_ζ`). Paper: `t ≥ 0`. -/
theorem zeroCountZeta_le_NplusZeta (hD2 : Goldbach.D2_BW) (t : ℝ) :
    (Goldbach.zeroCountZeta t : ℝ) ≤ Cert.Box.NplusZeta t := by
  unfold Cert.Box.NplusZeta
  split_ifs with h
  · exact (Nat.cast_le.2 (zeroCountZeta_mono h.le)).trans (zeroCountZeta_le_max_BZ hD2 le_rfl)
  · exact zeroCountZeta_le_max_BZ hD2 (not_lt.1 h)

/-- For the character mod `1`: `N(t,𝟏) = 2N_ζ(t) ≤ 2N⁺_ζ(t)` (Lemma W(W2) and (D2)). -/
theorem zeroCountL_one_le (hD2 : Goldbach.D2_BW) (χ : DirichletCharacter ℂ 1) (t : ℝ) :
    (Goldbach.zeroCountL χ t : ℝ) ≤ 2 * Cert.Box.NplusZeta t := by
  rw [lemmaW2 χ t, Nat.cast_mul, Nat.cast_two]
  exact mul_le_mul_of_nonneg_left (zeroCountZeta_le_NplusZeta hD2 t) (by norm_num)

/-! ## Nonnegativity and monotonicity of `N⁺_q` in `q` (Lemma 6.2(5), first sentence) -/

theorem NplusD1_nonneg (q' t : ℝ) : 0 ≤ Cert.Box.NplusD1 q' t := by
  unfold Cert.Box.NplusD1
  split_ifs <;> exact le_max_left _ _

lemma ED1_mono {l₁ l₂ : ℝ} (h0 : -1 < l₁) (h : l₁ ≤ l₂) : Cert.Box.ED1 l₁ ≤ Cert.Box.ED1 l₂ := by
  unfold Cert.Box.ED1
  have : Real.log (1 + l₁) ≤ Real.log (1 + l₂) := Real.log_le_log (by linarith) (by linarith)
  nlinarith

lemma ellD1_mono {q₁ q₂ t : ℝ} (h0 : 0 < q₁) (h : q₁ ≤ q₂) (ht : 0 < t) :
    Cert.Box.ellD1 q₁ t ≤ Cert.Box.ellD1 q₂ t := by
  unfold Cert.Box.ellD1
  have hpi := Real.pi_pos
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

lemma PD1_mono {q₁ q₂ t : ℝ} (h0 : 0 < q₁) (h : q₁ ≤ q₂) (ht : 0 < t)
    (hl : -1 < Cert.Box.ellD1 q₁ t) : Cert.Box.PD1 q₁ t ≤ Cert.Box.PD1 q₂ t := by
  unfold Cert.Box.PD1
  have hpi := Real.pi_pos
  have hM : Cert.Box.MD1 q₁ t ≤ Cert.Box.MD1 q₂ t := by
    unfold Cert.Box.MD1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hE := ED1_mono hl (ellD1_mono h0 h ht)
  linarith

/-- The branch of `N⁺_q` at `s ≥ 5/7` is nondecreasing in `q` on `[3,∞)` (Sürüm 1.4: `max(0, 𝒫_q(s))`;
`ℓ_{q₁}(s) > 0` by `Cert.Box.ellD1_pos`). -/
lemma NplusD1_branch_mono {q₁ q₂ s : ℝ} (h3 : 3 ≤ q₁) (h : q₁ ≤ q₂) (hs : 5 / 7 ≤ s) :
    max 0 (Cert.Box.PD1 q₁ s) ≤ max 0 (Cert.Box.PD1 q₂ s) :=
  max_le_max le_rfl (PD1_mono (by linarith) h (by linarith)
    (by have := Cert.Box.ellD1_pos h3 hs; linarith))

/-- **Lemma 6.2(5), first sentence**: for every real `t`, `q ↦ N⁺_q(t)` is nondecreasing on `[3, ∞)` (as in the
paper; Sürüm 1.4 restricted the former `(0, ∞)` to `q₁ ≥ 3`). -/
theorem NplusD1_mono_q {q₁ q₂ : ℝ} (h3 : 3 ≤ q₁) (h : q₁ ≤ q₂) (t : ℝ) :
    Cert.Box.NplusD1 q₁ t ≤ Cert.Box.NplusD1 q₂ t := by
  unfold Cert.Box.NplusD1
  by_cases ht : 5 / 7 ≤ t
  · simp only [ht, ↓reduceIte]; exact NplusD1_branch_mono h3 h ht
  · simp only [ht, ↓reduceIte]; exact NplusD1_branch_mono h3 h le_rfl

/-! ## Lemma G′ (`lem:Gprime`), (3) composed with (D1)/(D2) -/

/-- **(G_{D1}) for the zero count**: (D1) and Lemma 6.3(3) give `N(t,χ) ≤ (t/π + n₀^{D1}) log(q(t+e))` for χ
primitive mod `q > 1`, `t ≥ 0`, with the certificate's `n₀^{D1} = Cert.Box.n0D1 = 372453/500000`. -/
theorem zeroCountL_le_growth (hD1 : Goldbach.D1_used) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : 1 < q) {t : ℝ} (ht : 0 ≤ t) :
    (Goldbach.zeroCountL χ t : ℝ) ≤
      (t / Real.pi + Cert.Box.n0D1) * Real.log (q * (t + Real.exp 1)) := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast three_le_of_isPrimitive hχ hq
  exact (zeroCountL_le_NplusD1 hD1 hχ hq t).trans (Cert.Box.G_D1 h3 ht)

/-- **(G_ζ) for the zero count**: (D2) and Lemma 6.3(3) give `2N_ζ(t) ≤ (t/π + n₀^ζ) log(t+e)`, `t ≥ 0`, with the
certificate's `n₀^ζ = Cert.Box.n0Zeta = 3091053/500000`. -/
theorem two_zeroCountZeta_le_growth (hD2 : Goldbach.D2_BW) {t : ℝ} (ht : 0 ≤ t) :
    2 * (Goldbach.zeroCountZeta t : ℝ) ≤
      (t / Real.pi + Cert.Box.n0Zeta) * Real.log (t + Real.exp 1) :=
  (mul_le_mul_of_nonneg_left (zeroCountZeta_le_NplusZeta hD2 t) (by norm_num)).trans
    (Cert.Box.G_zeta ht)

/-- The same for `N(t,𝟏) = 2N_ζ(t)`. -/
theorem zeroCountL_one_le_growth (hD2 : Goldbach.D2_BW) (χ : DirichletCharacter ℂ 1) {t : ℝ}
    (ht : 0 ≤ t) :
    (Goldbach.zeroCountL χ t : ℝ) ≤
      (t / Real.pi + Cert.Box.n0Zeta) * Real.log (t + Real.exp 1) := by
  rw [lemmaW2 χ t, Nat.cast_mul, Nat.cast_two]
  exact two_zeroCountZeta_le_growth hD2 ht

/-! ## Lemma G′ (1): admissible constants -/

/-- `𝔯^{D1}(q,t) = [N⁺_q(t) − n₁ t log(q(t+e))]⁺ / log(q(t+e))`, `n₁ = 1/π`. -/
def rD1 (q' t : ℝ) : ℝ :=
  max 0 (Cert.Box.NplusD1 q' t - t / Real.pi * Real.log (q' * (t + Real.exp 1))) /
    Real.log (q' * (t + Real.exp 1))

/-- `𝔯^ζ(t) = [2N⁺_ζ(t) − n₁ t log(t+e)]⁺ / log(t+e)`. -/
def rZeta (t : ℝ) : ℝ :=
  max 0 (2 * Cert.Box.NplusZeta t - t / Real.pi * Real.log (t + Real.exp 1)) /
    Real.log (t + Real.exp 1)

lemma pointwise_iff {N A G n : ℝ} (hG : 0 < G) (hn : 0 ≤ n) :
    N ≤ (A + n) * G ↔ max 0 (N - A * G) / G ≤ n := by
  rw [div_le_iff₀ hG, max_le_iff]
  constructor
  · intro h; exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨-, h⟩; nlinarith

lemma one_le_log_q_t_e {q' t : ℝ} (hq : 1 ≤ q') (ht : 0 ≤ t) :
    1 ≤ Real.log (q' * (t + Real.exp 1)) := by
  have he := Real.exp_pos 1
  have h1 : Real.exp 1 ≤ q' * (t + Real.exp 1) := by nlinarith
  have h2 := Real.log_le_log he h1
  rwa [Real.log_exp] at h2

/-- **Lemma 6.3(1), (G_{D1})**: for `n ≥ 0`, (G_{D1}) holds with `n₀^{D1} = n` iff `𝔯^{D1}(q,t) ≤ n` for all
`q ≥ 3`, `t ≥ 0` (the paper's "`n ≥ sup 𝔯^{D1}`", written pointwise so that no `sSup` of a possibly unbounded set
is needed). -/
theorem GD1_iff {n : ℝ} (hn : 0 ≤ n) :
    (∀ q' t : ℝ, 3 ≤ q' → 0 ≤ t →
      Cert.Box.NplusD1 q' t ≤ (t / Real.pi + n) * Real.log (q' * (t + Real.exp 1))) ↔
    (∀ q' t : ℝ, 3 ≤ q' → 0 ≤ t → rD1 q' t ≤ n) := by
  refine forall_congr' fun q' => forall_congr' fun t => imp_congr_right fun hq =>
    imp_congr_right fun ht => ?_
  exact pointwise_iff (by linarith [one_le_log_q_t_e (by linarith : (1 : ℝ) ≤ q') ht]) hn

/-- **Lemma 6.3(1), (G_ζ)**: for `n ≥ 0`, (G_ζ) holds with `n₀^ζ = n` iff `𝔯^ζ(t) ≤ n` for all `t ≥ 0`. -/
theorem Gzeta_iff {n : ℝ} (hn : 0 ≤ n) :
    (∀ t : ℝ, 0 ≤ t →
      2 * Cert.Box.NplusZeta t ≤ (t / Real.pi + n) * Real.log (t + Real.exp 1)) ↔
    (∀ t : ℝ, 0 ≤ t → rZeta t ≤ n) := by
  refine forall_congr' fun t => imp_congr_right fun ht => ?_
  have h := one_le_log_q_t_e (q' := 1) le_rfl ht
  rw [one_mul] at h
  exact pointwise_iff (by linarith) hn

/-- Lemma 6.3(3) in the form of (1): the certificate's constants are admissible. -/
theorem rD1_le_n0D1 {q' t : ℝ} (hq : 3 ≤ q') (ht : 0 ≤ t) : rD1 q' t ≤ Cert.Box.n0D1 :=
  ((GD1_iff (by unfold Cert.Box.n0D1; norm_num)).1 (fun _ _ hq ht => Cert.Box.G_D1 hq ht)) q' t hq ht

theorem rZeta_le_n0Zeta {t : ℝ} (ht : 0 ≤ t) : rZeta t ≤ Cert.Box.n0Zeta :=
  ((Gzeta_iff (by unfold Cert.Box.n0Zeta; norm_num)).1 (fun _ ht => Cert.Box.G_zeta ht)) t ht

/-! ## Lemma G′ (2): lower bounds for admissible constants -/

/-- **Lemma 6.3(2), ζ part**: every admissible `n₀^ζ` satisfies `n₀^ζ ≥ 2N⁺_ζ(e)` (take `t = 0`). -/
theorem n0Zeta_lower {n : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t → 2 * Cert.Box.NplusZeta t ≤ (t / Real.pi + n) * Real.log (t + Real.exp 1)) :
    2 * Cert.Box.NplusZeta (Real.exp 1) ≤ n := by
  have h0 := h 0 le_rfl
  have e0 : Cert.Box.NplusZeta 0 = Cert.Box.NplusZeta (Real.exp 1) := by
    unfold Cert.Box.NplusZeta
    simp only [Real.exp_pos 1, lt_irrefl, ↓reduceIte]
  rw [e0, zero_add, Real.log_exp, zero_div, zero_add, mul_one] at h0
  exact h0

/-- **Lemma 6.3(2), D1 part**: every admissible `n₀^{D1}` (i.e. (G_{D1}) holds for all real `q ≥ 3`, `t ≥ 0`)
satisfies `n₀^{D1} ≥ 5/(7π) + 0.22737`. (Paper: via `𝒫_q(5/7)/log(qe) → 5/(7π) + 0.22737`, `q → ∞`.) -/
theorem n0D1_lower {n : ℝ}
    (h : ∀ q' t : ℝ, 3 ≤ q' → 0 ≤ t →
      Cert.Box.NplusD1 q' t ≤ (t / Real.pi + n) * Real.log (q' * (t + Real.exp 1))) :
    5 / (7 * Real.pi) + 22737 / 100000 ≤ n := by
  by_contra hlt
  push Not at hlt
  have hpi := Real.pi_pos
  set α : ℝ := 5 / (7 * Real.pi) + 22737 / 100000 with hα
  set c5 : ℝ := Real.log (5 / (14 * Real.pi)) with hc5
  set c19 : ℝ := Real.log (19 / (14 * Real.pi)) with hc19
  set K : ℝ := 5 / (7 * Real.pi) * (c5 - 1) + 1 / 4 + 22737 / 100000 * c19 - 1 / 2 with hK
  have hαn : 0 < α - n := by linarith
  -- a large `y = log q`
  set y : ℝ := max (max 2 (2 - c19)) ((n - K) / (α - n) + 1) with hy
  have hy2 : 2 ≤ y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hyc : 2 - c19 ≤ y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hyK : (n - K) / (α - n) + 1 ≤ y := le_max_right _ _
  obtain ⟨q', hq'⟩ : ∃ q' : ℝ, q' = Real.exp y := ⟨_, rfl⟩
  have hq0 : 0 < q' := by rw [hq']; exact Real.exp_pos y
  have hq3 : (3 : ℝ) ≤ q' := by
    have := Real.add_one_le_exp y; rw [hq']; linarith
  have hlogq : Real.log q' = y := by rw [hq', Real.log_exp]
  have hell : Cert.Box.ellD1 q' (5 / 7) = y + c19 := by
    unfold Cert.Box.ellD1
    rw [show q' * (5 / 7 + 2) / (2 * Real.pi) = q' * (19 / (14 * Real.pi)) by field_simp; ring,
      Real.log_mul hq0.ne' (by positivity), hlogq]
  have hX : Real.log (q' * (5 / 7) / (2 * Real.pi * Real.exp 1)) = y + c5 - 1 := by
    rw [show q' * (5 / 7) / (2 * Real.pi * Real.exp 1) = q' * (5 / (14 * Real.pi)) / Real.exp 1 by
        field_simp; ring,
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_mul hq0.ne' (by positivity),
      Real.log_exp, hlogq]
  have hN : Cert.Box.NplusD1 q' 0 = max 0 (Cert.Box.PD1 q' (5 / 7)) := by
    unfold Cert.Box.NplusD1
    have h57 : ¬ (5 / 7 : ℝ) ≤ 0 := by norm_num
    simp only [h57, ↓reduceIte]
  have hP : α * y + K ≤ Cert.Box.PD1 q' (5 / 7) := by
    unfold Cert.Box.PD1 Cert.Box.MD1 Cert.Box.ED1
    rw [hX, hell]
    have hlog1 : 0 ≤ Real.log (1 + (y + c19)) := Real.log_nonneg (by linarith)
    rw [hα, hK]
    have e : 5 / 7 / Real.pi = 5 / (7 * Real.pi) := by field_simp
    rw [e]
    nlinarith
  have h0 := h q' 0 hq3 le_rfl
  rw [hN, zero_add, zero_div, zero_add, Real.log_mul hq0.ne' (Real.exp_pos 1).ne', Real.log_exp,
    hlogq] at h0
  have h1 : α * y + K ≤ n * (y + 1) := (hP.trans (le_max_right _ _)).trans h0
  -- `(α − n) y ≤ n − K`, contradicting `y ≥ (n − K)/(α − n) + 1`
  have h2 : (α - n) * y ≤ n - K := by nlinarith
  have h3 : (α - n) * ((n - K) / (α - n) + 1) ≤ (α - n) * y :=
    mul_le_mul_of_nonneg_left hyK hαn.le
  rw [mul_add, mul_div_cancel₀ _ hαn.ne', mul_one] at h3
  linarith

end

end Goldbach.Analytic
