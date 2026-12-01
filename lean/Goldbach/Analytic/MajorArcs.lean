/-
Faz 5 M5d (plan.md "M5p"). Paper §4, Lemma 4.3(4) (`lem:P2`: the function `𝔐`), the first sentence of Lemma 4.1
(`lem:P1`: the series for `f` converges absolutely and uniformly), and the definition `E := f − 𝔐` (paper §7, first
line).

**`𝕋`.** As in `Farey.lean`, functions on `𝕋 = ℝ/ℤ` are `1`-periodic functions on `ℝ` (`fGen_periodic`,
`Mfun_periodic`, `Efun_periodic`); `EonT N : AddCircle (1 : ℝ) → ℂ` is `E` on `𝕋` itself
(`Function.Periodic.lift`), with `EonT_coe`.

**`𝔐`.** `f = fGen` is the canonical definition of `ThetaBound.lean` (M5c) and is not redefined. `𝔐` is written as a
finite sum over the Farey points,
`𝔐(α) = ∑_{x ∈ Fpt Q} [|β_x(α)| ≤ δ_q] μ(q)/φ(q) · Y(β_x(α))⁻¹`, `β_x(α) = α − x − round(α − x)`, `q = den x`,
`Y(β) = ν − 2πiβ` (the argument of `P3a_main`), with `Q = Qn N`. Since the cores are disjoint (Lemma 4.3(3)), at most
one term is non-zero and `𝔐` is the paper's case definition: `Mfun_core` (on `𝔐₀(q,a)`, `𝔐 = μ(q)/(φ(q)Y(β))`) and
`Mfun_gap` / `Mfun_eq_zero` (outside every core, `𝔐 = 0`) — this is "`𝔐` is well defined". `measurable_Mfun` and
`norm_Mfun_le` (`|𝔐| ≤ λN`) complete Lemma 4.3(4). Standing condition: `Q ≥ 2` (S2), `λN > 0`.
No hypothesis (GRH, D1, D2, L11 are not used).
-/
import Goldbach.Analytic.Farey
import Goldbach.Analytic.ThetaBound
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Complex

namespace Goldbach.Analytic.Farey

noncomputable section

open Goldbach.Analytic.LowOrder Goldbach.Cert.Sharp
open scoped ArithmeticFunction.vonMangoldt

/-- `Y(β) = ν − 2πiβ` (paper §2; the argument of `f_χ` in `P3a_main`). -/
def Yb (N β : ℝ) : ℂ := (nu N : ℂ) - 2 * Real.pi * I * β

/-- `β_x(α) = α − x − round(α − x)`: the representative of `α − x` in `[−1/2, 1/2]`. -/
def cb (x : ℚ) (α : ℝ) : ℝ := α - x - round (α - (x : ℝ))

/-- **The function `𝔐` of Lemma 4.3(4)** (`Q = ⌊κ√N⌋`): `μ(q)/(φ(q)Y(β))` on the core `𝔐₀(q,a)`, `0` on the gaps. -/
def Mfun (N α : ℝ) : ℂ :=
  ∑ x ∈ Fpt (Qn N), if |cb x α| ≤ delta (Qn N) x.den then
    ((ArithmeticFunction.moebius x.den : ℤ) : ℂ) / (Nat.totient x.den : ℂ) * (Yb N (cb x α))⁻¹ else 0

/-! ## `Y(β)` -/

theorem Yb_re (N β : ℝ) : (Yb N β).re = nu N := by unfold Yb; simp

theorem Yb_im (N β : ℝ) : (Yb N β).im = -(2 * Real.pi * β) := by unfold Yb; simp

theorem nu_le_norm_Yb {N : ℝ} (hN : 0 < lam * N) (β : ℝ) : nu N ≤ ‖Yb N β‖ := by
  have h := Complex.abs_re_le_norm (Yb N β)
  rw [Yb_re, abs_of_pos (nu_pos_of hN)] at h
  exact h

theorem beta_le_norm_Yb (N β : ℝ) : 2 * Real.pi * |β| ≤ ‖Yb N β‖ := by
  have h := Complex.abs_im_le_norm (Yb N β)
  rw [Yb_im, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
  exact h

theorem Yb_ne_zero {N : ℝ} (hN : 0 < lam * N) (β : ℝ) : Yb N β ≠ 0 := by
  intro h
  have := Yb_re N β
  rw [h, Complex.zero_re] at this
  exact (nu_pos_of hN).ne' this.symm

/-! ## The representative `β_x(α)` -/

lemma delta_le_quarter {Q q : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) : delta Q q ≤ 1 / 4 := by
  unfold delta
  have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma round_eq_zero_of {β : ℝ} (h : |β| < 1 / 2) : round β = 0 := by
  rw [round_eq_zero_iff]
  rw [abs_lt] at h
  exact ⟨h.1.le, h.2⟩

theorem cb_rep (x : ℚ) (α : ℝ) : α = x + cb x α + (round (α - (x : ℝ)) : ℝ) := by unfold cb; ring

theorem cb_of_rep {x : ℚ} {α β : ℝ} {k : ℤ} (hα : α = x + β + k) (hβ : |β| < 1 / 2) : cb x α = β := by
  unfold cb
  have e : α - (x : ℝ) = β + k := by rw [hα]; ring
  rw [e, round_add_intCast, round_eq_zero_of hβ]
  simp

theorem cb_add_one (x : ℚ) (α : ℝ) : cb x (α + 1) = cb x α := by
  unfold cb
  rw [show α + 1 - (x : ℝ) = (α - x) + 1 by ring, round_add_one]
  push_cast
  ring

/-- `α ∈ 𝔐₀(q,a)` iff `|β_x(α)| ≤ δ_q` (`Q ≥ 2`). -/
theorem mem_core_iff {Q : ℕ} (hQ : 2 ≤ Q) (x : ℚ) (α : ℝ) : α ∈ core Q x ↔ |cb x α| ≤ delta Q x.den := by
  constructor
  · rintro ⟨k, hk⟩
    have hd := delta_le_quarter hQ x.den_pos
    have hβ : |α - x - k| < 1 / 2 := by linarith
    rw [cb_of_rep (show α = x + (α - x - k) + k by ring) hβ]
    exact hk
  · intro h
    exact ⟨round (α - (x : ℝ)), h⟩

/-! ## Lemma 4.3(4) -/

/-- **Lemma 4.3(4), `𝔐` on a core**: for `α = a/q + β + k` with `|β| ≤ δ_q`, `𝔐(α) = μ(q)/(φ(q)Y(β))`. -/
theorem Mfun_core {N : ℝ} (hQ : 2 ≤ Qn N) {x : ℚ} (hx : x ∈ Fpt (Qn N)) {β : ℝ}
    (hβ : |β| ≤ delta (Qn N) x.den) {k : ℤ} {α : ℝ} (hα : α = x + β + k) :
    Mfun N α = ((ArithmeticFunction.moebius x.den : ℤ) : ℂ) / (Nat.totient x.den : ℂ) * (Yb N β)⁻¹ := by
  have hd := delta_le_quarter hQ x.den_pos
  have hcb : cb x α = β := cb_of_rep hα (by linarith)
  unfold Mfun
  rw [Finset.sum_eq_single x]
  · rw [hcb, if_pos hβ]
  · intro x' hx' hne
    rw [if_neg]
    intro h
    have h1 : α ∈ core (Qn N) x' := (mem_core_iff hQ x' α).2 h
    have h2 : α ∈ core (Qn N) x := ⟨k, by rw [hα, show (x : ℝ) + β + k - x - k = β by ring]; exact hβ⟩
    exact hne (core_disjoint hQ hx' hx h1 h2)
  · intro h
    exact absurd hx h

/-- **Lemma 4.3(4), `𝔐` on a gap**: if `α = a/q + β + k ∈ 𝔐(q,a) ∖ 𝔐₀(q,a)`, then `𝔐(α) = 0`. -/
theorem Mfun_gap {N : ℝ} (hQ : 2 ≤ Qn N) {x : ℚ} (hx : x ∈ Fpt (Qn N)) {β : ℝ} (h1 : lo (Qn N) x ≤ β)
    (h2 : β < hi (Qn N) x) (hgap : ¬ |β| ≤ delta (Qn N) x.den) {k : ℤ} {α : ℝ} (hα : α = x + β + k) :
    Mfun N α = 0 := by
  have hQ1 : 1 ≤ Qn N := le_trans (by norm_num) hQ
  unfold Mfun
  refine Finset.sum_eq_zero fun x' hx' => ?_
  rw [if_neg]
  intro h
  obtain ⟨c1, c2⟩ := core_subset_arc hQ hx' h
  have e1 : α - (x' : ℝ) - (round (α - (x' : ℝ)) : ℝ) = cb x' α := by unfold cb; ring
  have e2 : α - (x : ℝ) - (k : ℝ) = β := by rw [hα]; ring
  obtain ⟨hxx, hkk⟩ := arc_unique_k hQ1 hx' hx (α := α) (k := round (α - (x' : ℝ))) (k' := k)
    (by rw [e1]; exact c1) (by rw [e1]; exact c2) (by rw [e2]; exact h1) (by rw [e2]; exact h2)
  subst hxx
  have : cb x' α = β := by rw [← e1, ← e2, hkk]
  rw [this] at h
  exact hgap h

/-- `𝔐(α) = 0` if `α` lies in no core. -/
theorem Mfun_eq_zero {N α : ℝ} (h : ∀ x ∈ Fpt (Qn N), ¬ |cb x α| ≤ delta (Qn N) x.den) : Mfun N α = 0 := by
  unfold Mfun
  exact Finset.sum_eq_zero fun x hx => if_neg (h x hx)

/-- **Lemma 4.3(4)**: `𝔐` is measurable. -/
theorem measurable_Mfun (N : ℝ) : Measurable (Mfun N) := by
  unfold Mfun
  refine Finset.measurable_sum _ fun x _ => ?_
  have hr : Measurable fun α : ℝ => round (α - (x : ℝ)) := by
    simp_rw [round_eq]
    exact Int.measurable_floor.comp (by fun_prop)
  have hcb : Measurable (cb x) := by
    have h1 : Measurable fun α : ℝ => ((round (α - (x : ℝ)) : ℤ) : ℝ) := measurable_from_top.comp hr
    unfold cb
    exact (measurable_id.sub_const _).sub h1
  have hY : Continuous (Yb N) := by unfold Yb; fun_prop
  refine Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hcb) measurable_const) ?_
    measurable_const
  exact measurable_const.mul ((hY.measurable.comp hcb).inv)

/-- **Lemma 4.3(4)**: `|𝔐| ≤ λN`. -/
theorem norm_Mfun_le {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) (α : ℝ) : ‖Mfun N α‖ ≤ lam * N := by
  by_cases h : ∃ x ∈ Fpt (Qn N), |cb x α| ≤ delta (Qn N) x.den
  · obtain ⟨x, hx, hβ⟩ := h
    rw [Mfun_core hQ hx hβ (cb_rep x α)]
    have hφ : (1 : ℝ) ≤ Nat.totient x.den := by exact_mod_cast Nat.totient_pos.2 x.den_pos
    have hμ : |((ArithmeticFunction.moebius x.den : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hY := nu_le_norm_Yb hN (cb x α)
    have hν := nu_pos_of hN
    rw [norm_mul, norm_div, norm_inv]
    have e1 : ‖((ArithmeticFunction.moebius x.den : ℤ) : ℂ)‖ = |((ArithmeticFunction.moebius x.den : ℤ) : ℝ)| := by
      exact Complex.norm_intCast _
    have e2 : ‖(Nat.totient x.den : ℂ)‖ = (Nat.totient x.den : ℝ) := by simp
    rw [e1, e2]
    have h3 : |((ArithmeticFunction.moebius x.den : ℤ) : ℝ)| / (Nat.totient x.den : ℝ) ≤ 1 :=
      (div_le_one (by linarith)).2 (hμ.trans hφ)
    have h4 : ‖Yb N (cb x α)‖⁻¹ ≤ lam * N := by
      rw [inv_le_comm₀ (lt_of_lt_of_le hν hY) hN]
      have : (lam * N)⁻¹ = nu N := by unfold nu; ring
      rw [this]; exact hY
    calc _ ≤ 1 * ‖Yb N (cb x α)‖⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 (norm_nonneg _))
      _ ≤ lam * N := by rw [one_mul]; exact h4
  · push_neg at h
    rw [Mfun_eq_zero fun x hx => not_le.2 (h x hx), norm_zero]
    exact hN.le

/-- `𝔐` is `1`-periodic (a function on `𝕋`). -/
theorem Mfun_periodic (N : ℝ) : Function.Periodic (Mfun N) 1 := by
  intro α
  unfold Mfun
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cb_add_one]

end

end Goldbach.Analytic.Farey

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp
open scoped ArithmeticFunction.vonMangoldt

/-! ## `f` on `𝕋` (Lemma 4.1, first sentence) -/

/-- `f` is `1`-periodic (a function on `𝕋`). -/
theorem fGen_periodic (N : ℝ) : Function.Periodic (fGen N) 1 := by
  intro α
  unfold fGen
  refine tsum_congr fun n => ?_
  congr 1
  push_cast
  rw [show 2 * (Real.pi : ℂ) * I * (n : ℂ) * ((α : ℂ) + 1) =
      2 * Real.pi * I * n * α + n * (2 * Real.pi * I) by ring, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- **Lemma 4.1, first sentence (absolute convergence)**: for `λN > 0` the series of `f(α)` converges absolutely,
with the `α`-independent majorant `Λ(n) r^n`. -/
theorem summable_fGen {N : ℝ} (hN : 0 < lam * N) :
    Summable fun n : ℕ => Λ n * Real.exp (-((n : ℝ) * nu N)) := by
  have h := summable_of_norm_le_vonMangoldt (F := fun n : ℕ => ((Λ n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ))
    (nu_pos_of hN) (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.exp_pos _).le)])
  refine h.congr fun n => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.exp_pos _).le)]

lemma norm_fGen_term (N α : ℝ) (n : ℕ) :
    ‖(Λ n : ℂ) * (Real.exp (-((n : ℝ) * nu N)) : ℂ) * cexp (2 * Real.pi * I * (n : ℂ) * (α : ℂ))‖ =
      Λ n * Real.exp (-((n : ℝ) * nu N)) := by
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_pos (Real.exp_pos _)]
  have : 2 * (Real.pi : ℂ) * I * (n : ℂ) * (α : ℂ) = ((2 * Real.pi * n * α : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **Lemma 4.1, first sentence (uniform convergence on `𝕋`)**: the partial sums of `f` converge uniformly. -/
theorem fGen_tendstoUniformly {N : ℝ} (hN : 0 < lam * N) :
    TendstoUniformly (fun (t : Finset ℕ) (α : ℝ) => ∑ n ∈ t,
        (Λ n : ℂ) * (Real.exp (-((n : ℝ) * nu N)) : ℂ) * cexp (2 * Real.pi * I * (n : ℂ) * (α : ℂ)))
      (fGen N) Filter.atTop :=
  tendstoUniformly_tsum (summable_fGen hN) fun n α => (norm_fGen_term N α n).le

/-! ## `E = f − 𝔐` -/

/-- **`E := f − 𝔐` on `𝕋`** (paper §7, first line), `f = fGen` (M5c), `𝔐 = Farey.Mfun`. -/
def Efun (N α : ℝ) : ℂ := fGen N α - Farey.Mfun N α

/-- `E` is `1`-periodic. -/
theorem Efun_periodic (N : ℝ) : Function.Periodic (Efun N) 1 := by
  intro α
  unfold Efun
  rw [fGen_periodic N α, Farey.Mfun_periodic N α]

/-- `E` as a function on `𝕋 = AddCircle 1`. -/
def EonT (N : ℝ) : AddCircle (1 : ℝ) → ℂ := (Efun_periodic N).lift

theorem EonT_coe (N α : ℝ) : EonT N (α : AddCircle (1 : ℝ)) = Efun N α :=
  (Efun_periodic N).lift_coe α

end

end Goldbach.Analytic.LowOrder
