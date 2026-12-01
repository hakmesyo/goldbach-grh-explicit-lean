/-
Faz 5 M7b. Paper §8, Lemma `lem:P4b` ("Main term"), parts (1) and (2).

Notation as in `VarBridges.lean`; `m(n) = mcoef N n`, `c_q(n) = Elementary.cqZ q n`, `gP5 n q = μ²(q)c_q(n)/φ(q)²`
(M6b), `T_q(n) = Tq N q n`.
* `Tq`: `T_q(n) = ∫_{|β|>δ_q} Y(β)^{−2} e(−nβ) dβ` (Bochner integral over `{β : δ_q < |β|}`).
* `mcoef_eq` (**Lemma `lem:P4b`(1), formula**): `m(n) = Σ_{q≤Q} μ²(q)/φ(q)² c_q(|n|) (n e^{−νn} 1_{n≥1} − T_q(n))`
  (`P2_5_coeff_Msq`, `sum_eAdd_neg_eq_cqZ`, `laplace_Yb_sq`, `∫_ℝ = ∫_{[−δ,δ]} + ∫_{|β|>δ}`).
* `integral_normYb_inv_sq`: `∫_ℝ |Y|^{−2} = 1/(2ν)`; `norm_Tq_le` (**Lemma `lem:P4b`(1), first bound**):
  `|T_q(n)| ≤ ∫_{|β|>δ_q}|Y|^{−2} = (λN/π) arctan(1/(2πλNδ_q)) ≤ 1/(2π²δ_q) = qQ/π²`.
* `TQtail` `𝔗_Q(n) = Σ_{q>Q} μ²(q)c_q(n)/φ(q)²`, `Tcal` `𝒯(n) = Σ_{q≤Q} μ²(q)c_q(n)/φ(q)² T_q(n)`;
  `singSeries_split`: `𝔖(n) = Σ_{q≤Q} μ²c_q(n)/φ² + 𝔗_Q(n)` (P5(a), `n ≥ 1`); `P4b2` (**Lemma `lem:P4b`(2)**):
  `m(n) − n𝔖(n)rⁿ = −nrⁿ𝔗_Q(n) − 𝒯(n)` (`n ≥ 1`).
No hypothesis (GRH, D1, D2, L11 not used), as in the paper ("No hypothesis on zeros is used").
-/
import Goldbach.Analytic.VarAssembly

open Complex MeasureTheory Finset

namespace Goldbach.Analytic.LowOrder

noncomputable section

open Goldbach.Cert.Sharp Goldbach.Analytic

/-- `T_q(n) = ∫_{|β|>δ_q} Y(β)^{−2} e(−nβ) dβ`. -/
def Tq (N : ℝ) (q : ℕ) (n : ℤ) : ℂ :=
  ∫ β in {β : ℝ | Farey.delta (Qn N) q < |β|}, (Farey.Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β)

lemma compl_Icc_eq (δ : ℝ) : (Set.Icc (-δ) δ)ᶜ = {β : ℝ | δ < |β|} := by
  ext β
  simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_setOf_eq, ← abs_le, not_le]

/-- `∫_{−δ}^{δ} g = ∫_ℝ g − ∫_{|β|>δ} g` for integrable `g` and `δ ≥ 0`. -/
lemma intervalIntegral_eq_sub_compl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    (hg : Integrable g) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ β in (-δ)..δ, g β = (∫ β, g β) - ∫ β in {β : ℝ | δ < |β|}, g β := by
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc, ← compl_Icc_eq,
    ← integral_add_compl measurableSet_Icc hg]
  abel

/-- **Lemma `lem:P4b`(1), formula**: `m(n) = Σ_{q≤Q} μ²(q)/φ(q)² c_q(|n|) (n e^{−νn} 1_{n≥1} − T_q(n))`
(`λN > 0`, `Q ≥ 2`, `n ∈ ℤ`). -/
theorem mcoef_eq {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) (n : ℤ) :
    mcoef N n =
      ∑ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 2 *
        ((Elementary.cqZ q n.natAbs : ℂ) *
          ((if 1 ≤ n then (((n : ℝ) * Real.exp (-(nu N * n)) : ℝ) : ℂ) else 0) - Tq N q n)) := by
  unfold mcoef
  rw [Farey.P2_5_coeff_Msq hN hQ n]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
  rw [Elementary.sum_eAdd_neg_eq_cqZ hq1 n, div_pow, ← Farey.laplace_Yb_sq hN n, Tq,
    intervalIntegral_eq_sub_compl (Farey.integrable_Yb_sq hN n) (Farey.delta_pos (by omega) hq1).le]

/-! ## `|T_q(n)| ≤ qQ/π²` -/

/-- `∫_ℝ |Y|^{−2} = 1/(2ν)`. -/
theorem integral_normYb_inv_sq {N : ℝ} (hN : 0 < lam * N) :
    ∫ β : ℝ, (‖Farey.Yb N β‖ ^ 2)⁻¹ = 1 / (2 * nu N) := by
  have hν := nu_pos_of hN
  set c : ℝ := 2 * Real.pi / nu N with hc
  have hc0 : 0 < c := by rw [hc]; positivity
  have h1 : ∀ β : ℝ, (‖Farey.Yb N β‖ ^ 2)⁻¹ = (nu N ^ 2)⁻¹ * (fun x : ℝ => (1 + x ^ 2)⁻¹) (c * β) := by
    intro β
    rw [Farey.normSq_Yb, hc]
    field_simp
  simp_rw [h1]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) c,
    integral_univ_inv_one_add_sq, smul_eq_mul, abs_of_pos (inv_pos.2 hc0), hc]
  field_simp

/-- `∫_{|β|>δ} |Y|^{−2} = (1/(πν)) (π/2 − arctan(2πδ/ν))`. -/
theorem integral_compl_normYb_inv_sq {N : ℝ} (hN : 0 < lam * N) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ β in {β : ℝ | δ < |β|}, (‖Farey.Yb N β‖ ^ 2)⁻¹ =
      1 / (Real.pi * nu N) * (Real.pi / 2 - Real.arctan (2 * Real.pi * δ / nu N)) := by
  have hν := nu_pos_of hN
  have h := intervalIntegral_eq_sub_compl (Farey.integrable_normYb_inv_sq hN) hδ
  rw [Farey.integral_core_normYb_sq hN, integral_normYb_inv_sq hN] at h
  have e : ∫ β in {β : ℝ | δ < |β|}, (‖Farey.Yb N β‖ ^ 2)⁻¹ =
      1 / (2 * nu N) - 1 / (Real.pi * nu N) * Real.arctan (2 * Real.pi * δ / nu N) := by
    rw [h]; ring
  rw [e]
  field_simp

/-- **Lemma `lem:P4b`(1), first bound**: `|T_q(n)| ≤ qQ/π²` (`λN > 0`, `Q ≥ 1`, `q ≥ 1`, every `n ∈ ℤ`). -/
theorem norm_Tq_le {N : ℝ} (hN : 0 < lam * N) (hQ : 1 ≤ Qn N) {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ‖Tq N q n‖ ≤ (q : ℝ) * (Qn N : ℝ) / Real.pi ^ 2 := by
  have hν := nu_pos_of hN
  have hδ := Farey.delta_pos hQ hq
  set δ := Farey.delta (Qn N) q with hδdef
  have h1 : ‖Tq N q n‖ ≤ ∫ β in {β : ℝ | δ < |β|}, (‖Farey.Yb N β‖ ^ 2)⁻¹ := by
    unfold Tq
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine setIntegral_congr_fun ?_ fun β _ => ?_
    · exact measurableSet_lt measurable_const measurable_norm
    · rw [norm_mul, norm_eAdd, mul_one, Farey.norm_Yb_inv_sq]
  rw [integral_compl_normYb_inv_sq hN hδ.le] at h1
  set x := 2 * Real.pi * δ / nu N with hx
  have hx0 : 0 < x := by rw [hx]; positivity
  have h2 : Real.pi / 2 - Real.arctan x = Real.arctan x⁻¹ := (Real.arctan_inv_of_pos hx0).symm
  have h3 : Real.arctan x⁻¹ ≤ x⁻¹ := Real.arctan_le_self (inv_nonneg.2 hx0.le)
  have hQ0 : (0 : ℝ) < Qn N := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  calc ‖Tq N q n‖ ≤ 1 / (Real.pi * nu N) * (Real.pi / 2 - Real.arctan x) := h1
    _ ≤ 1 / (Real.pi * nu N) * x⁻¹ := by
        rw [h2]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (q : ℝ) * (Qn N : ℝ) / Real.pi ^ 2 := by
        rw [hx, hδdef, Farey.delta]
        field_simp

/-! ## Lemma `lem:P4b`(2) -/

/-- `𝔗_Q(n) = Σ_{q>Q} μ²(q) c_q(n)/φ(q)²`. -/
def TQtail (N : ℝ) (n : ℕ) : ℝ := ∑' q : ℕ, if Qn N < q then Elementary.gP5 n q else 0

/-- `𝒯(n) = Σ_{q≤Q} μ²(q) c_q(n)/φ(q)² T_q(n)`. -/
def Tcal (N : ℝ) (n : ℕ) : ℂ := ∑ q ∈ Finset.Icc 1 (Qn N), (Elementary.gP5 n q : ℂ) * Tq N q n

/-- `𝔖(n) = Σ_{q≤Q} μ²c_q(n)/φ² + 𝔗_Q(n)` (P5(a), `n ≥ 1`). -/
theorem singSeries_split (N : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    Elementary.singSeries n = ∑ q ∈ Finset.Icc 1 (Qn N), Elementary.gP5 n q + TQtail N n := by
  have hP := Elementary.P5a hn
  have hF : HasSum (fun q => if q ∈ Finset.Icc 1 (Qn N) then Elementary.gP5 n q else 0)
      (∑ q ∈ Finset.Icc 1 (Qn N), Elementary.gP5 n q) := by
    have e : ∑ q ∈ Finset.Icc 1 (Qn N), Elementary.gP5 n q =
        ∑ q ∈ Finset.Icc 1 (Qn N), (if q ∈ Finset.Icc 1 (Qn N) then Elementary.gP5 n q else 0) :=
      Finset.sum_congr rfl fun q hq => (if_pos hq).symm
    rw [e]
    exact hasSum_sum_of_ne_finset_zero (fun b hb => if_neg hb)
  have hT := hP.sub hF
  have hT' : HasSum (fun q : ℕ => if Qn N < q then Elementary.gP5 n q else 0)
      (Elementary.singSeries n - ∑ q ∈ Finset.Icc 1 (Qn N), Elementary.gP5 n q) := by
    refine hT.congr_fun fun q => ?_
    by_cases h0 : q = 0
    · subst h0; simp [Elementary.gP5_zero]
    · by_cases hQq : Qn N < q
      · have : q ∉ Finset.Icc 1 (Qn N) := by simp only [Finset.mem_Icc]; omega
        simp only [if_pos hQq, if_neg this, sub_zero]
      · have : q ∈ Finset.Icc 1 (Qn N) := by simp only [Finset.mem_Icc]; omega
        simp only [if_neg hQq, if_pos this, sub_self]
  unfold TQtail
  rw [hT'.tsum_eq]
  ring

/-- **Lemma `lem:P4b`(2)**: for `n ≥ 1`, `m(n) − n𝔖(n)rⁿ = −nrⁿ𝔗_Q(n) − 𝒯(n)` (`λN > 0`, `Q ≥ 2`). -/
theorem P4b2 {N : ℝ} (hN : 0 < lam * N) (hQ : 2 ≤ Qn N) {n : ℕ} (hn : 1 ≤ n) :
    mcoef N n - ((n * Elementary.singSeries n * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) =
      -(((n * Real.exp (-((n : ℝ) * nu N)) * TQtail N n : ℝ)) : ℂ) - Tcal N n := by
  have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  rw [mcoef_eq hN hQ n, singSeries_split N hn]
  unfold Tcal
  simp only [if_pos hn', Int.natAbs_natCast]
  have hg : ∀ q, ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 2 *
      (Elementary.cqZ q n : ℂ) = (Elementary.gP5 n q : ℂ) := by
    intro q; unfold Elementary.gP5; push_cast; ring
  set r : ℂ := (((n : ℝ) * Real.exp (-((n : ℝ) * nu N)) : ℝ) : ℂ) with hr
  have hr' : ((((n : ℤ) : ℝ) * Real.exp (-(nu N * ((n : ℤ) : ℝ))) : ℝ) : ℂ) = r := by
    rw [hr]; push_cast; ring_nf
  rw [hr']
  have e : ∀ q ∈ Finset.Icc 1 (Qn N), ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 2 *
      ((Elementary.cqZ q n : ℂ) * (r - Tq N q n)) =
      (Elementary.gP5 n q : ℂ) * r - (Elementary.gP5 n q : ℂ) * Tq N q n := by
    intro q _
    rw [← hg q]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.sum_mul, hr]
  push_cast
  ring

/-! ## `|T_q(n)| ≤ 2q²Q²/(π³|n|)` (integration by parts) -/

/-- One half-line of Lemma `lem:P4b`(1), second bound: for `ν > 0`, `|c| = 2π`, `δ > 0`, `m ≠ 0`,
`|∫_δ^∞ (ν + icβ)^{−2} e(−mβ) dβ| ≤ 1/(4π³|m|δ²)`. Integration by parts with `u = (ν + icβ)^{−2}`,
`v = e(−mβ)/(−2πim)`: the boundary term is `≤ 1/(8π³|m|δ²)` (`|ν + icδ| ≥ 2πδ`) and
`|∫ u'v| ≤ (2/|m|) ∫_δ^∞ (2πβ)^{−3} dβ = 1/(8π³|m|δ²)`. -/
theorem norm_integral_Ioi_ibp {ν c δ : ℝ} (hν : 0 < ν) (hc : |c| = 2 * Real.pi) (hδ : 0 < δ) {m : ℤ}
    (hm : m ≠ 0) :
    ‖∫ β in Set.Ioi δ, (((ν : ℂ) + I * c * β) ^ 2)⁻¹ * eAdd (-(m : ℝ) * β)‖ ≤
      1 / (4 * Real.pi ^ 3 * |(m : ℝ)| * δ ^ 2) := by
  have hpi := Real.pi_pos
  have hc0 : c ≠ 0 := by intro h; rw [h, abs_zero] at hc; linarith
  have hc2 : c ^ 2 = 4 * Real.pi ^ 2 := by rw [← sq_abs, hc]; ring
  have hm0 : (0 : ℝ) < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm)
  set w : ℝ → ℂ := fun β => (ν : ℂ) + I * c * β with hw_def
  have hw_re : ∀ β, (w β).re = ν := fun β => by simp [w]
  have hw_im : ∀ β, (w β).im = c * β := fun β => by simp [w]
  have hw0 : ∀ β, w β ≠ 0 := fun β h => by have := hw_re β; rw [h, Complex.zero_re] at this; linarith
  have hwn : ∀ β, |c| * |β| ≤ ‖w β‖ := fun β => by
    have := Complex.abs_im_le_norm (w β); rw [hw_im, abs_mul] at this; exact this
  have hwc : Continuous w := by simp only [w]; fun_prop
  set K : ℂ := 2 * (Real.pi : ℂ) * I * (-(m : ℂ)) with hK_def
  have hK0 : K ≠ 0 := by
    simp only [K, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero, Real.pi_ne_zero,
      Complex.I_ne_zero, neg_eq_zero, Int.cast_eq_zero, hm, or_self, not_false_eq_true]
  have hKn : ‖K‖ = 2 * Real.pi * |(m : ℝ)| := by
    simp only [K, norm_mul, norm_neg, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Complex.norm_intCast,
      Real.norm_eq_abs, abs_of_pos hpi, mul_one]
  have hKre : ∀ β : ℝ, (K * β).re = 0 := fun β => by simp [K]
  have hE : ∀ β : ℝ, eAdd (-(m : ℝ) * β) = cexp (K * β) := fun β => by
    unfold eAdd; congr 1; simp only [K]; push_cast; ring
  -- u, u', v, v'
  set u : ℝ → ℂ := fun β => (w β ^ 2)⁻¹ with hu_def
  set u' : ℝ → ℂ := fun β => -(2 * w β * (I * c)) / (w β ^ 2) ^ 2 with hu'_def
  set v : ℝ → ℂ := fun β => cexp (K * β) / K with hv_def
  set v' : ℝ → ℂ := fun β => cexp (K * β) with hv'_def
  have hwd : ∀ β, HasDerivAt w (I * c) β := fun β => by
    have h := ((hasDerivAt_id β).ofReal_comp.const_mul (I * c)).const_add (ν : ℂ)
    simpa [w] using h
  have hud : ∀ β, HasDerivAt u (u' β) β := fun β => by
    have h := ((hwd β).pow 2).inv (pow_ne_zero 2 (hw0 β))
    convert h using 1
    simp only [u', Pi.pow_apply]
    push_cast
    ring
  have hvd : ∀ β, HasDerivAt v (v' β) β := fun β => by
    have h := (((hasDerivAt_id β).ofReal_comp.const_mul K).cexp).div_const K
    have e1 : v' β = cexp (K * ↑(id β)) * (K * ((1 : ℝ) : ℂ)) / K := by
      simp only [v', id, Complex.ofReal_one, mul_one]; field_simp
    rw [e1]; exact h
  have huc : Continuous u := hwc.pow 2 |>.inv₀ fun β => pow_ne_zero 2 (hw0 β)
  have hu'c : Continuous u' :=
    ((continuous_const.mul hwc).mul continuous_const).neg.div ((hwc.pow 2).pow 2)
      fun β => pow_ne_zero 2 (pow_ne_zero 2 (hw0 β))
  have hvc : Continuous v := by simp only [v]; fun_prop
  have hv'c : Continuous v' := by simp only [v']; fun_prop
  -- norms
  have hnv' : ∀ β : ℝ, ‖v' β‖ = 1 := fun β => by simp only [v', Complex.norm_exp, hKre, Real.exp_zero]
  have hnv : ∀ β : ℝ, ‖v β‖ = 1 / (2 * Real.pi * |(m : ℝ)|) := fun β => by
    simp only [v]; rw [norm_div, (hnv' β : ‖cexp (K * β)‖ = 1), hKn]
  have hnu : ∀ β : ℝ, 0 < β → ‖u β‖ ≤ 1 / (4 * Real.pi ^ 2) * β ^ (-2 : ℝ) := fun β hβ => by
    have h1 := hwn β
    rw [hc, abs_of_pos hβ] at h1
    have h2 : β ^ (-2 : ℝ) = (β ^ 2)⁻¹ := by
      rw [Real.rpow_neg hβ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simp only [u]
    rw [norm_inv, norm_pow, h2]
    have h3 : (2 * Real.pi * β) ^ 2 ≤ ‖w β‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [show 1 / (4 * Real.pi ^ 2) * (β ^ 2)⁻¹ = ((2 * Real.pi * β) ^ 2)⁻¹ by field_simp; ring]
    exact inv_anti₀ (by positivity) h3
  have hnu' : ∀ β : ℝ, 0 < β → ‖u' β‖ ≤ 1 / (2 * Real.pi ^ 2) * β ^ (-3 : ℝ) := fun β hβ => by
    have h1 := hwn β
    rw [hc, abs_of_pos hβ] at h1
    have h2 : β ^ (-3 : ℝ) = (β ^ 3)⁻¹ := by
      rw [Real.rpow_neg hβ.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hwp : 0 < ‖w β‖ := norm_pos_iff.2 (hw0 β)
    have e : ‖u' β‖ = 2 * (2 * Real.pi) / ‖w β‖ ^ 3 := by
      simp only [u']
      rw [norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I, Complex.norm_real,
        Real.norm_eq_abs, hc, Complex.norm_ofNat]
      field_simp
    rw [e, h2]
    have h3 : (2 * Real.pi * β) ^ 3 ≤ ‖w β‖ ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    rw [div_le_iff₀ (by positivity)]
    calc 2 * (2 * Real.pi) = 1 / (2 * Real.pi ^ 2) * (β ^ 3)⁻¹ * (2 * Real.pi * β) ^ 3 := by
          field_simp
      _ ≤ 1 / (2 * Real.pi ^ 2) * (β ^ 3)⁻¹ * ‖w β‖ ^ 3 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  -- integrability
  have hI2 : IntegrableOn (fun β : ℝ => 1 / (4 * Real.pi ^ 2) * β ^ (-2 : ℝ)) (Set.Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hδ).const_mul _
  have hI3 : IntegrableOn (fun β : ℝ => 1 / (2 * Real.pi ^ 2) * (1 / (2 * Real.pi * |(m : ℝ)|)) * β ^ (-3 : ℝ))
      (Set.Ioi δ) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hδ).const_mul _
  have huv' : IntegrableOn (fun β => u β * v' β) (Set.Ioi δ) := by
    refine Integrable.mono' hI2 (huc.mul hv'c).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun β hβ => ?_)
    rw [norm_mul, hnv', mul_one]; exact hnu β (lt_trans hδ hβ)
  have hu'v : IntegrableOn (fun β => u' β * v β) (Set.Ioi δ) := by
    refine Integrable.mono' hI3 (hu'c.mul hvc).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun β hβ => ?_)
    rw [norm_mul, hnv]
    have := hnu' β (lt_trans hδ hβ)
    calc ‖u' β‖ * (1 / (2 * Real.pi * |(m : ℝ)|)) ≤ 1 / (2 * Real.pi ^ 2) * β ^ (-3 : ℝ) *
          (1 / (2 * Real.pi * |(m : ℝ)|)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  -- limits
  have h0 : Filter.Tendsto (u * v) (nhdsWithin δ (Set.Ioi δ)) (nhds (u δ * v δ)) :=
    ((huc.mul hvc).tendsto δ).mono_left nhdsWithin_le_nhds
  have hinf : Filter.Tendsto (u * v) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun β : ℝ => 1 / (4 * Real.pi ^ 2) * (1 / (2 * Real.pi * |(m : ℝ)|)) * (β ^ 2)⁻¹)
        Filter.atTop (nhds 0) := by
      have := (tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (two_ne_zero (α := ℕ)))).const_mul
        (1 / (4 * Real.pi ^ 2) * (1 / (2 * Real.pi * |(m : ℝ)|)))
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Filter.eventually_gt_atTop 0] with β hβ
    have h2 : β ^ (-2 : ℝ) = (β ^ 2)⁻¹ := by
      rw [Real.rpow_neg hβ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [Pi.mul_apply, norm_mul, hnv]
    have := hnu β hβ
    rw [h2] at this
    calc ‖u β‖ * (1 / (2 * Real.pi * |(m : ℝ)|)) ≤ 1 / (4 * Real.pi ^ 2) * (β ^ 2)⁻¹ *
          (1 / (2 * Real.pi * |(m : ℝ)|)) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun x _ => hud x) (fun x _ => hvd x) huv' hu'v h0 hinf
  -- the integrand is `u v'`
  have hint : ∫ β in Set.Ioi δ, (((ν : ℂ) + I * c * β) ^ 2)⁻¹ * eAdd (-(m : ℝ) * β) =
      ∫ β in Set.Ioi δ, u β * v' β := by
    refine setIntegral_congr_fun measurableSet_Ioi fun β _ => ?_
    simp only [u, v', w, hE]
  rw [hint, hibp, zero_sub]
  -- bounds
  have hb1 : ‖u δ * v δ‖ ≤ 1 / (4 * Real.pi ^ 2) * δ ^ (-2 : ℝ) * (1 / (2 * Real.pi * |(m : ℝ)|)) := by
    rw [norm_mul, hnv]; exact mul_le_mul_of_nonneg_right (hnu δ hδ) (by positivity)
  have hb2 : ‖∫ β in Set.Ioi δ, u' β * v β‖ ≤
      ∫ β in Set.Ioi δ, 1 / (2 * Real.pi ^ 2) * (1 / (2 * Real.pi * |(m : ℝ)|)) * β ^ (-3 : ℝ) := by
    refine norm_integral_le_of_norm_le hI3 (ae_restrict_of_forall_mem measurableSet_Ioi fun β hβ => ?_)
    rw [norm_mul, hnv]
    calc ‖u' β‖ * (1 / (2 * Real.pi * |(m : ℝ)|)) ≤ 1 / (2 * Real.pi ^ 2) * β ^ (-3 : ℝ) *
          (1 / (2 * Real.pi * |(m : ℝ)|)) :=
          mul_le_mul_of_nonneg_right (hnu' β (lt_trans hδ hβ)) (by positivity)
      _ = _ := by ring
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hδ] at hb2
  have hd2 : δ ^ (-2 : ℝ) = (δ ^ 2)⁻¹ := by
    rw [Real.rpow_neg hδ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hd2' : δ ^ ((-3 : ℝ) + 1) = (δ ^ 2)⁻¹ := by norm_num [hd2]
  rw [hd2'] at hb2
  rw [hd2] at hb1
  calc ‖-(u δ * v δ) - ∫ β in Set.Ioi δ, u' β * v β‖
      ≤ ‖u δ * v δ‖ + ‖∫ β in Set.Ioi δ, u' β * v β‖ := by
        rw [sub_eq_add_neg, ← neg_add]; rw [norm_neg]; exact norm_add_le _ _
    _ ≤ 1 / (4 * Real.pi ^ 2) * (δ ^ 2)⁻¹ * (1 / (2 * Real.pi * |(m : ℝ)|)) +
        1 / (2 * Real.pi ^ 2) * (1 / (2 * Real.pi * |(m : ℝ)|)) * (-(δ ^ 2)⁻¹ / ((-3 : ℝ) + 1)) :=
        add_le_add hb1 hb2
    _ = 1 / (4 * Real.pi ^ 3 * |(m : ℝ)| * δ ^ 2) := by
        field_simp
        ring

/-- **Lemma `lem:P4b`(1), second bound**: for `n ≠ 0`, `|T_q(n)| ≤ 2q²Q²/(π³|n|)` (`λN > 0`, `Q ≥ 1`, `q ≥ 1`); the two
half-lines `β > δ_q` and `β < −δ_q` (`β ↦ −β`) each contribute `≤ 1/(4π³|n|δ_q²)`. -/
theorem norm_Tq_le_div {N : ℝ} (hN : 0 < lam * N) (hQ : 1 ≤ Qn N) {q : ℕ} (hq : 1 ≤ q) {n : ℤ} (hn : n ≠ 0) :
    ‖Tq N q n‖ ≤ 2 * (q : ℝ) ^ 2 * (Qn N : ℝ) ^ 2 / (Real.pi ^ 3 * |(n : ℝ)|) := by
  have hν := nu_pos_of hN
  have hpi := Real.pi_pos
  have hδ := Farey.delta_pos hQ hq
  set δ := Farey.delta (Qn N) q with hδdef
  set f : ℝ → ℂ := fun β => (Farey.Yb N β)⁻¹ ^ 2 * eAdd (-(n : ℝ) * β) with hf
  have hfi : Integrable f := Farey.integrable_Yb_sq hN n
  have hs : {β : ℝ | δ < |β|} = Set.Iio (-δ) ∪ Set.Ioi δ := by
    ext β
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-δ)) (Set.Ioi δ) :=
    Set.disjoint_left.2 fun x hx hx' => by
      simp only [Set.mem_Iio, Set.mem_Ioi] at hx hx'; linarith
  have hsplit : Tq N q n = (∫ β in Set.Iio (-δ), f β) + ∫ β in Set.Ioi δ, f β := by
    unfold Tq
    rw [hs]
    exact setIntegral_union hdisj measurableSet_Ioi hfi.integrableOn hfi.integrableOn
  -- the half-line `β > δ`
  have h1 : ‖∫ β in Set.Ioi δ, f β‖ ≤ 1 / (4 * Real.pi ^ 3 * |(n : ℝ)| * δ ^ 2) := by
    have e : ∫ β in Set.Ioi δ, f β =
        ∫ β in Set.Ioi δ, (((nu N : ℂ) + I * ((-(2 * Real.pi) : ℝ) : ℂ) * β) ^ 2)⁻¹ * eAdd (-(n : ℝ) * β) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun β _ => ?_
      simp only [f, Farey.Yb, inv_pow]
      congr 2
      push_cast
      ring
    rw [e]
    exact norm_integral_Ioi_ibp (c := -(2 * Real.pi)) hν (by rw [abs_neg, abs_of_pos (by positivity)]) hδ hn
  -- the half-line `β < −δ`
  have h2 : ‖∫ β in Set.Iio (-δ), f β‖ ≤ 1 / (4 * Real.pi ^ 3 * |(n : ℝ)| * δ ^ 2) := by
    have e : ∫ β in Set.Iio (-δ), f β =
        ∫ β in Set.Ioi δ, (((nu N : ℂ) + I * ((2 * Real.pi : ℝ) : ℂ) * β) ^ 2)⁻¹ *
          eAdd (-((-n : ℤ) : ℝ) * β) := by
      rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
      refine setIntegral_congr_fun measurableSet_Ioi fun β _ => ?_
      simp only [f, Farey.Yb, inv_pow]
      push_cast
      ring_nf
    rw [e]
    have hn' : (-n : ℤ) ≠ 0 := neg_ne_zero.2 hn
    have h := norm_integral_Ioi_ibp (c := 2 * Real.pi) hν (by rw [abs_of_pos (by positivity)]) hδ hn'
    have habs : |(((-n : ℤ)) : ℝ)| = |(n : ℝ)| := by rw [Int.cast_neg, abs_neg]
    rw [habs] at h
    exact h
  have hQ0 : (0 : ℝ) < Qn N := by exact_mod_cast hQ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
  rw [hsplit]
  calc ‖(∫ β in Set.Iio (-δ), f β) + ∫ β in Set.Ioi δ, f β‖
      ≤ ‖∫ β in Set.Iio (-δ), f β‖ + ‖∫ β in Set.Ioi δ, f β‖ := norm_add_le _ _
    _ ≤ 1 / (4 * Real.pi ^ 3 * |(n : ℝ)| * δ ^ 2) + 1 / (4 * Real.pi ^ 3 * |(n : ℝ)| * δ ^ 2) := add_le_add h2 h1
    _ = 2 * (q : ℝ) ^ 2 * (Qn N : ℝ) ^ 2 / (Real.pi ^ 3 * |(n : ℝ)|) := by
        rw [hδdef, Farey.delta]
        field_simp
        ring

end

end Goldbach.Analytic.LowOrder
