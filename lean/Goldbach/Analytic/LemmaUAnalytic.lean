/-
Faz 5 M5a. Paper §7 Lemma 7.4 (`lem:U`, "Uniform bound for the main term"), analytic part: `Φ̄_N ≤ a₁ log N + a₀`,
with the certificate's `a₁ = Cert.Sharp.a1Val Cert.Box.n0D1` (`LemmaUa1.lean`) and `a₀ = Cert.Sharp.a0Val`
(`Compose.lean`), i.e. the very constants of `K⁺_*` (`Cert.Sharp.Ifin`); the numerical bounds `a₁ ≤ 0.525335583659`,
`a₀ = a₀' ≤ 3.26443` are the certificate's (`enc_a1Val`; `Cert.Sharp.enc_a0Val_I`, (i+); Sürüm 1.3 (replaced by (i+)):
`a₀♮ ≤ 7.44`).

Proof as in the paper: Lemma 6.5(d) (`A6d_zeta`, `A6d_q`) with `q = tκ√N`, `log q = L/2 + log t + log κ`; the bound
`Ḡ_N ≤ (L/2) α + β⁺`; Lemma 7.2 (`curve_segment_le`) for `α` and `β⁺` with `v_t = c̄/t`; on the curve, the weights
`k(t) = √t (1 + (c̄/t)²)^{−1/4} = Cert...kfun` (`LemmaEK.kfun`) and `h(t) = k(t)(1 + c̄/t)` are increasing and Lemma K
(`LemmaEK.lemmaK_curve`) bounds `k(t) 𝔡_n(c̄/t)`; on the segment `t = 1` the functions are the certificate's `φ₁`
(`Cert.Sharp.phi1`) and, since (i+), `φ₀'` (`Cert.Box.phi0I`; Sürüm 1.3: `φ₀♮`, `Cert.Box.phi0`). On the curve the (i+)
proof applies Lemma K in its `(0,1]` form after rescaling, `c' = c̄/t₁` (`code/notes/S1_iplus_lemma.md` §9 D4).

(i+) (definitions.md Sürüm 1.5/1.5a; `code/notes/S1_iplus_lemma.md` §2, §3, §9; faz5_iplus): `lemmaU_main` now uses the
splitting step `Zhat_le_splitS` (Lemma S with `Φ ≥ 0`, `Λ = L/2 ≥ Λ₀ = ℓ(t) = max(L_*/2, −log(tκ))`, Lemma S′), the
segment function `φ₀'` (`Cert.Box.phi0I`) and the curve entry `max(E_lo, E_hi, c_d)` (`Cert.Box.curveI`); `a₀ = a₀'`.
Lemma S′ needs `N ≥ N_*`, so `lemmaU_main` holds for every real `N ≥ N_*` (as in the paper; before (i+) the Lean
statement held for every `N ≥ 1`). The general splitting step `Zhat_le_split` (Sürüm 1.3) is kept.
-/
import Goldbach.Analytic.ZeroMajorantsA6
import Goldbach.Analytic.CurveSegment
import Goldbach.Analytic.LemmaEK
import Goldbach.Cert.Close2d

open Set Filter Topology

namespace Goldbach.Analytic

noncomputable section

open Goldbach.Cert

/-! ## The curve weights `k(t)`, `h(t)` -/

/-- `(t²)^{1/4} = √t` for `t ≥ 0`. -/
lemma sq_rpow_quarter {t : ℝ} (ht : 0 ≤ t) : (t ^ 2) ^ (1 / 4 : ℝ) = √t := by
  rw [← Real.rpow_two, ← Real.rpow_mul ht, Real.sqrt_eq_rpow]
  norm_num

/-- `k(t) = t (t² + c²)^{−1/4} = √t · (1 + (c/t)²)^{−1/4}` for `t > 0`. -/
theorem kfun_eq {c t : ℝ} (ht : 0 < t) :
    LemmaEK.kfun c t = √t * Box.w4 (c / t) := by
  have ht2 : 0 < t ^ 2 := by positivity
  have hg : 0 < t ^ 2 + c ^ 2 := by positivity
  rw [← Box.w4_eq_rpow]
  have e : 1 + (c / t) ^ 2 = (t ^ 2 + c ^ 2) * (t ^ 2)⁻¹ := by field_simp
  rw [e, Real.mul_rpow hg.le (inv_nonneg.2 ht2.le), Real.inv_rpow ht2.le, Real.rpow_neg ht2.le, inv_inv,
    sq_rpow_quarter ht.le]
  unfold LemmaEK.kfun
  have hs : √t * √t = t := Real.mul_self_sqrt ht.le
  calc t * (t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) = (√t * √t) * (t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) := by rw [hs]
    _ = √t * ((t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) * √t) := by ring

/-- `k(1) = (1 + c²)^{−1/4} = w4 c`. -/
theorem kfun_one (c : ℝ) : LemmaEK.kfun c 1 = Box.w4 c := by
  unfold LemmaEK.kfun
  rw [← Box.w4_eq_rpow, one_pow, one_mul]

/-- `k` is increasing on `(0,1]` (positive derivative, `LemmaEK.hasDerivAt_kfun`). -/
theorem kfun_le_one {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    LemmaEK.kfun c t ≤ LemmaEK.kfun c 1 := by
  have hmono : StrictMonoOn (LemmaEK.kfun c) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro x _; exact (LemmaEK.hasDerivAt_kfun (t := x) hc).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      rw [(LemmaEK.hasDerivAt_kfun (t := x) hc).deriv]
      have hg : 0 < x ^ 2 + c ^ 2 := by positivity
      apply mul_pos (Real.rpow_pos_of_pos hg _)
      have : x ^ 2 / (2 * (x ^ 2 + c ^ 2)) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg c, sq_nonneg x, mul_pos hc hc]
      linarith
  exact (hmono.le_iff_le (Set.mem_Ioi.2 ht0) (Set.mem_Ioi.2 one_pos)).2 ht1

/-- Derivative of `h(t) = (t + c)(t² + c²)^{−1/4}`. -/
theorem hasDerivAt_hfun {c t : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ => (x + c) * (x ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)))
      ((t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) * (1 - (t + c) * t / (2 * (t ^ 2 + c ^ 2)))) t := by
  have hg : 0 < t ^ 2 + c ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c ^ 2) (2 * t) t := by
    have := (hasDerivAt_pow 2 t).add_const (c ^ 2)
    simpa using this
  have h2 := h1.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hg.ne')
  have h3 := ((hasDerivAt_id t).add_const c).mul h2
  refine (show HasDerivAt (fun x : ℝ => (x + c) * (x ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ))) _ t from h3).congr_deriv ?_
  rw [Real.rpow_sub hg, Real.rpow_one]
  simp only [id]
  field_simp
  ring

/-- `h(t) = (t + c)(t² + c²)^{−1/4}` is increasing on `(0,1]` (its log-derivative has the sign of
`t² − ct + 2c² > 0`, paper proof of Lemma 7.4). -/
theorem hfun_le_one {c t : ℝ} (hc : 0 < c) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (t + c) * (t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) ≤ (1 + c) * (1 ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) := by
  have hmono : StrictMonoOn (fun x : ℝ => (x + c) * (x ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ))) (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · intro x _; exact (hasDerivAt_hfun (t := x) hc).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : (0 : ℝ) < x := hx
      rw [(hasDerivAt_hfun (t := x) hc).deriv]
      have hg : 0 < x ^ 2 + c ^ 2 := by positivity
      apply mul_pos (Real.rpow_pos_of_pos hg _)
      have : (x + c) * x / (2 * (x ^ 2 + c ^ 2)) < 1 := by
        rw [div_lt_one (by positivity)]; nlinarith [sq_nonneg (x - c / 2), mul_pos hc hc]
      linarith
  exact (hmono.le_iff_le (Set.mem_Ioi.2 ht0) (Set.mem_Ioi.2 one_pos)).2 ht1

/-- `h(t) = k(t) (1 + c/t)` for `t > 0`. -/
theorem hfun_eq {c t : ℝ} (ht : 0 < t) :
    (t + c) * (t ^ 2 + c ^ 2) ^ (-(1 / 4 : ℝ)) = LemmaEK.kfun c t * (1 + c / t) := by
  unfold LemmaEK.kfun
  field_simp

/-- The three curve inequalities used in Lemma 7.4 (`0 < t ≤ 1`, `c > 0`):
`k(t) ≤ k(1)`, `k(t)(1 + c/t) ≤ k(1)(1 + c)`, `k(t) 𝔡_n(c/t) ≤ k(1) 𝔡_n(c)` (Lemma K), with
`k(t) = √t·w4(c/t)`, `k(1) = w4 c`. -/
theorem curve_weights {c t n : ℝ} (hc : 0 < c) (hn : 0 ≤ n) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    √t * Box.w4 (c / t) ≤ Box.w4 c ∧
    √t * Box.w4 (c / t) * (1 + c / t) ≤ Box.w4 c * (1 + c) ∧
    √t * Box.w4 (c / t) * Box.dN n (c / t) ≤ Box.w4 c * Box.dN n c := by
  have hk := kfun_le_one hc ht0 ht1
  rw [kfun_eq ht0, kfun_one] at hk
  refine ⟨hk, ?_, ?_⟩
  · have h := hfun_le_one hc ht0 ht1
    rw [hfun_eq ht0, hfun_eq one_pos, kfun_eq ht0, kfun_one, div_one] at h
    exact h
  · have h := LemmaEK.lemmaK_curve hc hn ht0 ht1
    rw [kfun_eq ht0, kfun_one] at h
    exact h

/-! ## Lemma 7.4 -/

lemma kapU_pos : 0 < Box.kapU := by unfold Box.kapU; norm_num

lemma lamU_pos : 0 < Box.lamU := by unfold Box.lamU; norm_num

lemma cbarU_pos : 0 < Box.cbarU := by
  have hs : (3 : ℝ) < √Box.NstarU := (Real.lt_sqrt (by norm_num)).2 (by unfold Box.NstarU; norm_num)
  have hkm : 0 < Box.kapmU := by
    unfold Box.kapmU
    have : 1 / √Box.NstarU < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hs
    unfold Box.kapU; linarith
  unfold Box.cbarU Box.lamU; have := Real.pi_pos; positivity

lemma n0D1_nonneg : (0 : ℝ) ≤ Box.n0D1 := by unfold Box.n0D1; norm_num

lemma n0Zeta_nonneg : (0 : ℝ) ≤ Box.n0Zeta := by unfold Box.n0Zeta; norm_num

lemma cAf_n0D1_nonneg : 0 ≤ Sharp.cAf Box.n0D1 := by
  unfold Sharp.cAf Sharp.sqpi Sharp.s2p Sharp.n1 Box.n0D1; have := Real.pi_pos; positivity

lemma cB_nonneg : 0 ≤ Sharp.cB := by
  unfold Sharp.cB Sharp.sp2 Sharp.n1; have := Real.pi_pos; positivity

lemma enc_n0D1 : Enc Box.n0D1 0 (372453 / 500000 : ℝ) := by
  unfold Enc Box.n0D1; norm_num

/-- `b_B(u) = √(π/2)(n₁ log(κ(e+1+u)) + n₁)` (`Cert.Box.bBN`) is nondecreasing on `[0,∞)`. -/
lemma bBN_mono {u u' : ℝ} (hu : 0 ≤ u) (h : u ≤ u') : Box.bBN u ≤ Box.bBN u' := by
  have he := Real.exp_pos 1
  have hk := kapU_pos
  unfold Box.bBN
  have hl : Real.log (Box.kapU * (Real.exp 1 + 1 + u)) ≤ Real.log (Box.kapU * (Real.exp 1 + 1 + u')) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hpi := Real.pi_pos
  have : 1 / Real.pi * Real.log (Box.kapU * (Real.exp 1 + 1 + u)) ≤
      1 / Real.pi * Real.log (Box.kapU * (Real.exp 1 + 1 + u')) :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have hs : 0 ≤ Real.sqrt (Real.pi / 2) := Real.sqrt_nonneg _
  nlinarith

/-- The pointwise step of Lemma 7.4: for `q = tκ√N ≥ 1`, with `L = log N`,
`Ẑ_q(arctan u) ≤ (L/2)(c_A + c_B(1+u)) + max(x(t,u), y(t,u))`, where `b_B(t,u) = b_B(u) + √(π/2) n₁ log t`,
`x = b_A^ζ + (1+u) b_B(t,u) + 𝔡_{n₀^ζ}(u)`, `y = b_A + c_A log t + (1+u) b_B(t,u) + 𝔡_{n₀^{D1}}(u)`. -/
theorem Zhat_le_split {N t u : ℝ} (hN : 1 ≤ N) (htpos : 0 < t) (hq : 1 ≤ t * Box.kapU * √N) (hu : 0 ≤ u) :
    Zhat (t * Box.kapU * √N) (Real.arctan u) ≤
      Real.log N / 2 * (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + u)) +
        max (Box.bAzN + (1 + u) * (Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t) + Box.dN Box.n0Zeta u)
          (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t +
            (1 + u) * (Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t) + Box.dN Box.n0D1 u) := by
  have he := Real.exp_pos 1
  have hpi := Real.pi_pos
  have hk := kapU_pos
  have hsN : 0 < √N := Real.sqrt_pos.2 (by linarith)
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN
  set q := t * Box.kapU * √N with hqdef
  have hq0 : 0 < q := by positivity
  have hlogq : Real.log q = Real.log t + Real.log Box.kapU + Real.log N / 2 := by
    rw [hqdef, Real.log_mul (by positivity) hsN.ne', Real.log_mul htpos.ne' hk.ne', Real.log_sqrt (by linarith)]
  have hz := A6d_zeta hu
  have hd := A6d_q hq hu
  have he1u : 0 < Real.exp 1 + 1 + u := by positivity
  have hep : 0 < Real.exp 1 + 2 / Real.pi := by positivity
  -- expansions
  have e1 : √(Real.pi / 2) * (1 + u) * (Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Sharp.n1) =
      Real.log N / 2 * (Sharp.cB * (1 + u)) + (1 + u) * (Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t) := by
    rw [Real.log_mul hq0.ne' he1u.ne', hlogq]
    unfold Box.bBN Sharp.cB Sharp.sp2 Sharp.n1
    rw [Real.log_mul hk.ne' he1u.ne']
    ring
  have e2 : √Real.pi * Box.n0D1 * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
      (2 / Real.pi * (Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Sharp.n1) +
        Box.n0D1 * Real.log (1 + 2 / Real.pi / Real.exp 1)) =
      Real.log N / 2 * Sharp.cAf Box.n0D1 + (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t) := by
    rw [Real.log_mul hq0.ne' he.ne', Real.log_exp, Real.log_mul hq0.ne' hep.ne', hlogq]
    unfold Box.bAdN Sharp.cAf Sharp.sqpi Sharp.s2p Sharp.n1
    have e3 : 2 / Real.pi / Real.exp 1 = 2 / (Real.pi * Real.exp 1) := by rw [div_div]
    rw [e3, ← sqrt_pi_div_two_mul_two_div_pi]
    ring
  have hlz : Real.log (Real.exp 1 + 1 + u) ≤ Real.log (q * (Real.exp 1 + 1 + u)) :=
    Real.log_le_log he1u (by nlinarith)
  have hn1 : 0 ≤ Sharp.n1 := by unfold Sharp.n1; positivity
  have hsp : 0 ≤ √(Real.pi / 2) * (1 + u) := by positivity
  have hzq : √(Real.pi / 2) * (1 + u) * (Sharp.n1 * Real.log (Real.exp 1 + 1 + u) + Sharp.n1) ≤
      √(Real.pi / 2) * (1 + u) * (Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Sharp.n1) := by
    apply mul_le_mul_of_nonneg_left _ hsp
    have := mul_le_mul_of_nonneg_left hlz hn1
    linarith
  have hcl : 0 ≤ Real.log N / 2 * Sharp.cAf Box.n0D1 := mul_nonneg (by linarith) cAf_n0D1_nonneg
  set x := Box.bAzN + (1 + u) * (Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t) + Box.dN Box.n0Zeta u
    with hxdef
  set y := Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t +
    (1 + u) * (Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t) + Box.dN Box.n0D1 u with hydef
  have hx := le_max_left x y
  have hy := le_max_right x y
  unfold Zhat
  refine max_le ?_ ?_
  · linarith [hz, hzq, e1, hx, hxdef, hcl]
  · linarith [hd, e1, e2, hy, hydef]


/-! ## (i+): Lemma S and the new splitting step -/

/-- `ℓ(t) = max(L_*/2, −log(tκ))` (`S1_iplus_lemma.md` (1.2)). -/
noncomputable def ellS (t : ℝ) : ℝ := max (Box.LstarU / 2) (-Real.log (t * Box.kapU))

/-- **Lemma S** (`S1_iplus_lemma.md` §9 D1): for `Φ ≥ 0` and `Λ ≥ Λ₀`,
`max(X, ΛΦ + Y) ≤ ΛΦ + max(X − Λ₀Φ, Y)`. -/
theorem split_max_le {X Y Λ Λ₀ Φ : ℝ} (hΦ : 0 ≤ Φ) (hΛ : Λ₀ ≤ Λ) :
    max X (Λ * Φ + Y) ≤ Λ * Φ + max (X - Λ₀ * Φ) Y := by
  have h0 : Λ₀ * Φ ≤ Λ * Φ := mul_le_mul_of_nonneg_right hΛ hΦ
  have h1 : X ≤ Λ * Φ + (X - Λ₀ * Φ) := by linarith
  exact max_le (h1.trans (add_le_add le_rfl (le_max_left _ _))) (add_le_add le_rfl (le_max_right _ _))

lemma phitU_eq (u : ℝ) : Box.phitU u = Sharp.cAf Box.n0D1 + Sharp.cB * (1 + u) := by
  unfold Box.phitU Box.cAU Box.cBU Sharp.cAf Sharp.cB Sharp.sqpi Sharp.s2p Sharp.sp2 Sharp.n1
  ring

lemma phitU_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Box.phitU u := by
  have h1 := Box.cAU_nonneg
  have h2 := Box.cBU_nonneg
  unfold Box.phitU
  exact add_nonneg h1 (mul_nonneg h2 (by linarith))

/-- **(i+) splitting step** (`S1_iplus_lemma.md` §3.2): for `N ≥ N_*`, `t > 0`, `q = tκ√N ≥ 1`, `u ≥ 0`,
`Ẑ_q(arctan u) ≤ (L/2) φ̃(u) + max(U_ζ(u) − ℓ(t) φ̃(u), y(t,u))`, with `L = log N`,
`y = b_A + c_A log t + (1+u) b_B(t,u) + 𝔡_{n₀^{D1}}(u)`, `b_B(t,u) = b_B(u) + √(π/2) n₁ log t`.
Lemma S′: `L/2 ≥ ℓ(t)` (from `N ≥ N_*` and `q ≥ 1`). -/
theorem Zhat_le_splitS {N t u : ℝ} (hN : Box.NstarU ≤ N) (htpos : 0 < t) (hq : 1 ≤ t * Box.kapU * √N)
    (hu : 0 ≤ u) :
    Zhat (t * Box.kapU * √N) (Real.arctan u) ≤
      Real.log N / 2 * Box.phitU u +
        max (Box.UzN u - ellS t * Box.phitU u)
          (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t +
            (1 + u) * (Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t) + Box.dN Box.n0D1 u) := by
  have hNs : (0 : ℝ) < Box.NstarU := by unfold Box.NstarU; norm_num
  have hN1 : 1 ≤ N := le_trans (by unfold Box.NstarU; norm_num) hN
  have he := Real.exp_pos 1
  have hpi := Real.pi_pos
  have hk := kapU_pos
  have hsN : 0 < √N := Real.sqrt_pos.2 (by linarith)
  set q := t * Box.kapU * √N with hqdef
  have hq0 : 0 < q := by positivity
  have hlogq : Real.log q = Real.log t + Real.log Box.kapU + Real.log N / 2 := by
    rw [hqdef, Real.log_mul (by positivity) hsN.ne', Real.log_mul htpos.ne' hk.ne', Real.log_sqrt (by linarith)]
  have hz := A6d_zeta hu
  have hd := A6d_q hq hu
  have he1u : 0 < Real.exp 1 + 1 + u := by positivity
  have hep : 0 < Real.exp 1 + 2 / Real.pi := by positivity
  have e1 : √(Real.pi / 2) * (1 + u) * (Sharp.n1 * Real.log (q * (Real.exp 1 + 1 + u)) + Sharp.n1) =
      Real.log N / 2 * (Sharp.cB * (1 + u)) + (1 + u) * (Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t) := by
    rw [Real.log_mul hq0.ne' he1u.ne', hlogq]
    unfold Box.bBN Sharp.cB Sharp.sp2 Sharp.n1
    rw [Real.log_mul hk.ne' he1u.ne']
    ring
  have e2 : √Real.pi * Box.n0D1 * Real.log (q * Real.exp 1) + √(Real.pi / 2) *
      (2 / Real.pi * (Sharp.n1 * Real.log (q * (Real.exp 1 + 2 / Real.pi)) + Sharp.n1) +
        Box.n0D1 * Real.log (1 + 2 / Real.pi / Real.exp 1)) =
      Real.log N / 2 * Sharp.cAf Box.n0D1 + (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t) := by
    rw [Real.log_mul hq0.ne' he.ne', Real.log_exp, Real.log_mul hq0.ne' hep.ne', hlogq]
    unfold Box.bAdN Sharp.cAf Sharp.sqpi Sharp.s2p Sharp.n1
    have e3 : 2 / Real.pi / Real.exp 1 = 2 / (Real.pi * Real.exp 1) := by rw [div_div]
    rw [e3, ← sqrt_pi_div_two_mul_two_div_pi]
    ring
  -- the ζ bound is `U_ζ(u)`
  have hzU : ZplusZeta (Real.arctan u) ≤ Box.UzN u := by
    unfold Sharp.n1 at hz
    unfold Box.UzN
    linarith
  -- the q bound
  have hqb : Zplusq q (Real.arctan u) ≤ Real.log N / 2 * Box.phitU u +
      (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t +
        (1 + u) * (Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t) + Box.dN Box.n0D1 u) := by
    rw [phitU_eq]
    linarith [hd, e1, e2]
  -- Lemma S′: `ℓ(t) ≤ L/2`
  have hell : ellS t ≤ Real.log N / 2 := by
    unfold ellS
    apply max_le
    · have := Real.log_le_log hNs hN
      unfold Box.LstarU; linarith
    · have h0 : 0 ≤ Real.log q := Real.log_nonneg hq
      have : Real.log (t * Box.kapU) = Real.log t + Real.log Box.kapU := Real.log_mul htpos.ne' hk.ne'
      linarith
  have hphi : 0 ≤ Box.phitU u := phitU_nonneg hu
  unfold Zhat
  exact le_trans (max_le_max hzU hqb) (split_max_le hphi hell)

set_option maxHeartbeats 3200000 in
/-- **Lemma 7.4 (U♮), analytic part, (i+).** For every real `N ≥ N_*` and every `(t,u) ∈ 𝓡̄_N`, i.e.
`1/(κ√N) ≤ t ≤ 1`, `0 ≤ u ≤ ū_t = c̄/t`:
`Ḡ_N(t,u) = (tκλ)^{1/2}(1+u²)^{−1/4} Ẑ_{tκ√N}(arctan u) ≤ a₁ log N + a₀`,
with the certificate's `a₁ = Cert.Sharp.a1Val Cert.Box.n0D1` and `a₀ = Cert.Sharp.a0Val = a₀'` ((i+)). Hence
`Φ̄_N = sup_{𝓡̄_N} Ḡ_N ≤ a₁ log N + a₀'`. The hypothesis `N ≥ N_*` (Lemma S′) replaces `N ≥ 1` (critic A1). -/
theorem lemmaU_main {N t u : ℝ} (hN : Box.NstarU ≤ N) (ht0 : 1 / (Box.kapU * √N) ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ Box.cbarU / t) :
    √(t * Box.kapU * Box.lamU) * (1 + u ^ 2) ^ (-(1 / 4 : ℝ)) * Zhat (t * Box.kapU * √N) (Real.arctan u) ≤
      Sharp.a1Val Box.n0D1 * Real.log N + Sharp.a0Val := by
  have hN1 : 1 ≤ N := le_trans (by unfold Box.NstarU; norm_num) hN
  have he := Real.exp_pos 1
  have hpi := Real.pi_pos
  have hk := kapU_pos
  have hl := lamU_pos
  have hc := cbarU_pos
  have hsN : 0 < √N := Real.sqrt_pos.2 (by linarith)
  have hL : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hkN : 0 < Box.kapU * √N := by positivity
  have htm : 0 < 1 / (Box.kapU * √N) := by positivity
  have hcA := cAf_n0D1_nonneg
  have hcB := cB_nonneg
  have hcAU := Box.cAU_nonneg
  have hcBU := Box.cBU_nonneg
  have hn1 : 0 ≤ Sharp.n1 := by unfold Sharp.n1; positivity
  have hskl : 0 < √(Box.kapU * Box.lamU) := Real.sqrt_pos.2 (by positivity)
  set tmin := 1 / (Box.kapU * √N) with htmin
  -- the functions of Lemma 7.4 ((i+))
  set bB : ℝ → ℝ → ℝ := fun t u => Box.bBN u + √(Real.pi / 2) * Sharp.n1 * Real.log t with hbB
  set xf : ℝ → ℝ → ℝ := fun t u => Box.UzN u - ellS t * Box.phitU u with hxf
  set yf : ℝ → ℝ → ℝ := fun t u => Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t + (1 + u) * bB t u +
    Box.dN Box.n0D1 u with hyf
  set P : ℝ → ℝ → ℝ := fun t u => √(t * Box.kapU * Box.lamU) * Box.w4 u with hP
  set αf : ℝ → ℝ → ℝ := fun t u => P t u * (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + u)) with hαf
  set βf : ℝ → ℝ → ℝ := fun t u => P t u * max 0 (max (xf t u) (yf t u)) with hβf
  have hP0 : ∀ t u, 0 ≤ P t u := fun t u => mul_nonneg (Real.sqrt_nonneg _) (Box.w4_pos u).le
  have hPt : ∀ t t' u, t ≤ t' → P t u ≤ P t' u := by
    intro t t' u h
    simp only [hP]
    apply mul_le_mul_of_nonneg_right _ (Box.w4_pos u).le
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_right h hk.le
    exact mul_le_mul_of_nonneg_right this hl.le
  have hsqrt : ∀ t, 0 ≤ t → √(t * Box.kapU * Box.lamU) = √t * √(Box.kapU * Box.lamU) := by
    intro t ht; rw [mul_assoc, Real.sqrt_mul ht]
  have hv : ContinuousOn (fun t => Box.cbarU / t) (Icc tmin 1) :=
    continuousOn_const.div continuousOn_id fun x hx => (htm.trans_le hx.1).ne'
  -- monotonicity in `t` of `x⁺`, `y`
  have hbBt : ∀ t t' u, 0 < t → t ≤ t' → 0 ≤ u → (1 + u) * bB t u ≤ (1 + u) * bB t' u := by
    intro t t' u ht h hu
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    simp only [hbB]
    have := Real.log_le_log ht h
    have : √(Real.pi / 2) * Sharp.n1 * Real.log t ≤ √(Real.pi / 2) * Sharp.n1 * Real.log t' :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hellt : ∀ t t', 0 < t → t ≤ t' → ellS t' ≤ ellS t := by
    intro t t' ht h
    unfold ellS
    apply max_le_max le_rfl
    have := Real.log_le_log (mul_pos ht hk) (mul_le_mul_of_nonneg_right h hk.le)
    linarith
  have hmaxt : ∀ t t' u, 0 < t → t ≤ t' → 0 ≤ u →
      max 0 (max (xf t u) (yf t u)) ≤ max 0 (max (xf t' u) (yf t' u)) := by
    intro t t' u ht h hu
    have h1 := hbBt t t' u ht h hu
    have h2 : Sharp.cAf Box.n0D1 * Real.log t ≤ Sharp.cAf Box.n0D1 * Real.log t' :=
      mul_le_mul_of_nonneg_left (Real.log_le_log ht h) hcA
    have h3 : ellS t' * Box.phitU u ≤ ellS t * Box.phitU u :=
      mul_le_mul_of_nonneg_right (hellt t t' ht h) (phitU_nonneg hu)
    apply max_le_max le_rfl
    apply max_le_max
    · simp only [hxf]; linarith
    · simp only [hyf]; linarith
  -- sSup facts
  have hbdd1 : BddAbove (Sharp.phi1 Box.n0D1 '' Icc 0 Sharp.cbar) :=
    ⟨234161505357 / 100000000000, by rintro _ ⟨v, hv, rfl⟩; exact Sharp.phi1_le _ enc_n0D1 v hv⟩
  have hphi1 : ∀ v, 0 ≤ v → v ≤ Box.cbarU →
      √(Box.kapU * Box.lamU) * (Box.w4 v * (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + v))) ≤ 2 * Sharp.a1Val Box.n0D1 := by
    intro v hv0 hv1
    have hmem : v ∈ Icc 0 Sharp.cbar := ⟨hv0, by rw [← Box.cbarU_eq]; exact hv1⟩
    have hle := le_csSup hbdd1 (mem_image_of_mem _ hmem)
    have e : Box.w4 v * (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + v)) = Sharp.phi1 Box.n0D1 v := by
      unfold Sharp.phi1 Box.w4; rw [sq]; ring
    rw [e]
    unfold Sharp.a1Val
    rw [Box.sklU_eq]
    rw [Box.sklU_eq] at hskl
    have := mul_le_mul_of_nonneg_left hle hskl.le
    linarith
  have hbdd0 : BddAbove ((fun v => max 0 (Box.phi0I v)) '' Icc 0 Box.cbarU) := by
    refine ⟨Box.A0I / √(Box.kapU * Box.lamU), ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [le_div_iff₀ hskl, mul_comm]
    exact Box.a0I_segment_le hv.1 hv.2
  have ha0seg : ∀ v, 0 ≤ v → v ≤ Box.cbarU → √(Box.kapU * Box.lamU) * max 0 (Box.phi0I v) ≤ Sharp.a0Val := by
    intro v hv0 hv1
    have hle := le_csSup hbdd0 (mem_image_of_mem (fun v => max 0 (Box.phi0I v)) ⟨hv0, hv1⟩)
    unfold Sharp.a0Val
    exact mul_le_mul_of_nonneg_left (hle.trans (le_max_left _ _)) hskl.le
  have ha0curve : √(Box.kapU * Box.lamU) * Box.curveI ≤ Sharp.a0Val := by
    unfold Sharp.a0Val
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hskl.le
  -- α ≤ 2 a₁ on 𝓡̄_N (unchanged)
  have hα : ∀ t u, tmin ≤ t → t ≤ 1 → 0 ≤ u → u ≤ Box.cbarU / t → αf t u ≤ 2 * Sharp.a1Val Box.n0D1 := by
    refine curve_segment_le hv ?_ ?_ ?_
    · intro t t' u h0 h h1 hu _
      simp only [hαf]
      exact mul_le_mul_of_nonneg_right (hPt t t' u h) (by positivity)
    · intro t h0 h1
      have ht : 0 < t := htm.trans_le h0
      obtain ⟨hk1, hh1, -⟩ := curve_weights hc n0D1_nonneg ht h1
      simp only [hαf, hP]
      rw [hsqrt t ht.le]
      have hk1' := mul_le_mul_of_nonneg_left hk1 hcA
      have hh1' := mul_le_mul_of_nonneg_left hh1 hcB
      have hw := hphi1 Box.cbarU hc.le le_rfl
      have : √t * √(Box.kapU * Box.lamU) * Box.w4 (Box.cbarU / t) *
          (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + Box.cbarU / t)) =
          √(Box.kapU * Box.lamU) * (Sharp.cAf Box.n0D1 * (√t * Box.w4 (Box.cbarU / t)) +
            Sharp.cB * (√t * Box.w4 (Box.cbarU / t) * (1 + Box.cbarU / t))) := by ring
      rw [this]
      refine le_trans ?_ hw
      apply mul_le_mul_of_nonneg_left _ hskl.le
      linarith [hk1', hh1']
    · intro u hu0 hu1
      rw [div_one] at hu1
      simp only [hαf, hP]
      rw [one_mul]
      have := hphi1 u hu0 hu1
      linarith [show √(Box.kapU * Box.lamU) * Box.w4 u * (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + u)) =
        √(Box.kapU * Box.lamU) * (Box.w4 u * (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + u))) by ring]
  -- β⁺ ≤ a₀' on 𝓡̄_N ((i+))
  have hβ : ∀ t u, tmin ≤ t → t ≤ 1 → 0 ≤ u → u ≤ Box.cbarU / t → βf t u ≤ Sharp.a0Val := by
    refine curve_segment_le hv ?_ ?_ ?_
    · intro t t' u h0 h h1 hu _
      simp only [hβf]
      exact mul_le_mul (hPt t t' u h) (hmaxt t t' u (htm.trans_le h0) h hu) (le_max_left _ _) (hP0 t' u)
    · intro t h0 h1
      have ht : 0 < t := htm.trans_le h0
      have hlt : Real.log t ≤ 0 := Real.log_nonpos ht.le h1
      obtain ⟨hk1, hh1, hdZ⟩ := curve_weights (n := Box.n0Zeta) hc n0Zeta_nonneg ht h1
      obtain ⟨-, -, hdD⟩ := curve_weights (n := Box.n0D1) hc n0D1_nonneg ht h1
      set k := √t * Box.w4 (Box.cbarU / t) with hkdef
      have hk0 : 0 ≤ k := mul_nonneg (Real.sqrt_nonneg _) (Box.w4_pos _).le
      have hv0 : 0 ≤ Box.cbarU / t := div_nonneg hc.le ht.le
      have hw0 := (Box.w4_pos Box.cbarU).le
      -- `b_B(t, c̄/t) ≤ b_B(1, c̄) = bBN c̄`
      have hbB1 : bB t (Box.cbarU / t) ≤ Box.bBN Box.cbarU := by
        simp only [hbB]
        unfold Box.bBN Sharp.n1
        have hpos : 0 < Box.kapU * (Real.exp 1 + 1 + Box.cbarU / t) := mul_pos hk (by linarith)
        have e : Real.log (Box.kapU * (Real.exp 1 + 1 + Box.cbarU / t)) + Real.log t =
            Real.log (Box.kapU * ((Real.exp 1 + 1) * t + Box.cbarU)) := by
          rw [← Real.log_mul hpos.ne' ht.ne']; congr 1; field_simp
        have hle : Real.log (Box.kapU * ((Real.exp 1 + 1) * t + Box.cbarU)) ≤
            Real.log (Box.kapU * (Real.exp 1 + 1 + Box.cbarU)) :=
          Real.log_le_log (mul_pos hk (by nlinarith)) (mul_le_mul_of_nonneg_left
            (by nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ Real.exp 1 + 1)]) hk.le)
        have hs : 0 ≤ Real.sqrt (Real.pi / 2) * (1 / Real.pi) := by positivity
        have : Real.sqrt (Real.pi / 2) * (1 / Real.pi * Real.log (Box.kapU * (Real.exp 1 + 1 + Box.cbarU / t)) +
            1 / Real.pi) + √(Real.pi / 2) * (1 / Real.pi) * Real.log t =
            Real.sqrt (Real.pi / 2) * (1 / Real.pi) * Real.log (Box.kapU * ((Real.exp 1 + 1) * t + Box.cbarU)) +
              Real.sqrt (Real.pi / 2) * (1 / Real.pi) := by
          rw [← e]; ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left hle hs]
      have hdD0 : 0 ≤ Box.dN Box.n0D1 Box.cbarU := Box.dN_nonneg n0D1_nonneg hc.le
      -- D1 part: `k · [y]⁺ ≤ c_d`
      have hA : k * max 0 ((1 + Box.cbarU / t) * bB t (Box.cbarU / t)) ≤
          Box.w4 Box.cbarU * ((1 + Box.cbarU) * max 0 (Box.bBN Box.cbarU)) := by
        have h1' : max 0 ((1 + Box.cbarU / t) * bB t (Box.cbarU / t)) ≤
            (1 + Box.cbarU / t) * max 0 (Box.bBN Box.cbarU) :=
          max_le (mul_nonneg (by linarith) (le_max_left _ _))
            (mul_le_mul_of_nonneg_left (hbB1.trans (le_max_right _ _)) (by linarith))
        calc k * max 0 ((1 + Box.cbarU / t) * bB t (Box.cbarU / t))
            ≤ k * ((1 + Box.cbarU / t) * max 0 (Box.bBN Box.cbarU)) := mul_le_mul_of_nonneg_left h1' hk0
          _ = (k * (1 + Box.cbarU / t)) * max 0 (Box.bBN Box.cbarU) := by ring
          _ ≤ (Box.w4 Box.cbarU * (1 + Box.cbarU)) * max 0 (Box.bBN Box.cbarU) :=
              mul_le_mul_of_nonneg_right hh1 (le_max_left _ _)
          _ = Box.w4 Box.cbarU * ((1 + Box.cbarU) * max 0 (Box.bBN Box.cbarU)) := by ring
      have hkd : k * (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t + Box.dN Box.n0D1 (Box.cbarU / t)) ≤
          Box.w4 Box.cbarU * (max 0 Box.bAdN + Box.dN Box.n0D1 Box.cbarU) := by
        have h1' : Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t ≤ max 0 Box.bAdN := by
          have := mul_nonpos_of_nonneg_of_nonpos hcA hlt
          linarith [le_max_right 0 Box.bAdN]
        have h2 := mul_le_mul_of_nonneg_left h1' hk0
        have h3 := mul_le_mul_of_nonneg_right hk1 (le_max_left 0 Box.bAdN)
        have e1 : k * (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t + Box.dN Box.n0D1 (Box.cbarU / t)) =
            k * (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t) + k * Box.dN Box.n0D1 (Box.cbarU / t) := by ring
        have e2 : Box.w4 Box.cbarU * (max 0 Box.bAdN + Box.dN Box.n0D1 Box.cbarU) =
            Box.w4 Box.cbarU * max 0 Box.bAdN + Box.w4 Box.cbarU * Box.dN Box.n0D1 Box.cbarU := by ring
        rw [e1, e2]; linarith
      have hY : k * max 0 (yf t (Box.cbarU / t)) ≤ Box.cdU := by
        have hsplitY : yf t (Box.cbarU / t) = (1 + Box.cbarU / t) * bB t (Box.cbarU / t) +
            (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t + Box.dN Box.n0D1 (Box.cbarU / t)) := by
          simp only [hyf]; ring
        rw [hsplitY]
        have hsub : max 0 ((1 + Box.cbarU / t) * bB t (Box.cbarU / t) +
              (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t + Box.dN Box.n0D1 (Box.cbarU / t))) ≤
            max 0 ((1 + Box.cbarU / t) * bB t (Box.cbarU / t)) +
              max 0 (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t + Box.dN Box.n0D1 (Box.cbarU / t)) :=
          max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) (add_le_add (le_max_right _ _) (le_max_right _ _))
        have hD : k * max 0 (Box.bAdN + Sharp.cAf Box.n0D1 * Real.log t + Box.dN Box.n0D1 (Box.cbarU / t)) ≤
            Box.w4 Box.cbarU * (max 0 Box.bAdN + Box.dN Box.n0D1 Box.cbarU) := by
          rw [mul_max_of_nonneg _ _ hk0, mul_zero]
          exact max_le (mul_nonneg hw0 (add_nonneg (le_max_left _ _) hdD0)) hkd
        have h3 := mul_le_mul_of_nonneg_left hsub hk0
        have e4 : Box.cdU = Box.w4 Box.cbarU * ((1 + Box.cbarU) * max 0 (Box.bBN Box.cbarU)) +
            Box.w4 Box.cbarU * (max 0 Box.bAdN + Box.dN Box.n0D1 Box.cbarU) := by
          unfold Box.cdU; ring
        rw [e4]
        nlinarith [hA, hD, h3]
      -- ζ part: `k · x⁺ ≤ max(E_lo, E_hi)`
      have hX : k * xf t (Box.cbarU / t) ≤ max Box.ElowU Box.EhighU := by
        have hell1 : Box.LstarU / 2 ≤ ellS t := le_max_left _ _
        have hell2 : -Real.log (t * Box.kapU) ≤ ellS t := le_max_right _ _
        have hneg := Box.bAz_sub_cstar_neg
        have e : k * xf t (Box.cbarU / t) = k * (Box.bAzN - ellS t * Box.cAU) +
            (k * (1 + Box.cbarU / t)) *
              (Box.cBU * (Real.log (Real.exp 1 + 1 + Box.cbarU / t) + 1 - ellS t)) +
            k * Box.dN Box.n0Zeta (Box.cbarU / t) := by
          simp only [hxf]; unfold Box.UzN Box.phitU Box.cBU; ring
        have p1 : k * (Box.bAzN - ellS t * Box.cAU) ≤ 0 := by
          have h' : Box.LstarU / 2 * Box.cAU ≤ ellS t * Box.cAU := mul_le_mul_of_nonneg_right hell1 hcAU
          have h'' : Box.bAzN - ellS t * Box.cAU ≤ 0 := by unfold Box.cstarU at hneg; linarith
          exact mul_nonpos_of_nonneg_of_nonpos hk0 h''
        have hh0 : 0 ≤ k * (1 + Box.cbarU / t) := mul_nonneg hk0 (by linarith)
        have hq1 : 0 < Real.exp 1 + 1 + Box.cbarU / t := by linarith
        have ht1p : 0 < Box.t1U := Box.t1U_pos
        rcases le_total t Box.t1U with htt | htt
        · -- `t ≤ t₁`: `E_lo` (Lemma K after scaling `s = t/t₁`, `c' = c̄/t₁`)
          obtain ⟨s, hsdef⟩ : ∃ s, s = t / Box.t1U := ⟨_, rfl⟩
          have hs0 : 0 < s := by rw [hsdef]; exact div_pos ht ht1p
          have hs1 : s ≤ 1 := by rw [hsdef]; exact (div_le_one ht1p).2 htt
          have hc' : 0 < Box.cbarU / Box.t1U := div_pos hc ht1p
          have hcs : Box.cbarU / Box.t1U / s = Box.cbarU / t := by rw [hsdef]; field_simp
          have hts : √t = √Box.t1U * √s := by
            rw [← Real.sqrt_mul ht1p.le]; congr 1; rw [hsdef]; field_simp
          obtain ⟨-, hh1', hdZ'⟩ := curve_weights (n := Box.n0Zeta) hc' n0Zeta_nonneg hs0 hs1
          rw [hcs] at hh1' hdZ'
          have hk' : k = √Box.t1U * (√s * Box.w4 (Box.cbarU / t)) := by rw [hkdef, hts]; ring
          have hsq1 : 0 ≤ √Box.t1U := Real.sqrt_nonneg _
          have p3 : k * Box.dN Box.n0Zeta (Box.cbarU / t) ≤
              Box.kT1 * Box.dN Box.n0Zeta (Box.cbarU / Box.t1U) := by
            have h' := mul_le_mul_of_nonneg_left hdZ' hsq1
            rw [hk']; unfold Box.kT1
            calc √Box.t1U * (√s * Box.w4 (Box.cbarU / t)) * Box.dN Box.n0Zeta (Box.cbarU / t)
                = √Box.t1U * (√s * Box.w4 (Box.cbarU / t) * Box.dN Box.n0Zeta (Box.cbarU / t)) := by ring
              _ ≤ √Box.t1U * (Box.w4 (Box.cbarU / Box.t1U) * Box.dN Box.n0Zeta (Box.cbarU / Box.t1U)) := h'
              _ = √Box.t1U * Box.w4 (Box.cbarU / Box.t1U) * Box.dN Box.n0Zeta (Box.cbarU / Box.t1U) := by ring
          have hhk : k * (1 + Box.cbarU / t) ≤ Box.kT1 * (1 + Box.cbarU / Box.t1U) := by
            have h' := mul_le_mul_of_nonneg_left hh1' hsq1
            rw [hk']; unfold Box.kT1
            calc √Box.t1U * (√s * Box.w4 (Box.cbarU / t)) * (1 + Box.cbarU / t)
                = √Box.t1U * (√s * Box.w4 (Box.cbarU / t) * (1 + Box.cbarU / t)) := by ring
              _ ≤ √Box.t1U * (Box.w4 (Box.cbarU / Box.t1U) * (1 + Box.cbarU / Box.t1U)) := h'
              _ = √Box.t1U * Box.w4 (Box.cbarU / Box.t1U) * (1 + Box.cbarU / Box.t1U) := by ring
          -- `log(e+1+c̄/t) + log(tκ) = log(κ((e+1)t + c̄))`
          have htk : 0 < t * Box.kapU := mul_pos ht hk
          have hct : Box.cbarU / t * t = Box.cbarU := div_mul_cancel₀ _ ht.ne'
          have hlogid : Real.log (Real.exp 1 + 1 + Box.cbarU / t) + Real.log (t * Box.kapU) =
              Real.log (Box.kapU * ((Real.exp 1 + 1) * t + Box.cbarU)) := by
            rw [← Real.log_mul hq1.ne' htk.ne']
            congr 1
            calc (Real.exp 1 + 1 + Box.cbarU / t) * (t * Box.kapU)
                = Box.kapU * ((Real.exp 1 + 1) * t + Box.cbarU / t * t) := by ring
              _ = Box.kapU * ((Real.exp 1 + 1) * t + Box.cbarU) := by rw [hct]
          have hin0 : 0 < (Real.exp 1 + 1) * t + Box.cbarU := by
            have : 0 < (Real.exp 1 + 1) * t := mul_pos (by linarith) ht
            linarith
          have hmon : Real.log (Box.kapU * ((Real.exp 1 + 1) * t + Box.cbarU)) ≤
              Real.log (Box.kapU * ((Real.exp 1 + 1) * Box.t1U + Box.cbarU)) := by
            apply Real.log_le_log (mul_pos hk hin0)
            apply mul_le_mul_of_nonneg_left _ hk.le
            have := mul_le_mul_of_nonneg_left htt (by linarith : (0 : ℝ) ≤ Real.exp 1 + 1)
            linarith
          have p2a : Box.cBU * (Real.log (Real.exp 1 + 1 + Box.cbarU / t) + 1 - ellS t) ≤ max 0 Box.bBt1 := by
            have h' : Real.log (Real.exp 1 + 1 + Box.cbarU / t) + 1 - ellS t ≤
                Real.log (Box.kapU * ((Real.exp 1 + 1) * Box.t1U + Box.cbarU)) + 1 := by linarith
            have h2 := mul_le_mul_of_nonneg_left h' hcBU
            unfold Box.bBt1
            exact h2.trans (le_max_right _ _)
          have p2 : (k * (1 + Box.cbarU / t)) *
                (Box.cBU * (Real.log (Real.exp 1 + 1 + Box.cbarU / t) + 1 - ellS t)) ≤
              Box.kT1 * (1 + Box.cbarU / Box.t1U) * max 0 Box.bBt1 := by
            calc (k * (1 + Box.cbarU / t)) *
                  (Box.cBU * (Real.log (Real.exp 1 + 1 + Box.cbarU / t) + 1 - ellS t))
                ≤ (k * (1 + Box.cbarU / t)) * max 0 Box.bBt1 := mul_le_mul_of_nonneg_left p2a hh0
              _ ≤ Box.kT1 * (1 + Box.cbarU / Box.t1U) * max 0 Box.bBt1 :=
                  mul_le_mul_of_nonneg_right hhk (le_max_left _ _)
          have p1' : 0 ≤ Box.kT1 * max 0 (Box.bAzN - Box.cstarU) :=
            mul_nonneg Box.kT1_nonneg (le_max_left _ _)
          rw [e]
          refine le_trans ?_ (le_max_left _ _)
          unfold Box.ElowU
          linarith [p1, p2, p3, p1']
        · -- `t₁ ≤ t`: `E_hi`
          have hct : Box.cbarU / t ≤ Box.cbarU / Box.t1U := div_le_div_of_nonneg_left hc.le ht1p htt
          have hlog : Real.log (Real.exp 1 + 1 + Box.cbarU / t) ≤
              Real.log (Real.exp 1 + 1 + Box.cbarU / Box.t1U) := Real.log_le_log hq1 (by linarith)
          have p2a : Box.cBU * (Real.log (Real.exp 1 + 1 + Box.cbarU / t) + 1 - ellS t) ≤
              Box.cBU * max 0 Box.betaT1 := by
            apply mul_le_mul_of_nonneg_left _ hcBU
            unfold Box.betaT1
            have := le_max_right 0 (Real.log (Real.exp 1 + 1 + Box.cbarU / Box.t1U) + 1 - Box.LstarU / 2)
            linarith
          have p2 : (k * (1 + Box.cbarU / t)) *
                (Box.cBU * (Real.log (Real.exp 1 + 1 + Box.cbarU / t) + 1 - ellS t)) ≤
              Box.w4 Box.cbarU * (1 + Box.cbarU) * (Box.cBU * max 0 Box.betaT1) := by
            calc (k * (1 + Box.cbarU / t)) *
                  (Box.cBU * (Real.log (Real.exp 1 + 1 + Box.cbarU / t) + 1 - ellS t))
                ≤ (k * (1 + Box.cbarU / t)) * (Box.cBU * max 0 Box.betaT1) := mul_le_mul_of_nonneg_left p2a hh0
              _ ≤ Box.w4 Box.cbarU * (1 + Box.cbarU) * (Box.cBU * max 0 Box.betaT1) :=
                  mul_le_mul_of_nonneg_right hh1 (mul_nonneg hcBU (le_max_left _ _))
          have p1' : 0 ≤ Box.w4 Box.cbarU * max 0 (Box.bAzN - Box.cstarU) := mul_nonneg hw0 (le_max_left _ _)
          rw [e]
          refine le_trans ?_ (le_max_right _ _)
          unfold Box.EhighU
          linarith [p1, p2, hdZ, p1']
      -- the curve value: `β⁺(t, c̄/t) = √(κλ) · (k · max⁺(x⁺, y))`
      have eβ : βf t (Box.cbarU / t) =
          √(Box.kapU * Box.lamU) * (k * max 0 (max (xf t (Box.cbarU / t)) (yf t (Box.cbarU / t)))) := by
        simp only [hβf, hP]; rw [hsqrt t ht.le, hkdef]; ring
      show βf t (Box.cbarU / t) ≤ Sharp.a0Val
      rw [eβ]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hskl.le) ha0curve
      have hcd0 := Box.cdU_nonneg
      rw [mul_max_of_nonneg _ _ hk0, mul_zero, mul_max_of_nonneg _ _ hk0]
      unfold Box.curveI
      refine max_le (le_trans hcd0 (le_max_right _ _)) (max_le (le_trans hX (le_max_left _ _)) ?_)
      exact le_trans (mul_le_mul_of_nonneg_left (le_max_right 0 _) hk0) (le_trans hY (le_max_right _ _))
    · intro u hu0 hu1
      rw [div_one] at hu1
      have hx1 : xf 1 u ≤ Box.UzN u - Box.LstarU / 2 * Box.phitU u := by
        simp only [hxf]
        have := mul_le_mul_of_nonneg_right
          (le_max_left (Box.LstarU / 2) (-Real.log (1 * Box.kapU))) (phitU_nonneg hu0)
        unfold ellS; linarith
      have hy1 : yf 1 u = Box.yN u := by
        simp only [hyf, hbB]; rw [Real.log_one]; unfold Box.yN; ring
      have hm : max 0 (max (xf 1 u) (yf 1 u)) ≤
          max 0 (max (Box.UzN u - Box.LstarU / 2 * Box.phitU u) (Box.yN u)) := by
        rw [hy1]; exact max_le_max le_rfl (max_le_max hx1 le_rfl)
      have hP1 : P 1 u = √(Box.kapU * Box.lamU) * Box.w4 u := by simp only [hP]; rw [one_mul]
      have e : √(Box.kapU * Box.lamU) * Box.w4 u *
            max 0 (max (Box.UzN u - Box.LstarU / 2 * Box.phitU u) (Box.yN u)) =
          √(Box.kapU * Box.lamU) * max 0 (Box.phi0I u) := by
        unfold Box.phi0I
        rw [mul_assoc, mul_max_of_nonneg _ _ (Box.w4_pos u).le, mul_zero]
      show βf 1 u ≤ Sharp.a0Val
      simp only [hβf]
      rw [hP1]
      calc √(Box.kapU * Box.lamU) * Box.w4 u * max 0 (max (xf 1 u) (yf 1 u))
          ≤ √(Box.kapU * Box.lamU) * Box.w4 u *
              max 0 (max (Box.UzN u - Box.LstarU / 2 * Box.phitU u) (Box.yN u)) :=
            mul_le_mul_of_nonneg_left hm (mul_nonneg hskl.le (Box.w4_pos u).le)
        _ = √(Box.kapU * Box.lamU) * max 0 (Box.phi0I u) := e
        _ ≤ Sharp.a0Val := ha0seg u hu0 hu1
  -- assemble
  have htpos : 0 < t := htm.trans_le ht0
  have hq : 1 ≤ t * Box.kapU * √N := by
    have := (div_le_iff₀ hkN).1 ht0
    linarith [show t * (Box.kapU * √N) = t * Box.kapU * √N by ring]
  have hsplit := Zhat_le_splitS hN htpos hq hu0
  rw [Box.w4_eq_rpow]
  have hPtu := hP0 t u
  have h1 : P t u * Zhat (t * Box.kapU * √N) (Real.arctan u) ≤
      Real.log N / 2 * αf t u + βf t u := by
    have hsplit' : Zhat (t * Box.kapU * √N) (Real.arctan u) ≤
        Real.log N / 2 * (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + u)) + max (xf t u) (yf t u) := by
      rw [← phitU_eq]; exact hsplit
    have hm : max (xf t u) (yf t u) ≤ max 0 (max (xf t u) (yf t u)) := le_max_right _ _
    have := mul_le_mul_of_nonneg_left (hsplit'.trans (add_le_add le_rfl hm)) hPtu
    have eq : P t u * (Real.log N / 2 * (Sharp.cAf Box.n0D1 + Sharp.cB * (1 + u)) + max 0 (max (xf t u) (yf t u))) =
        Real.log N / 2 * αf t u + βf t u := by simp only [hαf, hβf]; ring
    rw [eq] at this
    exact this
  have h2 := hα t u ht0 ht1 hu0 hu1
  have h3 := hβ t u ht0 ht1 hu0 hu1
  have hL2 : 0 ≤ Real.log N / 2 := by linarith
  have := mul_le_mul_of_nonneg_left h2 hL2
  simp only [hP] at h1
  nlinarith [h1, this, h3]

/-! ## Lemma A.1 (A8) (2) -/

/-- **Lemma A.1 (A8) (2)** with the certificate's objects: for every real `q ≥ 1`,
`Ẑ_q(0) ≤ 𝒵₀^♯(log q) = c_Z log q + 𝔷_{1,n₀^∨}`, where `c_Z = Cert.Sharp.cZ Ifin`, `𝔷_{1,n₀^∨} = Cert.Sharp.zv Ifin`
(the terms of `Cert.Sharp.Rsh`; `Ifin.n0D1 = Box.n0D1`, `Ifin.n0z = Box.n0Zeta`, `Close2d`). This is Lemma 6.5(c),
second bound (`A6c_zero`). -/
theorem A8_2 {q : ℝ} (hq : 1 ≤ q) :
    Zhat q 0 ≤ Sharp.cZ Estar.Ifin * Real.log q + Sharp.zv Estar.Ifin := by
  have h := A6c_zero hq
  unfold Sharp.cZ Sharp.zv Sharp.n0v
  rw [Estar.Ifin_n0D1, Estar.Ifin_n0z]
  exact h

end

end Goldbach.Analytic
