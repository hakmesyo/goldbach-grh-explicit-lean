import Mathlib
import Goldbach.Elementary.RhoMoments

/-!
# Second moments of `ϱ`, Abel-summation parts (Phase 5, Lean M6c, W2): Lemma A5(2)–(4)

Paper: Lemma `lem:A5`(2)–(4) (`paper/sections/s8_variance.tex`; notes `lemmas_4c_part2.md` §1.5). With
`G(x) = Σ_{n≤x} ϱ(n)² ≤ G⁺(x) = c_g x(1+log x)³` (`A5_1`, M6a), `P₃(v) = v³+3v²+6v+6`:
(2) `Σ_{n>x} ϱ(n)²n^{−2} ≤ 2c_g P₃(1+log x)/x` (`x ≥ 1`);
(3) `Σ_{n≤n₂} ϱ(n)²(2+log(n₂/n))² ≤ 10c_g n₂(1+log n₂)³` (`n₂ ≥ 1`);
(4) `Σ_{n≥1} ϱ(n)²n²e^{−2n/T} ≤ c_g T³[e^{−2}ℓ³ + (15/8)ℓ²(ℓ+3)]` (`T ≥ 1`, `ℓ = 1+log T`).
The constants are the paper's. The paper's Abel summation with integrals is written here as discrete Abel summation
(`abel_rho`) and comparison of increments through derivatives (`incr_le_of_deriv_le`), with the same primitives:
`−P₃(1+log t)/t` (derivative `(1+log t)³/t²`) in (2); `t((2+L)²+2(2+L)+2)`, `L = log(n₂/t)` (derivative `(2+L)²`;
its value at `n₂` is `10n₂` = the paper's `∫_0^{n₂}`) in (3); `−G⁺w + c_gT³ℓ²(ℓ+3)Q(t/T)` with
`Q(s) = −e^{−2s}(s⁵/2+5s⁴/4+5s³/2+15s²/4+15s/4+15/8)`, `Q′ = s⁵e^{−2s}`, `Q(0) = −15/8 = −5!/2⁶` in (4)
(the paper's bounds `1+log t ≤ ℓs`, `4+log t ≤ (3+ℓ)s` are used verbatim).
-/

namespace Goldbach.Elementary

open Finset Real

/-! ## Tools -/

/-- **Increment comparison**: if `K′ ≤ F′` on `(a,b)`, then `K(b) − K(a) ≤ F(b) − F(a)`. -/
theorem incr_le_of_deriv_le {F K F' K' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ t ∈ Set.Icc a b, HasDerivAt F (F' t) t) (hK : ∀ t ∈ Set.Icc a b, HasDerivAt K (K' t) t)
    (hle : ∀ t ∈ Set.Ioo a b, K' t ≤ F' t) : K b - K a ≤ F b - F a := by
  have hmono : MonotoneOn (fun t => F t - K t) (Set.Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) (f' := fun t => F' t - K' t)
    · intro t ht
      exact ((hF t ht).continuousAt.sub (hK t ht).continuousAt).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hF t (Set.Ioo_subset_Icc_self ht)).sub (hK t (Set.Ioo_subset_Icc_self ht))).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have := hle t ht
      linarith
  have := hmono (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab) hab
  simp only at this
  linarith

/-- `G(n) = Σ_{1≤k≤n} ϱ(k)²`. -/
noncomputable def Grho (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, rho k ^ 2

theorem Grho_nonneg (n : ℕ) : 0 ≤ Grho n := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem Grho_succ (n : ℕ) : Grho (n + 1) = Grho n + rho (n + 1) ^ 2 := by
  unfold Grho; rw [Finset.sum_Icc_succ_top (by omega)]

theorem Grho_mono {m n : ℕ} (h : m ≤ n) : Grho m ≤ Grho n := by
  unfold Grho
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h) (fun _ _ _ => sq_nonneg _)

/-- `G(n) ≤ c_g n(1+log n)³` (`A5_1`). -/
theorem Grho_le {n : ℕ} (hn : 1 ≤ n) : Grho n ≤ cg * n * (1 + Real.log n) ^ 3 := by
  have h := A5_1 (x := (n : ℝ)) (by exact_mod_cast hn)
  rw [Nat.floor_natCast] at h
  exact h

/-- **Discrete Abel summation**. -/
theorem abel_rho (f : ℕ → ℝ) (M : ℕ) : ∀ K, M ≤ K →
    ∑ n ∈ Ioc M K, rho n ^ 2 * f n =
      Grho K * f (K + 1) - Grho M * f (M + 1) + ∑ n ∈ Ioc M K, Grho n * (f n - f (n + 1)) := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ K hMK ih =>
    rw [Finset.sum_Ioc_succ_top hMK, Finset.sum_Ioc_succ_top hMK, ih, Grho_succ]
    ring

/-- Telescoping `Σ_{n∈(M,K]} (g(n+1) − g(n)) = g(K+1) − g(M+1)`. -/
theorem sum_Ioc_telescope' (g : ℕ → ℝ) {M K : ℕ} (hMK : M ≤ K) :
    ∑ n ∈ Ioc M K, (g (n + 1) - g n) = g (K + 1) - g (M + 1) := by
  have h := sum_Ioc_telescope (fun m => -g (m + 1)) (P := M) K hMK
  have hc : ∀ n ∈ Ioc M K, (fun m => -g (m + 1)) (n - 1) - (fun m => -g (m + 1)) n = g (n + 1) - g n := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    simp only
    rw [show n - 1 + 1 = n by omega]
    ring
  rw [Finset.sum_congr rfl hc] at h
  rw [h]; ring

/-- `P₃(v) = v³ + 3v² + 6v + 6`. -/
noncomputable def P3poly (v : ℝ) : ℝ := v ^ 3 + 3 * v ^ 2 + 6 * v + 6

theorem hasDerivAt_one_add_log {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t => 1 + Real.log t) t⁻¹ t :=
  (Real.hasDerivAt_log ht.ne').const_add 1

/-- `d/dt [−P₃(1+log t)/t] = (1+log t)³/t²`. -/
theorem hasDerivAt_PhiA {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => -P3poly (1 + Real.log t) / t) ((1 + Real.log t) ^ 3 / t ^ 2) t := by
  have hu := hasDerivAt_one_add_log ht
  have hP : HasDerivAt (fun t => P3poly (1 + Real.log t))
      ((3 * (1 + Real.log t) ^ 2 + 6 * (1 + Real.log t) + 6) * t⁻¹) t := by
    unfold P3poly
    have := (((hu.pow 3).add ((hu.pow 2).const_mul 3)).add (hu.const_mul 6)).add_const 6
    convert this using 1
    push_cast; ring
  have h := (hP.div (hasDerivAt_id t) ht.ne').neg
  convert h using 1
  · funext s; simp only [Pi.neg_apply, Pi.div_apply, id, neg_div]
  · simp only [id, Pi.neg_apply]
    unfold P3poly
    field_simp
    ring

theorem one_le_one_add_log {t : ℝ} (ht : 1 ≤ t) : 1 ≤ 1 + Real.log t := by
  have := Real.log_nonneg ht; linarith

theorem PhiA_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    -P3poly (1 + Real.log a) / a ≤ -P3poly (1 + Real.log b) / b := by
  have h := incr_le_of_deriv_le (F := fun t => -P3poly (1 + Real.log t) / t) (K := fun _ => (0 : ℝ))
    (F' := fun t => (1 + Real.log t) ^ 3 / t ^ 2) (K' := fun _ => 0) hab
    (fun t ht => hasDerivAt_PhiA (by linarith [ht.1])) (fun t _ => hasDerivAt_const t 0)
    (fun t ht => by
      have h1 := one_le_one_add_log (le_trans ha ht.1.le)
      have : 0 < t := by linarith [ht.1]
      positivity)
  simp only [sub_self] at h
  linarith

/-! ## Lemma A5(2) -/

/-- **Lemma A5(2)**: for `x ≥ 1` and every `K`, `Σ_{x<n≤K} ϱ(n)²/n² ≤ 2c_g P₃(1+log x)/x`. -/
theorem A5_2 {x : ℝ} (hx : 1 ≤ x) (K : ℕ) :
    ∑ n ∈ (Icc 1 K).filter (fun n : ℕ => x < (n : ℝ)), rho n ^ 2 / (n : ℝ) ^ 2 ≤
      2 * cg * P3poly (1 + Real.log x) / x := by
  set M := ⌊x⌋₊ with hM
  have hx0 : 0 < x := by linarith
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hx)
  have hxM : x < (M : ℝ) + 1 := Nat.lt_floor_add_one x
  have hcg := one_le_cg
  have hP3x : 0 ≤ P3poly (1 + Real.log x) := by
    have := one_le_one_add_log hx; unfold P3poly; positivity
  have hRHS0 : 0 ≤ 2 * cg * P3poly (1 + Real.log x) / x := by positivity
  have hset : (Icc 1 K).filter (fun n : ℕ => x < (n : ℝ)) = Ioc M K := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨(Nat.floor_lt hx0.le).2 h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h2⟩, (Nat.floor_lt hx0.le).1 h1⟩
  rw [hset]
  rcases le_or_gt K M with hKM | hKM
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; exact hRHS0
  have hMK : M ≤ K := hKM.le
  set f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2 with hf
  set Φ : ℝ → ℝ := fun t => -P3poly (1 + Real.log t) / t with hΦ
  have hsum_eq : ∑ n ∈ Ioc M K, rho n ^ 2 / (n : ℝ) ^ 2 = ∑ n ∈ Ioc M K, rho n ^ 2 * f n := by
    refine Finset.sum_congr rfl (fun n _ => ?_); simp only [hf]; ring
  rw [hsum_eq, abel_rho f M K hMK]
  -- each Abel term
  have hterm : ∀ n ∈ Ioc M K, Grho n * (f n - f (n + 1)) ≤ 2 * cg * (Φ ((n : ℝ) + 1) - Φ n) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hn1 : 1 ≤ n := by omega
    have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hv := one_le_one_add_log hnr
    set c := (1 + Real.log n) ^ 3 with hc
    have hc0 : 0 ≤ c := by positivity
    have hfd : 0 ≤ f n - f (n + 1) := by
      simp only [hf]; push_cast
      apply sub_nonneg.2
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h1 : Grho n * (f n - f (n + 1)) ≤ cg * n * c * (f n - f (n + 1)) :=
      mul_le_mul_of_nonneg_right (Grho_le hn1) hfd
    have h2 : (n : ℝ) * (f n - f (n + 1)) ≤ 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
      simp only [hf]; push_cast
      have hn0 : (0 : ℝ) < n := by linarith
      rw [show (n : ℝ) * (1 / (n : ℝ) ^ 2 - 1 / ((n : ℝ) + 1) ^ 2) = (2 * n + 1) / (n * ((n : ℝ) + 1) ^ 2) by
        field_simp; ring]
      rw [show 2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) = 2 / (n * ((n : ℝ) + 1)) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (n : ℝ)]
    have h3 : c * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤ Φ ((n : ℝ) + 1) - Φ n := by
      have h := incr_le_of_deriv_le (F := Φ) (K := fun t => -c / t) (F' := fun t => (1 + Real.log t) ^ 3 / t ^ 2)
        (K' := fun t => c / t ^ 2) (a := (n : ℝ)) (b := (n : ℝ) + 1) (by linarith)
        (fun t ht => hasDerivAt_PhiA (by linarith [ht.1]))
        (fun t ht => by
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have := (hasDerivAt_inv ht0).const_mul (-c)
          convert this using 1
          · funext s; simp [div_eq_mul_inv]
          · field_simp)
        (fun t ht => by
          have ht0 : 0 < t := by linarith [ht.1]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : 1 + Real.log n ≤ 1 + Real.log t := by
            have := Real.log_le_log (by linarith) ht.1.le; linarith
          exact pow_le_pow_left₀ (by linarith) this 3)
      have e : -c / ((n : ℝ) + 1) - -c / (n : ℝ) = c * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by ring
      linarith
    calc Grho n * (f n - f (n + 1)) ≤ cg * n * c * (f n - f (n + 1)) := h1
      _ = cg * c * ((n : ℝ) * (f n - f (n + 1))) := by ring
      _ ≤ cg * c * (2 * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * cg * (c * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) := by ring
      _ ≤ 2 * cg * (Φ ((n : ℝ) + 1) - Φ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hsum : ∑ n ∈ Ioc M K, Grho n * (f n - f (n + 1)) ≤ 2 * cg * (Φ ((K : ℝ) + 1) - Φ ((M : ℝ) + 1)) := by
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
    congr 1
    have := sum_Ioc_telescope' (fun n : ℕ => Φ n) hMK
    simp only [Nat.cast_add, Nat.cast_one] at this
    exact this
  -- boundary terms
  have hK1 : 1 ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hbd : Grho K * f (K + 1) ≤ 2 * cg * (-Φ ((K : ℝ) + 1)) := by
    have hvK := one_le_one_add_log hKr
    have hvK1 : 1 + Real.log K ≤ 1 + Real.log ((K : ℝ) + 1) := by
      have := Real.log_le_log (by linarith) (show (K : ℝ) ≤ K + 1 by linarith); linarith
    have hfK : f (K + 1) = 1 / ((K : ℝ) + 1) ^ 2 := by simp only [hf]; push_cast; ring
    rw [hfK]
    simp only [hΦ, neg_div, neg_neg]
    calc Grho K * (1 / ((K : ℝ) + 1) ^ 2) ≤ cg * K * (1 + Real.log K) ^ 3 * (1 / ((K : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_right (Grho_le hK1) (by positivity)
      _ ≤ cg * ((K : ℝ) + 1) * (1 + Real.log ((K : ℝ) + 1)) ^ 3 * (1 / ((K : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
            (pow_le_pow_left₀ (by linarith) hvK1 3) (by positivity) (by positivity)
      _ = cg * (1 + Real.log ((K : ℝ) + 1)) ^ 3 / ((K : ℝ) + 1) := by field_simp
      _ ≤ 2 * cg * (P3poly (1 + Real.log ((K : ℝ) + 1)) / ((K : ℝ) + 1)) := by
          rw [mul_div_assoc]
          have hv1 : 1 ≤ 1 + Real.log ((K : ℝ) + 1) := one_le_one_add_log (by linarith)
          have : (1 + Real.log ((K : ℝ) + 1)) ^ 3 ≤ 2 * P3poly (1 + Real.log ((K : ℝ) + 1)) := by
            unfold P3poly; nlinarith [pow_pos (show (0 : ℝ) < 1 + Real.log ((K : ℝ) + 1) by linarith) 2]
          have h0 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
          rw [show 2 * cg * (P3poly (1 + Real.log ((K : ℝ) + 1)) / ((K : ℝ) + 1)) =
            cg * (2 * P3poly (1 + Real.log ((K : ℝ) + 1)) / ((K : ℝ) + 1)) by ring]
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact div_le_div_of_nonneg_right this h0.le
  have hM0 : 0 ≤ Grho M * f (M + 1) := by
    simp only [hf]; exact mul_nonneg (Grho_nonneg M) (by positivity)
  have hmono : Φ x ≤ Φ ((M : ℝ) + 1) := PhiA_mono hx hxM.le
  have hfin : -Φ x = P3poly (1 + Real.log x) / x := by simp only [hΦ]; ring
  calc Grho K * f (K + 1) - Grho M * f (M + 1) + ∑ n ∈ Ioc M K, Grho n * (f n - f (n + 1))
      ≤ 2 * cg * (-Φ ((K : ℝ) + 1)) - 0 + 2 * cg * (Φ ((K : ℝ) + 1) - Φ ((M : ℝ) + 1)) := by linarith
    _ = 2 * cg * (-Φ ((M : ℝ) + 1)) := by ring
    _ ≤ 2 * cg * (-Φ x) := by apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    _ = 2 * cg * P3poly (1 + Real.log x) / x := by rw [hfin]; ring

/-- **Lemma A5(2)**, series form. -/
theorem A5_2_tsum {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun n : ℕ => if x < (n : ℝ) then rho n ^ 2 / (n : ℝ) ^ 2 else 0) ∧
    ∑' n : ℕ, (if x < (n : ℝ) then rho n ^ 2 / (n : ℝ) ^ 2 else 0) ≤ 2 * cg * P3poly (1 + Real.log x) / x := by
  have hnn : ∀ n : ℕ, 0 ≤ (if x < (n : ℝ) then rho n ^ 2 / (n : ℝ) ^ 2 else 0) :=
    fun n => by split_ifs <;> positivity
  have h0 : (if x < ((0 : ℕ) : ℝ) then rho 0 ^ 2 / ((0 : ℕ) : ℝ) ^ 2 else 0) = 0 := by
    rw [if_neg (by push_cast; linarith)]
  have hr : ∀ n, ∑ m ∈ range n, (if x < (m : ℝ) then rho m ^ 2 / (m : ℝ) ^ 2 else 0) ≤
      2 * cg * P3poly (1 + Real.log x) / x := by
    intro n
    refine le_trans (sum_range_le_Icc _ hnn h0 n) ?_
    rw [← Finset.sum_filter]
    exact A5_2 hx n
  exact ⟨summable_of_sum_range_le hnn hr, Real.tsum_le_of_sum_range_le hnn hr⟩

theorem A5_2_cert {x : ℝ} (hx : 1 ≤ x) :
    ∑' n : ℕ, (if x < (n : ℝ) then rho n ^ 2 / (n : ℝ) ^ 2 else 0) ≤
      2 * Cert.cgP 10000 * P3poly (1 + Real.log x) / x := by
  refine (A5_2_tsum hx).2.trans ?_
  have hP : 0 ≤ P3poly (1 + Real.log x) := by
    have := one_le_one_add_log hx; unfold P3poly; positivity
  have hx0 : 0 < x := by linarith
  apply div_le_div_of_nonneg_right _ hx0.le
  have := cg_le_cert
  nlinarith

/-! ## Lemma A5(3) -/

/-- Summation by parts with weight `1`: `Mφ(M+1) + Σ_{n≤M} n(φ(n) − φ(n+1)) = Σ_{n≤M} φ(n)`. -/
theorem sum_by_parts_one (φ : ℕ → ℝ) (M : ℕ) :
    (M : ℝ) * φ (M + 1) + ∑ n ∈ Ioc 0 M, (n : ℝ) * (φ n - φ (n + 1)) = ∑ n ∈ Ioc 0 M, φ n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), Finset.sum_Ioc_succ_top (by omega), ← ih]
    push_cast; ring

/-- `Ψ(t) = t(L² + 6L + 10)`, `L = log n₂ − log t`, has derivative `(2 + L)²`. -/
theorem hasDerivAt_PsiB (n2 : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => t * ((Real.log n2 - Real.log t) ^ 2 + 6 * (Real.log n2 - Real.log t) + 10))
      ((2 + (Real.log n2 - Real.log t)) ^ 2) t := by
  have hL : HasDerivAt (fun t => Real.log n2 - Real.log t) (-t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').const_sub _
  have hq := ((hL.pow 2).add (hL.const_mul 6)).add_const 10
  have h := (hasDerivAt_id t).mul hq
  convert h using 1
  · funext s; simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, id]
  · simp only [Pi.add_apply, Pi.pow_apply, id]
    field_simp
    ring

/-- **Lemma A5(3)**: for `n₂ ≥ 1`, `Σ_{n≤n₂} ϱ(n)²(2 + log(n₂/n))² ≤ 10 c_g n₂ (1 + log n₂)³`. -/
theorem A5_3 {n2 : ℝ} (hn2 : 1 ≤ n2) :
    ∑ n ∈ Icc 1 ⌊n2⌋₊, rho n ^ 2 * (2 + Real.log (n2 / n)) ^ 2 ≤ 10 * cg * n2 * (1 + Real.log n2) ^ 3 := by
  set N := ⌊n2⌋₊ with hN
  have hn20 : 0 < n2 := by linarith
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hn2)
  have hNn2 : (N : ℝ) ≤ n2 := Nat.floor_le hn20.le
  have hcg := one_le_cg
  set V := 1 + Real.log n2 with hV
  have hV1 : 1 ≤ V := one_le_one_add_log hn2
  set φ : ℕ → ℝ := fun n => (2 + Real.log (n2 / n)) ^ 2 with hφ
  set L : ℝ → ℝ := fun t => Real.log n2 - Real.log t with hLdef
  set Ψ : ℝ → ℝ := fun t => t * (L t ^ 2 + 6 * L t + 10) with hΨ
  have hφL : ∀ n : ℕ, 1 ≤ n → φ n = (2 + L n) ^ 2 := by
    intro n hn
    simp only [hφ, hLdef]
    rw [Real.log_div hn20.ne' (by positivity)]
  -- `2 + L(t) ≥ 0` for `0 < t ≤ N + 1`
  have hlog2 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
  have hpos2 : ∀ t : ℝ, 0 < t → t ≤ (N : ℝ) + 1 → 0 ≤ 2 + L t := by
    intro t ht htN
    simp only [hLdef]
    have : Real.log t ≤ Real.log (2 * n2) := Real.log_le_log ht (by linarith)
    rw [Real.log_mul (by norm_num) hn20.ne'] at this
    linarith
  have hφmono : ∀ n : ℕ, 1 ≤ n → n ≤ N → φ (n + 1) ≤ φ n := by
    intro n hn hnN
    rw [hφL n hn, hφL (n + 1) (by omega)]
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 : 0 ≤ 2 + L ((n + 1 : ℕ) : ℝ) := hpos2 _ (by positivity) (by push_cast; exact_mod_cast (by omega : n + 1 ≤ N + 1))
    have h2 : L ((n + 1 : ℕ) : ℝ) ≤ L n := by
      simp only [hLdef]
      have := Real.log_le_log hn' (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by push_cast; linarith)
      linarith
    exact pow_le_pow_left₀ h1 (by linarith) 2
  -- Abel summation with `M = 0`
  have hIcc : Icc 1 N = Ioc 0 N := by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsum_eq : ∑ n ∈ Icc 1 N, rho n ^ 2 * (2 + Real.log (n2 / n)) ^ 2 = ∑ n ∈ Ioc 0 N, rho n ^ 2 * φ n := by
    rw [hIcc]
  rw [hsum_eq, abel_rho φ 0 N (by omega)]
  have hG0 : Grho 0 = 0 := by simp [Grho]
  rw [hG0, zero_mul, sub_zero]
  have hφN : 0 ≤ φ (N + 1) := by simp only [hφ]; positivity
  have hGle : ∀ n : ℕ, 1 ≤ n → n ≤ N → Grho n ≤ cg * n * V ^ 3 := by
    intro n hn hnN
    refine (Grho_le hn).trans ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have : 1 + Real.log n ≤ V := by
      have := Real.log_le_log hn' (le_trans (by exact_mod_cast hnN) hNn2); simp only [hV]; linarith
    have h1 : 1 ≤ 1 + Real.log n := one_le_one_add_log (by exact_mod_cast hn)
    apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) this 3) (by positivity)
  have hstep1 : Grho N * φ (N + 1) + ∑ n ∈ Ioc 0 N, Grho n * (φ n - φ (n + 1)) ≤
      cg * V ^ 3 * ((N : ℝ) * φ (N + 1) + ∑ n ∈ Ioc 0 N, (n : ℝ) * (φ n - φ (n + 1))) := by
    rw [mul_add, Finset.mul_sum]
    apply add_le_add
    · have := mul_le_mul_of_nonneg_right (hGle N hN1 le_rfl) hφN
      linarith
    · apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hd : 0 ≤ φ n - φ (n + 1) := by linarith [hφmono n (by omega) hn.2]
      have := mul_le_mul_of_nonneg_right (hGle n (by omega) hn.2) hd
      linarith
  rw [sum_by_parts_one φ N] at hstep1
  -- `Σ_{n≤N} φ(n) ≤ Ψ(N) ≤ Ψ(n₂) = 10 n₂`
  have hderivΨ : ∀ t : ℝ, 0 < t → HasDerivAt Ψ ((2 + L t) ^ 2) t := fun t ht => hasDerivAt_PsiB n2 ht
  have hsumΨ : ∀ m : ℕ, 1 ≤ m → m ≤ N → ∑ n ∈ Ioc 0 m, φ n ≤ Ψ m := by
    intro m hm hmN
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Finset.Ioc_self, Nat.Ioc_succ_singleton, zero_add, Finset.sum_singleton]
      rw [hφL 1 le_rfl]
      simp only [hΨ, Nat.cast_one, one_mul]
      have hL1 : 0 ≤ L 1 := by simp only [hLdef, Real.log_one, sub_zero]; exact Real.log_nonneg hn2
      nlinarith
    | succ m hm ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have ih' := ih (by omega)
      have hinc : φ (m + 1) ≤ Ψ ((m + 1 : ℕ) : ℝ) - Ψ m := by
        have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        have h := incr_le_of_deriv_le (F := Ψ) (K := fun t => φ (m + 1) * t) (F' := fun t => (2 + L t) ^ 2)
          (K' := fun _ => φ (m + 1)) (a := (m : ℝ)) (b := ((m + 1 : ℕ) : ℝ)) (by push_cast; linarith)
          (fun t ht => hderivΨ t (by linarith [ht.1]))
          (fun t _ => by simpa using (hasDerivAt_id t).const_mul (φ (m + 1)))
          (fun t ht => by
            have ht0 : 0 < t := by linarith [ht.1]
            rw [hφL (m + 1) (by omega)]
            have h1 : 0 ≤ 2 + L ((m + 1 : ℕ) : ℝ) :=
              hpos2 _ (by positivity) (by push_cast; exact_mod_cast (by omega : m + 1 ≤ N + 1))
            have h2 : L ((m + 1 : ℕ) : ℝ) ≤ L t := by
              simp only [hLdef]
              have := Real.log_le_log ht0 ht.2.le
              linarith
            exact pow_le_pow_left₀ h1 (by linarith) 2)
        push_cast at h ⊢
        nlinarith
      push_cast at hinc ⊢
      linarith
  have hΨmono : Ψ N ≤ Ψ n2 := by
    have h := incr_le_of_deriv_le (F := Ψ) (K := fun _ => (0 : ℝ)) (F' := fun t => (2 + L t) ^ 2)
      (K' := fun _ => 0) hNn2 (fun t ht => hderivΨ t (by
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        linarith [ht.1])) (fun t _ => hasDerivAt_const t 0) (fun t _ => sq_nonneg _)
    simp only [sub_self] at h
    linarith
  have hΨn2 : Ψ n2 = 10 * n2 := by simp only [hΨ, hLdef, sub_self]; ring
  have hsumφ : ∑ n ∈ Ioc 0 N, φ n ≤ 10 * n2 := by
    rw [← hΨn2]; exact (hsumΨ N hN1 le_rfl).trans hΨmono
  calc Grho N * φ (N + 1) + ∑ n ∈ Ioc 0 N, Grho n * (φ n - φ (n + 1))
      ≤ cg * V ^ 3 * ∑ n ∈ Ioc 0 N, φ n := hstep1
    _ ≤ cg * V ^ 3 * (10 * n2) := mul_le_mul_of_nonneg_left hsumφ (by positivity)
    _ = 10 * cg * n2 * V ^ 3 := by ring

theorem A5_3_cert {n2 : ℝ} (hn2 : 1 ≤ n2) :
    ∑ n ∈ Icc 1 ⌊n2⌋₊, rho n ^ 2 * (2 + Real.log (n2 / n)) ^ 2 ≤
      10 * Cert.cgP 10000 * n2 * (1 + Real.log n2) ^ 3 := by
  refine (A5_3 hn2).trans ?_
  have h0 : 0 ≤ n2 * (1 + Real.log n2) ^ 3 := by
    have := Real.log_nonneg hn2; positivity
  have := cg_le_cert
  nlinarith

/-! ## Lemma A5(4) -/

/-- `G⁺(t) = c_g t (1+log t)³`. -/
noncomputable def Gplus (t : ℝ) : ℝ := cg * t * (1 + Real.log t) ^ 3

/-- `w(t) = t² e^{−2t/T}`. -/
noncomputable def wT (T t : ℝ) : ℝ := t ^ 2 * Real.exp ((-2 / T) * t)

/-- `Q(s) = −e^{−2s}(s⁵/2 + 5s⁴/4 + 5s³/2 + 15s²/4 + 15s/4 + 15/8)`. -/
noncomputable def Qf (s : ℝ) : ℝ :=
  -(Real.exp ((-2) * s) * (s ^ 5 / 2 + 5 * s ^ 4 / 4 + 5 * s ^ 3 / 2 + 15 * s ^ 2 / 4 + 15 * s / 4 + 15 / 8))

theorem hasDerivAt_Gplus {t : ℝ} (ht : 0 < t) :
    HasDerivAt Gplus (cg * ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2)) t := by
  have h := ((hasDerivAt_id t).const_mul cg).mul ((hasDerivAt_one_add_log ht).pow 3)
  unfold Gplus
  convert h using 1
  · funext s; simp only [Pi.mul_apply, Pi.pow_apply, id]
  · simp only [Pi.pow_apply, id]
    push_cast
    field_simp

theorem hasDerivAt_wT (T t : ℝ) :
    HasDerivAt (wT T) ((2 * t + (-2 / T) * t ^ 2) * Real.exp ((-2 / T) * t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have h2 : HasDerivAt (fun t => Real.exp ((-2 / T) * t)) (Real.exp ((-2 / T) * t) * (-2 / T)) t := by
    have := ((hasDerivAt_id t).const_mul (-2 / T)).exp
    simpa using this
  have h := h1.mul h2
  unfold wT
  convert h using 1
  ring

theorem hasDerivAt_Qf (s : ℝ) : HasDerivAt Qf (s ^ 5 * Real.exp ((-2) * s)) s := by
  have he : HasDerivAt (fun s => Real.exp ((-2) * s)) (Real.exp ((-2) * s) * (-2)) s := by
    have := ((hasDerivAt_id s).const_mul (-2)).exp
    simpa using this
  have hp : HasDerivAt (fun s : ℝ => s ^ 5 / 2 + 5 * s ^ 4 / 4 + 5 * s ^ 3 / 2 + 15 * s ^ 2 / 4 + 15 * s / 4 + 15 / 8)
      (5 * s ^ 4 / 2 + 5 * s ^ 3 + 15 * s ^ 2 / 2 + 15 * s / 2 + 15 / 4) s := by
    have h5 := (hasDerivAt_pow 5 s).div_const 2
    have h4 := ((hasDerivAt_pow 4 s).const_mul 5).div_const 4
    have h3 := ((hasDerivAt_pow 3 s).const_mul 5).div_const 2
    have h2 := ((hasDerivAt_pow 2 s).const_mul 15).div_const 4
    have h1 := ((hasDerivAt_id s).const_mul 15).div_const 4
    have := ((((h5.add h4).add h3).add h2).add h1).add_const (15 / 8)
    convert this using 1
    · funext x; simp only [Pi.add_apply, id]
    · push_cast; ring
  have h := (he.mul hp).neg
  unfold Qf
  convert h using 1
  ring

theorem Qf_zero : Qf 0 = -(15 / 8) := by unfold Qf; simp

theorem Qf_nonpos {s : ℝ} (hs : 0 ≤ s) : Qf s ≤ 0 := by
  unfold Qf
  have : 0 ≤ Real.exp ((-2) * s) * (s ^ 5 / 2 + 5 * s ^ 4 / 4 + 5 * s ^ 3 / 2 + 15 * s ^ 2 / 4 + 15 * s / 4 + 15 / 8) := by
    positivity
  linarith

theorem Qf_one_ge : -(15 / 8) ≤ Qf 1 := by
  have h := incr_le_of_deriv_le (F := Qf) (K := fun _ => (0 : ℝ)) (F' := fun s => s ^ 5 * Real.exp ((-2) * s))
    (K' := fun _ => 0) (a := 0) (b := 1) (by norm_num) (fun s _ => hasDerivAt_Qf s)
    (fun s _ => hasDerivAt_const s 0) (fun s hs => by have := hs.1; positivity)
  rw [Qf_zero] at h
  simp only [sub_self] at h
  linarith

theorem Gplus_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : Gplus a ≤ Gplus b := by
  have hcg := one_le_cg
  have h := incr_le_of_deriv_le (F := Gplus) (K := fun _ => (0 : ℝ))
    (F' := fun t => cg * ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2)) (K' := fun _ => 0) hab
    (fun t ht => hasDerivAt_Gplus (by linarith [ht.1])) (fun t _ => hasDerivAt_const t 0)
    (fun t ht => by
      have := one_le_one_add_log (le_trans ha ht.1.le)
      positivity)
  simp only [sub_self] at h
  linarith

theorem wT_le_wT_T {T t : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (htT : t ≤ T) : wT T t ≤ wT T T := by
  have h := incr_le_of_deriv_le (F := wT T) (K := fun _ => (0 : ℝ))
    (F' := fun t => (2 * t + (-2 / T) * t ^ 2) * Real.exp ((-2 / T) * t)) (K' := fun _ => 0) htT
    (fun s _ => hasDerivAt_wT T s) (fun s _ => hasDerivAt_const s 0)
    (fun s hs => by
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have : 0 ≤ 2 * s + (-2 / T) * s ^ 2 := by
        have : (-2 / T) * s ^ 2 = -(2 * s) * (s / T) := by field_simp
        rw [this]
        have hsT : s / T ≤ 1 := by rw [div_le_one hT]; linarith [hs.2]
        nlinarith
      positivity)
  simp only [sub_self] at h
  linarith

theorem deriv_wT_nonpos {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    (2 * t + (-2 / T) * t ^ 2) * Real.exp ((-2 / T) * t) ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
  have : (-2 / T) * t ^ 2 = -(2 * t) * (t / T) := by field_simp
  rw [this]
  have htT : 1 ≤ t / T := by rw [le_div_iff₀ hT]; linarith
  have : 0 ≤ 2 * t := by linarith
  nlinarith

theorem wT_anti {T a b : ℝ} (hT : 0 < T) (ha : T ≤ a) (hab : a ≤ b) : wT T b ≤ wT T a := by
  have h := incr_le_of_deriv_le (F := fun _ => (0 : ℝ)) (K := wT T) (F' := fun _ => 0)
    (K' := fun t => (2 * t + (-2 / T) * t ^ 2) * Real.exp ((-2 / T) * t)) hab
    (fun s _ => hasDerivAt_const s 0) (fun s _ => hasDerivAt_wT T s)
    (fun s hs => deriv_wT_nonpos hT (by linarith [hs.1]))
  simp only [sub_self] at h
  linarith

/-- The paper's key bound: for `t ≥ T ≥ 1`, `(G⁺)′(t) w(t) ≤ c_g T² ℓ²(ℓ+3) (t/T)⁵ e^{−2t/T}`. -/
theorem key_bound {T t : ℝ} (hT : 1 ≤ T) (ht : T ≤ t) :
    cg * ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) * wT T t ≤
      cg * T ^ 2 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3) * (t / T) ^ 5 * Real.exp ((-2) * (t / T)) := by
  have hT0 : 0 < T := by linarith
  have hcg := one_le_cg
  set s := t / T with hs
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ hT0]; linarith
  have hts : t = T * s := by rw [hs]; field_simp
  set ℓ := 1 + Real.log T with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_one_add_log hT
  have hv : 1 + Real.log t = ℓ + Real.log s := by
    rw [hts, Real.log_mul hT0.ne' (by linarith)]; ring
  have hlogs : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hv1 : 1 + Real.log t ≤ ℓ * s := by rw [hv]; nlinarith
  have hv0 : 1 ≤ 1 + Real.log t := one_le_one_add_log (by linarith)
  have hv3 : 1 + Real.log t + 3 ≤ (ℓ + 3) * s := by rw [hv]; nlinarith
  have hpoly : (1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2 ≤ ℓ ^ 2 * (ℓ + 3) * s ^ 3 := by
    have e : (1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2 = (1 + Real.log t) ^ 2 * (1 + Real.log t + 3) := by ring
    rw [e]
    have h2 : (1 + Real.log t) ^ 2 ≤ (ℓ * s) ^ 2 := pow_le_pow_left₀ (by linarith) hv1 2
    calc (1 + Real.log t) ^ 2 * (1 + Real.log t + 3) ≤ (ℓ * s) ^ 2 * ((ℓ + 3) * s) :=
          mul_le_mul h2 hv3 (by linarith) (by positivity)
      _ = ℓ ^ 2 * (ℓ + 3) * s ^ 3 := by ring
  have hw : wT T t = T ^ 2 * s ^ 2 * Real.exp ((-2) * s) := by
    unfold wT
    rw [hts]
    congr 1
    · ring
    · congr 1; field_simp
  rw [hw]
  have hE : 0 ≤ T ^ 2 * s ^ 2 * Real.exp ((-2) * s) := by positivity
  calc cg * ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) * (T ^ 2 * s ^ 2 * Real.exp ((-2) * s))
      ≤ cg * (ℓ ^ 2 * (ℓ + 3) * s ^ 3) * (T ^ 2 * s ^ 2 * Real.exp ((-2) * s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by linarith)) hE
    _ = cg * T ^ 2 * ℓ ^ 2 * (ℓ + 3) * s ^ 5 * Real.exp ((-2) * s) := by ring

/-- The increments of `Ψ = −G⁺w + c_gT³ℓ²(ℓ+3)Q(t/T)` dominate `G⁺(a)(w(a') − w(b))` on `[a', b] ⊆ [T, ∞)`. -/
theorem psi_incr {T a' b g : ℝ} (hT : 1 ≤ T) (ha' : T ≤ a') (hab : a' ≤ b) (hg : g ≤ Gplus a') :
    g * (wT T a' - wT T b) ≤
      (-Gplus b * wT T b + cg * T ^ 3 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3) * Qf (b / T)) -
      (-Gplus a' * wT T a' + cg * T ^ 3 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3) * Qf (a' / T)) := by
  have hT0 : 0 < T := by linarith
  set C := cg * T ^ 3 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3) with hC
  set w' : ℝ → ℝ := fun t => (2 * t + (-2 / T) * t ^ 2) * Real.exp ((-2 / T) * t) with hw'
  set G' : ℝ → ℝ := fun t => cg * ((1 + Real.log t) ^ 3 + 3 * (1 + Real.log t) ^ 2) with hG'
  have hderΨ : ∀ t ∈ Set.Icc a' b, HasDerivAt
      (fun t => -Gplus t * wT T t + C * Qf (t / T))
      (-(G' t * wT T t + Gplus t * w' t) + C * ((t / T) ^ 5 * Real.exp ((-2) * (t / T)) * (1 / T))) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hq : HasDerivAt (fun t => Qf (t / T)) ((t / T) ^ 5 * Real.exp ((-2) * (t / T)) * (1 / T)) t := by
      have := (hasDerivAt_Qf (t / T)).comp t ((hasDerivAt_id t).div_const T)
      simpa [Function.comp_def] using this
    have := (((hasDerivAt_Gplus ht0).mul (hasDerivAt_wT T t)).neg).add (hq.const_mul C)
    convert this using 1
    · funext x; simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply, neg_mul]
  have hderK : ∀ t ∈ Set.Icc a' b, HasDerivAt (fun t => -g * wT T t) (-g * w' t) t := by
    intro t _
    exact (hasDerivAt_wT T t).const_mul (-g)
  have hle : ∀ t ∈ Set.Ioo a' b, -g * w' t ≤
      -(G' t * wT T t + Gplus t * w' t) + C * ((t / T) ^ 5 * Real.exp ((-2) * (t / T)) * (1 / T)) := by
    intro t ht
    have htT : T ≤ t := by linarith [ht.1]
    have hw'0 : w' t ≤ 0 := deriv_wT_nonpos hT0 htT
    have hGt : g ≤ Gplus t := hg.trans (Gplus_mono (by linarith) ht.1.le)
    have hkey := key_bound hT htT
    have hCT : C * ((t / T) ^ 5 * Real.exp ((-2) * (t / T)) * (1 / T)) =
        cg * T ^ 2 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3) * (t / T) ^ 5 * Real.exp ((-2) * (t / T)) := by
      rw [hC]; field_simp
    rw [hCT]
    have h1 : -g * w' t ≤ -(Gplus t * w' t) := by nlinarith
    simp only [hG'] at hkey ⊢
    linarith
  have h := incr_le_of_deriv_le hab hderΨ hderK hle
  have e : (-g * wT T b) - (-g * wT T a') = g * (wT T a' - wT T b) := by ring
  linarith

/-- **Lemma A5(4)**: for `T ≥ 1`, `ℓ = 1 + log T` and every `K`,
`Σ_{1≤n≤K} ϱ(n)² n² e^{−2n/T} ≤ c_g T³ [e^{−2}ℓ³ + (15/8)ℓ²(ℓ+3)]`. -/
theorem A5_4 {T : ℝ} (hT : 1 ≤ T) (K : ℕ) :
    ∑ n ∈ Icc 1 K, rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / T) ≤
      cg * T ^ 3 * (Real.exp (-2) * (1 + Real.log T) ^ 3 +
        15 / 8 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3)) := by
  have hT0 : 0 < T := by linarith
  have hcg := one_le_cg
  set ℓ := 1 + Real.log T with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_one_add_log hT
  set C := cg * T ^ 3 * ℓ ^ 2 * (ℓ + 3) with hC
  have hC0 : 0 ≤ C := by positivity
  set M := ⌊T⌋₊ with hM
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hT)
  have hMT : (M : ℝ) ≤ T := Nat.floor_le hT0.le
  have hTM : T < (M : ℝ) + 1 := Nat.lt_floor_add_one T
  set w : ℕ → ℝ := fun n => wT T n with hw
  have hsum_eq : ∀ s : Finset ℕ, ∑ n ∈ s, rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / T) =
      ∑ n ∈ s, rho n ^ 2 * w n := by
    intro s
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hw, wT]
    rw [show (-2 / T) * (n : ℝ) = -2 * n / T by ring]
    ring
  have hIcc : ∀ m, Icc 1 m = Ioc 0 m := fun m => by ext n; simp [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hGT : Gplus T * wT T T = cg * T ^ 3 * (Real.exp (-2) * ℓ ^ 3) := by
    unfold Gplus wT
    rw [show (-2 / T) * T = -2 by field_simp]
    ring
  have hGM : Grho M ≤ Gplus T := (Grho_le hM1).trans (Gplus_mono (by exact_mod_cast hM1) hMT)
  -- first part: `n ≤ min(K, M)`
  have hfirst : ∀ m, m ≤ M → ∑ n ∈ Ioc 0 m, rho n ^ 2 * w n ≤ wT T T * Grho m := by
    intro m hm
    unfold Grho
    rw [hIcc m, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hnT : (n : ℝ) ≤ T := le_trans (by exact_mod_cast (hn.2.trans hm)) hMT
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (wT_le_wT_T hT0 (Nat.cast_nonneg n) hnT) (sq_nonneg _)
  have hQ1 := Qf_one_ge
  have hbound0 : Gplus T * wT T T - C * Qf 1 ≤
      cg * T ^ 3 * (Real.exp (-2) * ℓ ^ 3 + 15 / 8 * ℓ ^ 2 * (ℓ + 3)) := by
    rw [hGT]
    have : -C * Qf 1 ≤ C * (15 / 8) := by nlinarith
    rw [hC] at this
    nlinarith
  rw [hsum_eq, hIcc K]
  rcases le_or_gt K M with hKM | hKM
  · -- only the first part
    refine (hfirst K hKM).trans ?_
    have h1 : wT T T * Grho K ≤ wT T T * Gplus T :=
      mul_le_mul_of_nonneg_left ((Grho_mono hKM).trans hGM) (by unfold wT; positivity)
    have hQ0 : -C * Qf 1 ≥ 0 := by have := Qf_nonpos (show (0 : ℝ) ≤ 1 by norm_num); nlinarith
    linarith [mul_comm (wT T T) (Gplus T)]
  -- both parts
  have hsplit : ∑ n ∈ Ioc 0 K, rho n ^ 2 * w n = ∑ n ∈ Ioc 0 M, rho n ^ 2 * w n + ∑ n ∈ Ioc M K, rho n ^ 2 * w n := by
    rw [← Finset.sum_union (Finset.disjoint_left.2 (fun n h1 h2 => by
      rw [Finset.mem_Ioc] at h1 h2; omega))]
    congr 1
    ext n; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  rw [hsplit, abel_rho w M K hKM.le]
  set Ψ : ℝ → ℝ := fun t => -Gplus t * wT T t + C * Qf (t / T) with hΨ
  have hterm : ∀ n ∈ Ioc M K, Grho n * (w n - w (n + 1)) ≤ Ψ ((n : ℝ) + 1) - Ψ n := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hnT : T ≤ (n : ℝ) := by
      have : (M : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
      linarith
    have hn1 : 1 ≤ n := by omega
    have h := psi_incr hT hnT (show (n : ℝ) ≤ n + 1 by linarith) (Grho_le hn1)
    simp only [hw]
    push_cast
    simpa [hΨ, hC, hℓ] using h
  have hsum : ∑ n ∈ Ioc M K, Grho n * (w n - w (n + 1)) ≤ Ψ ((K : ℝ) + 1) - Ψ ((M : ℝ) + 1) := by
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    have := sum_Ioc_telescope' (fun n : ℕ => Ψ n) hKM.le
    simp only [Nat.cast_add, Nat.cast_one] at this
    exact this
  have hK1 : 1 ≤ K := by omega
  -- boundary at `K + 1`
  have hbK : Grho K * w (K + 1) + Ψ ((K : ℝ) + 1) ≤ 0 := by
    simp only [hw, hΨ]
    push_cast
    have hwK : 0 ≤ wT T ((K : ℝ) + 1) := by unfold wT; positivity
    have hG1 : Grho K ≤ Gplus ((K : ℝ) + 1) :=
      (Grho_le hK1).trans (Gplus_mono (by exact_mod_cast hK1) (by linarith))
    have hQ : Qf (((K : ℝ) + 1) / T) ≤ 0 := Qf_nonpos (by positivity)
    have := mul_le_mul_of_nonneg_right hG1 hwK
    nlinarith
  -- the interval `[T, M+1]`
  have hTM1 := psi_incr hT le_rfl hTM.le (le_refl (Gplus T))
  have hΨT : Ψ T = -Gplus T * wT T T + C * Qf 1 := by simp only [hΨ, div_self hT0.ne']
  have hwM : wT T ((M : ℝ) + 1) ≤ wT T T := wT_anti hT0 le_rfl hTM.le
  have hfirstM := hfirst M le_rfl
  have hGM0 := Grho_nonneg M
  have hwMn : w (M + 1) = wT T ((M : ℝ) + 1) := by simp only [hw]; push_cast; ring
  rw [hwMn] at *
  simp only [hΨ, hC, hℓ] at hTM1 hΨT hsum hbK
  have hfin : Grho M * (wT T T - wT T ((M : ℝ) + 1)) ≤ Gplus T * (wT T T - wT T ((M : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right hGM (by linarith)
  simp only [hC, hℓ] at hbound0
  nlinarith

theorem A5_4_tsum {T : ℝ} (hT : 1 ≤ T) :
    Summable (fun n : ℕ => rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / T)) ∧
    ∑' n : ℕ, rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / T) ≤
      cg * T ^ 3 * (Real.exp (-2) * (1 + Real.log T) ^ 3 +
        15 / 8 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3)) := by
  have hnn : ∀ n : ℕ, 0 ≤ rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / T) := fun n => by positivity
  have h0 : rho 0 ^ 2 * ((0 : ℕ) : ℝ) ^ 2 * Real.exp (-2 * ((0 : ℕ) : ℝ) / T) = 0 := by simp
  have hr : ∀ n, ∑ m ∈ range n, rho m ^ 2 * (m : ℝ) ^ 2 * Real.exp (-2 * m / T) ≤
      cg * T ^ 3 * (Real.exp (-2) * (1 + Real.log T) ^ 3 +
        15 / 8 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3)) := fun n =>
    le_trans (sum_range_le_Icc _ hnn h0 n) (A5_4 hT n)
  exact ⟨summable_of_sum_range_le hnn hr, Real.tsum_le_of_sum_range_le hnn hr⟩

theorem A5_4_cert {T : ℝ} (hT : 1 ≤ T) :
    ∑' n : ℕ, rho n ^ 2 * (n : ℝ) ^ 2 * Real.exp (-2 * n / T) ≤
      Cert.cgP 10000 * T ^ 3 * (Real.exp (-2) * (1 + Real.log T) ^ 3 +
        15 / 8 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3)) := by
  refine (A5_4_tsum hT).2.trans ?_
  have hℓ := Real.log_nonneg hT
  have h0 : 0 ≤ T ^ 3 * (Real.exp (-2) * (1 + Real.log T) ^ 3 +
      15 / 8 * (1 + Real.log T) ^ 2 * (1 + Real.log T + 3)) := by positivity
  have := cg_le_cert
  nlinarith

end Goldbach.Elementary
