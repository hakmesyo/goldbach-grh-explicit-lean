/-
Faz 5 M5c. Paper §5, Lemma 5.2 (`lem:P3b`, "Imprimitive characters and Gauss sums") and the character identity of
Lemma 5.1 (`lem:P3a`). Paper notation (§2): `τ(χ) = ∑_{b mod q} χ(b) e(b/q)`, `e(x) = exp(2πix)`; here
`tau χ = gaussSum χ ZMod.stdAddChar` (`ZMod.stdAddChar (b : ZMod q) = exp(2πi b/q)`, bridge `tau_eq_sum_range`).
`χ̄` is `χ⁻¹` (`MulChar.star_eq_inv`: for complex characters the inverse is the complex conjugate).

* (3) `norm_tau_of_isPrimitive`: `|τ(χ*)| = √q*` for χ* primitive mod q*. Route: the pin's
  `IsPrimitive.fourierTransform_eq_inv_mul_gaussSum` (`𝓕χ = τ(χ)·χ⁻¹(−·)`) applied twice with the DFT inversion
  formula `ZMod.dft_dft` gives `τ(χ)τ(χ⁻¹) = χ(−1)q`; `conj τ(χ) = χ(−1)τ(χ⁻¹)` (`star_gaussSum_eq`,
  `gaussSum_mulShift_of_isPrimitive`). (The paper sums `|𝓕χ|²` (Parseval); the inversion formula is used instead,
  same content.)
* (4) `norm_tau_inv`: `|τ(χ̄)| = |τ(χ)|` for every χ (`isPrimitive_inv`, ZerosStrip.lean, M1: χ̄ primitive).
* (2) `tau_changeLevel`: if `ψ` is primitive mod `m` and `m ∣ n`, the character mod `n` induced by `ψ` has
  `τ = μ(n/m) ψ(n/m) τ(ψ)`; `tau_eq_primitive` is the paper's form `τ(χ) = μ(q/q*) χ*(q/q*) τ(χ*)` with
  `χ* = χ.primitiveCharacter`, `q* = χ.conductor`. Proof as in the paper (Möbius over `d ∣ (b,q)`, then the inner sums
  `S(M) = ∑_{c<M} ψ(c)e(c/M)` vanish unless `M = m`).
* (3) consequences `norm_tau_le_sqrt_conductor`, `norm_tau_le_sqrt`, `gq_le_sqrt` (`g(q) ≤ √q`).
* (5) `∑_χ |τ(χ)|² = φ(q)²`: not proved in this file; it is `sum_norm_tau_sq` in `GaussOrth.lean` (M5d).
* P3a: `sum_inv_mul_tau`: for `(m,q) = 1`, `∑_χ χ̄(m)τ(χ) = φ(q)e(m/q)`; `tau_one`: `τ(χ₀) = μ(q)`.
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Goldbach.Analytic.ZeroSums

open Complex ZMod DirichletCharacter Finset

namespace Goldbach.Analytic

noncomputable section

/-- `τ(χ) = ∑_{b mod q} χ(b) e(b/q)` (paper §2). -/
def tau {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ := gaussSum χ ZMod.stdAddChar

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
lemma chi_neg_one_sq (χ : DirichletCharacter ℂ N) : χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

/-- `τ(χ) τ(χ⁻¹) = χ(−1) q` for χ primitive mod `q` (DFT inversion). -/
theorem tau_mul_tau_inv {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    tau χ * tau χ⁻¹ = χ (-1) * N := by
  have hF : 𝓕 (χ : ZMod N → ℂ) = fun k => tau χ * χ⁻¹ (-k) := by
    funext k; rw [hχ.fourierTransform_eq_inv_mul_gaussSum, mul_comm]; rfl
  have hF' : 𝓕 ((χ⁻¹ : DirichletCharacter ℂ N) : ZMod N → ℂ) = fun k => tau χ⁻¹ * χ (-k) := by
    funext k; rw [(isPrimitive_inv hχ).fourierTransform_eq_inv_mul_gaussSum, inv_inv, mul_comm]; rfl
  have h2 := congr_fun (dft_dft (χ : ZMod N → ℂ)) 1
  rw [hF, dft_const_mul (tau χ) (fun k => χ⁻¹ (-k))] at h2
  have h3 : 𝓕 (fun k => ((χ⁻¹ : DirichletCharacter ℂ N) : ZMod N → ℂ) (-k)) 1 = tau χ⁻¹ * χ 1 := by
    rw [dft_comp_neg, hF']; simp only [neg_neg]
  simp only at h2
  rw [h3, map_one, mul_one, smul_eq_mul] at h2
  rw [h2, mul_comm]

/-- `conj τ(χ) = χ(−1) τ(χ⁻¹)` for χ primitive. -/
theorem conj_tau_of_isPrimitive {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    (starRingEnd ℂ) (tau χ) = χ (-1) * tau χ⁻¹ := by
  have h1 : (starRingEnd ℂ) (tau χ) = gaussSum χ⁻¹ (ZMod.stdAddChar)⁻¹ := star_gaussSum_eq _ _
  rw [h1, AddChar.inv_mulShift, gaussSum_mulShift_of_isPrimitive _ (isPrimitive_inv hχ), inv_inv]
  rfl

/-- `τ(χ) · conj τ(χ) = q` for χ primitive mod `q`. -/
theorem tau_mul_conj_of_isPrimitive {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    tau χ * (starRingEnd ℂ) (tau χ) = N := by
  rw [conj_tau_of_isPrimitive hχ, mul_left_comm, tau_mul_tau_inv hχ, ← mul_assoc, chi_neg_one_sq,
    one_mul]

/-- **P3b(3), first part**: `|τ(χ*)| = √q*` for χ* primitive mod `q*` (any `q* ≥ 1`). -/
theorem norm_tau_of_isPrimitive {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖tau χ‖ = √(N : ℝ) := by
  have h := tau_mul_conj_of_isPrimitive hχ
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  have h' : ‖tau χ‖ ^ 2 = (N : ℝ) := by exact_mod_cast h
  rw [← h', Real.sqrt_sq (norm_nonneg _)]

/-- **P3b(4)**: `|τ(χ̄)| = |τ(χ)|` for every character (no primitivity). -/
theorem norm_tau_inv (χ : DirichletCharacter ℂ N) : ‖tau χ⁻¹‖ = ‖tau χ‖ := by
  have h1 : (starRingEnd ℂ) (tau χ) = gaussSum χ⁻¹ (ZMod.stdAddChar)⁻¹ := star_gaussSum_eq _ _
  have h2 : gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift ((-1 : (ZMod N)ˣ) : ZMod N)) =
      χ⁻¹⁻¹ ((-1 : (ZMod N)ˣ) : ZMod N) * gaussSum χ⁻¹ ZMod.stdAddChar :=
    gaussSum_mulShift_eq _ _ (-1)
  rw [AddChar.inv_mulShift] at h1
  rw [Units.val_neg, Units.val_one] at h2
  rw [h2, inv_inv] at h1
  have hn : ‖χ (-1)‖ = 1 := by
    have := congrArg norm (chi_neg_one_sq χ)
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (χ (-1))]
  have := congrArg norm h1
  rw [Complex.norm_conj, norm_mul, hn, one_mul] at this
  exact this.symm


/-! ## Bridge: sums over `ZMod q` as sums over `0 ≤ b < q`; `e(b/q)` -/

/-- `e(b/M) = exp(2πi b/M)` (paper §2). -/
def eM (M b : ℕ) : ℂ := cexp (2 * Real.pi * I * (b : ℂ) / (M : ℂ))

lemma stdAddChar_natCast (b : ℕ) : (ZMod.stdAddChar ((b : ZMod N)) : ℂ) = eM N b := by
  have := ZMod.stdAddChar_coe (N := N) (b : ℤ)
  simpa [eM] using this

lemma sum_zmod_eq_sum_range (F : ZMod N → ℂ) : ∑ x : ZMod N, F x = ∑ b ∈ range N, F b := by
  refine Finset.sum_bij' (fun x _ => x.val) (fun b _ => (b : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; simp [ZMod.val_lt]
  · intro b _; simp
  · intro x _; simp
  · intro b hb; simp only [mem_range] at hb; exact ZMod.val_cast_of_lt hb
  · intro x _; simp

/-- `τ(χ) = ∑_{0 ≤ b < q} χ(b) e(b/q)` (paper §2, literally). -/
theorem tau_eq_sum_range (χ : DirichletCharacter ℂ N) :
    tau χ = ∑ b ∈ range N, χ (b : ZMod N) * eM N b := by
  unfold tau gaussSum
  rw [sum_zmod_eq_sum_range (fun x => χ x * (ZMod.stdAddChar x : ℂ))]
  simp only [stdAddChar_natCast]

/-! ## P3b(2): imprimitive characters -/

/-- Values of the induced character on natural numbers. -/
lemma changeLevel_natCast {m n : ℕ} [NeZero n] (hm : m ∣ n) (ψ : DirichletCharacter ℂ m) (b : ℕ) :
    changeLevel hm ψ (b : ZMod n) = if b.Coprime n then ψ (b : ZMod m) else 0 := by
  split_ifs with h
  · have := changeLevel_eq_cast_of_dvd' ψ hm (a := (b : ℤ)) (Nat.isCoprime_iff_coprime.2 h)
    simpa using this
  · apply MulChar.map_nonunit; rwa [ZMod.isUnit_iff_coprime]

/-- `1_{(b,n)=1} = ∑_{d ∣ n, d ∣ b} μ(d)`. -/
lemma coprime_indicator (b n : ℕ) (hn : n ≠ 0) :
    (if b.Coprime n then (1 : ℂ) else 0) =
      ∑ d ∈ n.divisors, if d ∣ b then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
  have hg : Nat.gcd b n ≠ 0 := Nat.gcd_ne_zero_right hn
  have hfil : n.divisors.filter (· ∣ b) = (Nat.gcd b n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨h2, h1⟩, hg⟩
    · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨⟨h2, hn⟩, h1⟩
  rw [← Finset.sum_filter, hfil]
  have h := congrArg (fun f : ArithmeticFunction ℤ => ((f (Nat.gcd b n) : ℤ) : ℂ))
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  push_cast at h
  rw [h]

/-- `∑_{b < m k} F(b) = ∑_{j < k} ∑_{r < m} F(m j + r)`. -/
lemma sum_range_mul (m k : ℕ) (F : ℕ → ℂ) :
    ∑ b ∈ range (m * k), F b = ∑ j ∈ range k, ∑ r ∈ range m, F (m * j + r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- `S(M) = ∑_{c < M} ψ(c) e(c/M)` (paper proof of P3b(2)). -/
def Ssum {m : ℕ} (ψ : DirichletCharacter ℂ m) (M : ℕ) : ℂ := ∑ c ∈ range M, ψ (c : ZMod m) * eM M c

lemma eM_mul_add {m k : ℕ} (hm : m ≠ 0) (hk : k ≠ 0) (j r : ℕ) :
    eM (m * k) (m * j + r) = eM k j * eM (m * k) r := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp

lemma sum_eM_eq_zero {k : ℕ} (hk : 1 < k) : ∑ j ∈ range k, eM k j = 0 := by
  have hζ := Complex.isPrimitiveRoot_exp k (by omega)
  have h : ∀ j : ℕ, eM k j = cexp (2 * Real.pi * I / k) ^ j := by
    intro j; unfold eM; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp only [h]
  exact hζ.geom_sum_eq_zero hk

/-- For ψ mod `m` and `k ≥ 1`: `S(mk) = τ(ψ)` if `k = 1`, else `0`. -/
theorem Ssum_eq {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) {k : ℕ} (hk : 0 < k) :
    Ssum ψ (m * k) = if k = 1 then tau ψ else 0 := by
  have hm : m ≠ 0 := NeZero.ne m
  unfold Ssum
  rw [sum_range_mul]
  have hper : ∀ j r : ℕ, ψ ((m * j + r : ℕ) : ZMod m) = ψ (r : ZMod m) := by
    intro j r; push_cast; simp
  simp only [hper, eM_mul_add hm (by omega : k ≠ 0)]
  have hsplit : ∀ j ∈ range k, ∑ r ∈ range m, ψ (r : ZMod m) * (eM k j * eM (m * k) r) =
      eM k j * ∑ r ∈ range m, ψ (r : ZMod m) * eM (m * k) r := by
    intro j _; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_); ring
  rw [Finset.sum_congr rfl hsplit, ← Finset.sum_mul]
  split_ifs with h1
  · subst h1
    simp [eM, tau_eq_sum_range]
  · rw [sum_eM_eq_zero (by omega), zero_mul]

/-- **P3b(2)**: if ψ is primitive mod `m` and `m ∣ n`, the character mod `n` induced by ψ has
`τ = μ(n/m) ψ(n/m) τ(ψ)`. -/
theorem tau_changeLevel {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ∣ n) {ψ : DirichletCharacter ℂ m}
    (_hψ : ψ.IsPrimitive) :
    tau (changeLevel hmn ψ) =
      ((ArithmeticFunction.moebius (n / m) : ℤ) : ℂ) * ψ ((n / m : ℕ) : ZMod m) * tau ψ := by
  have hn : n ≠ 0 := NeZero.ne n
  have hm : m ≠ 0 := NeZero.ne m
  -- Möbius expansion of the coprimality condition
  have h1 : tau (changeLevel hmn ψ) = ∑ d ∈ n.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ b ∈ range n, (if d ∣ b then ψ (b : ZMod m) * eM n b else 0) := by
    rw [tau_eq_sum_range]
    have : ∀ b ∈ range n, changeLevel hmn ψ (b : ZMod n) * eM n b = ∑ d ∈ n.divisors,
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if d ∣ b then ψ (b : ZMod m) * eM n b else 0) := by
      intro b _
      rw [changeLevel_natCast]
      have hc := coprime_indicator b n hn
      calc (if b.Coprime n then ψ (b : ZMod m) else 0) * eM n b
          = (if b.Coprime n then (1 : ℂ) else 0) * (ψ (b : ZMod m) * eM n b) := by
            split_ifs <;> ring
        _ = _ := by
            rw [hc, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum]
  -- inner sums
  have h2 : ∀ d ∈ n.divisors, ∑ b ∈ range n, (if d ∣ b then ψ (b : ZMod m) * eM n b else 0) =
      ψ (d : ZMod m) * Ssum ψ (n / d) := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    obtain ⟨M, hM⟩ := hdn
    have hM0 : M ≠ 0 := fun h => by subst h; simp at hM; exact hn hM
    have hnd : n / d = M := by rw [hM, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd0)]
    rw [hnd, hM, sum_range_mul, Ssum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have hr : ∀ r ∈ range d, (if d ∣ d * c + r then ψ ((d * c + r : ℕ) : ZMod m) * eM (d * M) (d * c + r)
        else 0) = if r = 0 then ψ ((d * c : ℕ) : ZMod m) * eM (d * M) (d * c) else 0 := by
      intro r hr
      simp only [mem_range] at hr
      have : d ∣ d * c + r ↔ r = 0 := by
        rw [Nat.dvd_add_right (dvd_mul_right d c)]
        exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hr, fun h => h ▸ dvd_zero d⟩
      by_cases h0 : r = 0
      · subst h0; simp
      · rw [if_neg (fun h => h0 (this.1 h)), if_neg h0]
    rw [Finset.sum_congr rfl hr, Finset.sum_ite_eq' (range d) 0, if_pos (by simp; omega)]
    have he : eM (d * M) (d * c) = eM M c := by
      unfold eM; congr 1
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
      push_cast; field_simp
    rw [he, Nat.cast_mul, map_mul]; ring
  -- each divisor term
  have h3 : ∀ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (ψ (d : ZMod m) * Ssum ψ (n / d)) =
      if d = n / m then ((ArithmeticFunction.moebius (n / m) : ℤ) : ℂ) * ψ ((n / m : ℕ) : ZMod m) * tau ψ
      else 0 := by
    intro d hd
    have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    by_cases hψd : ψ (d : ZMod m) = 0
    · rw [hψd]; split_ifs with h
      · subst h; rw [hψd]; ring
      · ring
    · have hu : IsUnit (d : ZMod m) := by
        by_contra h; exact hψd (MulChar.map_nonunit _ h)
      have hcop : d.Coprime m := (ZMod.isUnit_iff_coprime d m).1 hu
      have hmd : m * d ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop.symm hmn hdn
      have hm_nd : m ∣ n / d := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm] at hmd)
      obtain ⟨k, hk⟩ := hm_nd
      have hnd : n = d * (m * k) := by rw [← hk, Nat.mul_div_cancel' hdn]
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hnd; exact absurd hnd hn
        · exact h
      rw [hk, Ssum_eq ψ hk0]
      have hiff : k = 1 ↔ d = n / m := by
        have hnm : n / m = d * k := by
          rw [hnd, show d * (m * k) = m * (d * k) by ring, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm)]
        rw [hnm]
        constructor
        · intro h; rw [h, mul_one]
        · intro h; exact (Nat.eq_of_mul_eq_mul_left hd0 (by rw [mul_one]; exact h.symm))
      by_cases h1 : k = 1
      · rw [if_pos h1, if_pos (hiff.1 h1)]; rw [← hiff.1 h1]; ring
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.2 h))]; ring
  rw [h1, Finset.sum_congr rfl (fun d hd => by rw [h2 d hd]), Finset.sum_congr rfl h3,
    Finset.sum_ite_eq' n.divisors (n / m)]
  rw [if_pos]
  exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hmn, hn⟩

/-- **P3b(2)** in the paper's form: `τ(χ) = μ(q/q*) χ*(q/q*) τ(χ*)`, with `χ* = χ.primitiveCharacter` and
`q* = χ.conductor`. -/
theorem tau_eq_primitive (χ : DirichletCharacter ℂ N) :
    haveI : NeZero χ.conductor := ⟨conductor_ne_zero χ⟩
    tau χ = ((ArithmeticFunction.moebius (N / χ.conductor) : ℤ) : ℂ) *
      χ.primitiveCharacter ((N / χ.conductor : ℕ) : ZMod χ.conductor) * tau χ.primitiveCharacter := by
  haveI : NeZero χ.conductor := ⟨conductor_ne_zero χ⟩
  conv_lhs => rw [← changeLevel_primitiveCharacter χ]
  exact tau_changeLevel _ (primitiveCharacter_isPrimitive χ)

/-- **P3b(3)**: `|τ(χ)| ≤ √q*` (`q* = χ.conductor`). -/
theorem norm_tau_le_sqrt_conductor (χ : DirichletCharacter ℂ N) :
    ‖tau χ‖ ≤ √(χ.conductor : ℝ) := by
  haveI : NeZero χ.conductor := ⟨conductor_ne_zero χ⟩
  rw [tau_eq_primitive, norm_mul, norm_mul, norm_tau_of_isPrimitive (primitiveCharacter_isPrimitive χ)]
  have hμ : ‖((ArithmeticFunction.moebius (N / χ.conductor) : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hψ := DirichletCharacter.norm_le_one χ.primitiveCharacter ((N / χ.conductor : ℕ) : ZMod χ.conductor)
  have h0 : 0 ≤ √(χ.conductor : ℝ) := Real.sqrt_nonneg _
  calc _ ≤ 1 * 1 * √(χ.conductor : ℝ) := by gcongr
    _ = _ := by ring

/-- **P3b(3)**: `|τ(χ)| ≤ √q`. -/
theorem norm_tau_le_sqrt (χ : DirichletCharacter ℂ N) : ‖tau χ‖ ≤ √(N : ℝ) :=
  (norm_tau_le_sqrt_conductor χ).trans (Real.sqrt_le_sqrt (by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) (conductor_dvd_level χ)))

/-- `g(q) = φ(q)^{-1} ∑_{χ mod q} |τ(χ)|` (paper P3b(3)). -/
def gq (q : ℕ) [NeZero q] : ℝ := (Nat.totient q : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖

theorem gq_nonneg (q : ℕ) [NeZero q] : 0 ≤ gq q :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem card_chars (q : ℕ) [NeZero q] :
    (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

/-- **P3b(3)**: `g(q) ≤ √q`. -/
theorem gq_le_sqrt (q : ℕ) [NeZero q] : gq q ≤ √(q : ℝ) := by
  unfold gq
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hs : ∑ χ : DirichletCharacter ℂ q, ‖tau χ‖ ≤ Nat.totient q * √(q : ℝ) := by
    calc _ ≤ ∑ _χ : DirichletCharacter ℂ q, √(q : ℝ) := Finset.sum_le_sum (fun χ _ => norm_tau_le_sqrt χ)
      _ = _ := by rw [Finset.sum_const, card_chars, nsmul_eq_mul]
  rw [inv_mul_le_iff₀ hφ]; exact hs

/-! ## P3a: the character identity; `τ(χ₀) = μ(q)` -/

omit [NeZero N] in
lemma inv_apply_unit (χ : DirichletCharacter ℂ N) {m : ZMod N} (hm : IsUnit m) : χ⁻¹ m = χ m⁻¹ := by
  obtain ⟨u, rfl⟩ := hm
  rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

/-- **P3a (orthogonality step)**: for a unit `m` mod `q`, `∑_χ χ̄(m) τ(χ) = φ(q) e(m/q)`. -/
theorem sum_inv_mul_tau {m : ZMod N} (hm : IsUnit m) :
    ∑ χ : DirichletCharacter ℂ N, χ⁻¹ m * tau χ = (Nat.totient N : ℂ) * (ZMod.stdAddChar m : ℂ) := by
  unfold tau gaussSum
  simp only [inv_apply_unit _ hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ b : ZMod N, ∑ χ : DirichletCharacter ℂ N, χ m⁻¹ * (χ b * (ZMod.stdAddChar b : ℂ)) =
      (if m = b then (Nat.totient N : ℂ) else 0) * (ZMod.stdAddChar b : ℂ) := by
    intro b
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hm b, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ _ => ?_); ring
  rw [Finset.sum_congr rfl (fun b _ => this b)]
  simp

/-- **P3a (orthogonality step)**, paper form: for `(m,q) = 1`, `∑_χ χ̄(m)τ(χ) = φ(q)e(m/q)`. -/
theorem sum_inv_mul_tau_nat {m : ℕ} (hm : m.Coprime N) :
    ∑ χ : DirichletCharacter ℂ N, χ⁻¹ (m : ZMod N) * tau χ = (Nat.totient N : ℂ) * eM N m := by
  rw [sum_inv_mul_tau ((ZMod.isUnit_iff_coprime m N).2 hm), stdAddChar_natCast]

/-- **P3a**: `τ(χ₀) = μ(q)`. -/
theorem tau_one : tau (1 : DirichletCharacter ℂ N) = ((ArithmeticFunction.moebius N : ℤ) : ℂ) := by
  have h1 : (1 : DirichletCharacter ℂ N) = changeLevel (one_dvd N) (1 : DirichletCharacter ℂ 1) := by
    rw [map_one]
  rw [h1, tau_changeLevel (one_dvd N) isPrimitive_one_level_one, Nat.div_one]
  have ht : tau (1 : DirichletCharacter ℂ 1) = 1 := by
    rw [tau_eq_sum_range]; simp [eM, MulChar.one_apply (isUnit_of_subsingleton (0 : ZMod 1))]
  have hv : (1 : DirichletCharacter ℂ 1) ((N : ℕ) : ZMod 1) = 1 :=
    MulChar.one_apply (isUnit_of_subsingleton _)
  rw [ht, hv, mul_one, mul_one]

end

end Goldbach.Analytic
