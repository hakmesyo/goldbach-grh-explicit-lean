/-
Faz 5 M5d. Paper §5, Lemma 5.2(5) (`lem:P3b`(5)) and the remaining part of 5.2(4) (`inv_apply_neg_one`: χ̄(−1) = χ(−1)):
`∑_{χ mod q} |τ(χ)|² = φ(q)²` (`sum_norm_tau_sq`) and `∑_{a ∈ 𝒜_q} χ̄(a)χ′(a) = φ(q)1_{χ=χ′}`
(`sum_inv_mul_char_eq`; the sum is written over all residues `a ∈ ZMod q`, the non-units contributing `0`).
Proof of the first identity as in the paper: `conj τ(χ) = ∑_m χ̄(m)e(−m/q)` (`star_gaussSum_eq`), then the
orthogonality step `∑_χ χ̄(m)τ(χ) = φ(q)e(m/q)` (`sum_inv_mul_tau`, M5c) for units `m`.
No hypothesis.
-/
import Goldbach.Analytic.GaussSums

open Complex

namespace Goldbach.Analytic

noncomputable section

open DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- **Lemma 5.2(5), first identity**: `∑_{χ mod q} |τ(χ)|² = φ(q)²`. -/
theorem sum_norm_tau_sq : ∑ χ : DirichletCharacter ℂ N, ‖tau χ‖ ^ 2 = (Nat.totient N : ℝ) ^ 2 := by
  have hc : ∀ χ : DirichletCharacter ℂ N, (((‖tau χ‖ ^ 2 : ℝ)) : ℂ) = tau χ * (starRingEnd ℂ) (tau χ) := by
    intro χ
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have e : ∀ χ : DirichletCharacter ℂ N,
      (starRingEnd ℂ) (tau χ) = ∑ m : ZMod N, χ⁻¹ m * (ZMod.stdAddChar (-m) : ℂ) := by
    intro χ
    have h1 : (starRingEnd ℂ) (tau χ) = gaussSum χ⁻¹ (ZMod.stdAddChar)⁻¹ := star_gaussSum_eq _ _
    rw [h1]
    rfl
  have k : ∀ m : ZMod N, ∑ χ : DirichletCharacter ℂ N, tau χ * (χ⁻¹ m * (ZMod.stdAddChar (-m) : ℂ)) =
      (1 : DirichletCharacter ℂ N) m * (Nat.totient N : ℂ) := by
    intro m
    by_cases hm : IsUnit m
    · have h := sum_inv_mul_tau (N := N) hm
      calc ∑ χ : DirichletCharacter ℂ N, tau χ * (χ⁻¹ m * (ZMod.stdAddChar (-m) : ℂ))
          = (∑ χ : DirichletCharacter ℂ N, χ⁻¹ m * tau χ) * (ZMod.stdAddChar (-m) : ℂ) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ _ => by ring
        _ = _ := by
            rw [h, MulChar.one_apply hm, mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel,
              AddChar.map_zero_eq_one]
            ring
    · simp [MulChar.map_nonunit _ hm]
  have h : ∑ χ : DirichletCharacter ℂ N, tau χ * (starRingEnd ℂ) (tau χ) = (Nat.totient N : ℂ) ^ 2 := by
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun m _ => k m, ← Finset.sum_mul, MulChar.sum_one_eq_card_units,
      ZMod.card_units_eq_totient]
    ring
  have h2 : ((∑ χ : DirichletCharacter ℂ N, ‖tau χ‖ ^ 2 : ℝ) : ℂ) = (((Nat.totient N : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← h]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have := hc χ
    push_cast at this
    exact this
  exact_mod_cast h2

/-- **Lemma 5.2(5), second identity** (orthogonality): `∑_a χ̄(a)χ′(a) = φ(q)1_{χ=χ′}`. -/
theorem sum_inv_mul_char_eq (χ χ' : DirichletCharacter ℂ N) :
    ∑ a : ZMod N, χ⁻¹ a * χ' a = if χ = χ' then (Nat.totient N : ℂ) else 0 := by
  have e : ∀ a : ZMod N, χ⁻¹ a * χ' a = (χ⁻¹ * χ') a := fun a => (MulChar.mul_apply _ _ _).symm
  simp_rw [e]
  split_ifs with h
  · subst h
    rw [inv_mul_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · exact MulChar.sum_eq_zero_of_ne_one fun h1 => h (inv_mul_eq_one.1 h1)

omit [NeZero N] in
/-- **Lemma 5.2(4), middle statement**: `χ̄(−1) = χ(−1)`. -/
theorem inv_apply_neg_one (χ : DirichletCharacter ℂ N) : χ⁻¹ (-1) = χ (-1) := by
  have h1 : χ⁻¹ (-1) * χ (-1) = 1 := by
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
  have h2 := chi_neg_one_sq χ
  calc χ⁻¹ (-1) = χ⁻¹ (-1) * (χ (-1) * χ (-1)) := by rw [h2, mul_one]
    _ = (χ⁻¹ (-1) * χ (-1)) * χ (-1) := by ring
    _ = χ (-1) := by rw [h1, one_mul]

end

end Goldbach.Analytic
