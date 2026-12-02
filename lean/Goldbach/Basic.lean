import Mathlib

/-!
# Basic definitions (Phase 3 smoke test)

Imports only Mathlib.
See `state/definitions.md` (Version 0.1, G4; Version 0.4).
-/

namespace Goldbach

/-- The GRH hypothesis for all Dirichlet L-functions (Mathlib's `DirichletCharacter.LFunction`):
every zero with `0 < re s < 1` lies on `re s = 1/2`. Covers every modulus `N ≥ 1` and every
character, primitive or not. -/
def GRHHyp : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- `n` is the sum of two primes. -/
def IsSumOfTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- Bounded reformulation, used only to make `IsSumOfTwoPrimes` decidable. -/
theorem isSumOfTwoPrimes_iff_bounded (n : ℕ) :
    IsSumOfTwoPrimes n ↔ ∃ p ∈ Finset.range (n + 1), p.Prime ∧ (n - p).Prime := by
  constructor
  · rintro ⟨p, q, hp, hq, rfl⟩
    exact ⟨p, Finset.mem_range.2 (by omega), hp, by simpa using hq⟩
  · rintro ⟨p, hmem, hp, hq⟩
    have := Finset.mem_range.1 hmem
    exact ⟨p, n - p, hp, hq, by omega⟩

instance : DecidablePred IsSumOfTwoPrimes := fun n =>
  decidable_of_iff _ (isSumOfTwoPrimes_iff_bounded n).symm

/-- The binary Goldbach exceptional set up to `X`:
`{n | 4 ≤ n ≤ X, n even, n not a sum of two primes}`. -/
def goldbachExceptions (X : ℕ) : Finset ℕ :=
  (Finset.Icc 4 X).filter (fun n => Even n ∧ ¬ IsSumOfTwoPrimes n)

/-- `E X = #{n | 4 ≤ n ≤ X, n even, n not a sum of two primes}`. -/
def E (X : ℕ) : ℕ := (goldbachExceptions X).card

/-- Statement of Theorem A (statement only, no proof): under `GRHHyp`, for every `X ≥ X₀`,
`E X ≤ C · √X · (log X)^k`.

**Superseded by `TheoremA_final`** (`Goldbach/TheoremA.lean`), which fixes `C = 311/100` (Sürüm 1.5; Sürüm 1.3 (geçersiz): `22/5`; Sürüm 1.1 (geçersiz): `513/100`),
`k = 3`, `X₀ = 4·10^18` and adds the named hypotheses `D1_BMOR`, `D2_BW` (main formal statement since definitions.md
Sürüm 1.4a: `TheoremA_used`, with `D1_used`, `D2_BW`); kept only for the
Phase 3 smoke test (`Goldbach/Axioms.lean`). -/
def TheoremA_statement (C : ℝ) (k : ℕ) (X₀ : ℕ) : Prop :=
  GRHHyp → ∀ X : ℕ, X₀ ≤ X → (E X : ℝ) ≤ C * Real.sqrt X * (Real.log X) ^ k

end Goldbach
