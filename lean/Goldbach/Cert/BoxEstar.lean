import Goldbach.Cert.BoxCore

/-!
# Certificate N10: (E*)(ii) — monotonicity of the 46 monomials (Lemma A7) (Phase 5, step 2b)

**Generated file** — produced by `code/numerics/cert_box_2b.py` (do not edit by hand).

`code/notes/lemmas_4c_part3.md` §12 (expansion rule (X1)–(X6), Lemma A7′) and part 2 Lemma A7.
A monomial is `m(N) = γ N^{−a} ∏_j (log N + c_j)^{b_j}` (`γ ≥ 0`). `A7_antitone` proves:
if `L₀ + c_j > 0` for all j and `∑_{b_j>0} b_j/(L₀+c_j) ≤ a` (part 2 Lemma A7's condition, which
implies A7′'s, §12.2 part 2), then `m` is nonincreasing on `[e^{L₀}, ∞)`. The per-monomial
conditions are checked with **lower bounds** `c_j ≥ c_j^lo` (rational, rounded down to 2
decimals minus 1 / 100) at `L₀ = 30 ≤ L_* = log N_*`; any actual
`c_j ≥ c_j^lo` then satisfies the condition (`A7_of_lower`). The values `c_j^lo` are hypotheses
for the final composition (each `c_j` is a closed expression in the constants of §9.1).
Number of monomials: 46 (per quantity: see `code/numerics/cert_box_2b.py` output).
-/

namespace Goldbach.Cert.Box

open Real

/-- `∑_j b_j log(L + c_j) − a L` (the logarithm of a monomial, up to `log γ`). -/
noncomputable def logMono (a : ℝ) (bc : List (ℝ × ℝ)) (L : ℝ) : ℝ :=
  (bc.map fun p => p.1 * log (L + p.2)).sum - a * L

/-- The A7 sum `∑_j max(b_j,0)/(L₀ + c_j)`. -/
noncomputable def a7sum (bc : List (ℝ × ℝ)) (L0 : ℝ) : ℝ :=
  (bc.map fun p => max p.1 0 / (L0 + p.2)).sum

theorem term_le {b c L0 L L' : ℝ} (hc : 0 < L0 + c) (h0 : L0 ≤ L) (h1 : L ≤ L') :
    b * log (L' + c) - b * log (L + c) ≤ (L' - L) * (max b 0 / (L0 + c)) := by
  have hx : 0 < L + c := by linarith
  have hx' : 0 < L' + c := by linarith
  have hlog : log (L' + c) - log (L + c) ≤ (L' - L) / (L + c) := by
    rw [← log_div hx'.ne' hx.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hx' hx)
    have e : (L' + c) / (L + c) - 1 = (L' - L) / (L + c) := by field_simp; ring
    linarith
  have hlog0 : 0 ≤ log (L' + c) - log (L + c) := by
    have := log_le_log hx (by linarith : L + c ≤ L' + c); linarith
  have hfrac : (L' - L) / (L + c) ≤ (L' - L) / (L0 + c) :=
    div_le_div_of_nonneg_left (by linarith) hc (by linarith)
  rcases le_total b 0 with hb | hb
  · rw [max_eq_right hb]
    have : b * (log (L' + c) - log (L + c)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb hlog0
    simp only [zero_div, mul_zero]; nlinarith
  · rw [max_eq_left hb]
    have h2 : b * (log (L' + c) - log (L + c)) ≤ b * ((L' - L) / (L0 + c)) :=
      mul_le_mul_of_nonneg_left (hlog.trans hfrac) hb
    have h3 : b * ((L' - L) / (L0 + c)) = (L' - L) * (b / (L0 + c)) := by ring
    nlinarith

theorem sum_le (bc : List (ℝ × ℝ)) {L0 L L' : ℝ} (hc : ∀ p ∈ bc, 0 < L0 + p.2) (h0 : L0 ≤ L)
    (h1 : L ≤ L') : (bc.map fun p => p.1 * log (L' + p.2)).sum -
      (bc.map fun p => p.1 * log (L + p.2)).sum ≤ (L' - L) * a7sum bc L0 := by
  induction bc with
  | nil => simp [a7sum]
  | cons p l ih =>
    have hp := term_le (b := p.1) (hc p (by simp)) h0 h1
    have hl := ih (fun q hq => hc q (by simp [hq]))
    simp only [List.map_cons, List.sum_cons, a7sum] at hl ⊢
    nlinarith

/-- **Lemma A7 (log form).** Under the A7 condition at `L₀`, `L ↦ logMono a bc L` is
nonincreasing on `[L₀, ∞)`. -/
theorem logMono_antitone {a : ℝ} (bc : List (ℝ × ℝ)) {L0 L L' : ℝ}
    (hc : ∀ p ∈ bc, 0 < L0 + p.2) (hA : a7sum bc L0 ≤ a) (h0 : L0 ≤ L) (h1 : L ≤ L') :
    logMono a bc L' ≤ logMono a bc L := by
  have := sum_le bc hc h0 h1
  unfold logMono
  have : (L' - L) * a7sum bc L0 ≤ (L' - L) * a := mul_le_mul_of_nonneg_left hA (by linarith)
  nlinarith

/-- The monomial `γ N^{−a} ∏ (log N + c_j)^{b_j}` (real powers). -/
noncomputable def mono (γ a : ℝ) (bc : List (ℝ × ℝ)) (N : ℝ) : ℝ :=
  γ * N ^ (-a) * (bc.map fun p => (log N + p.2) ^ p.1).prod

theorem prod_rpow_eq (bc : List (ℝ × ℝ)) {L : ℝ} (hc : ∀ p ∈ bc, 0 < L + p.2) :
    (bc.map fun p => (L + p.2) ^ p.1).prod = exp ((bc.map fun p => p.1 * log (L + p.2)).sum) := by
  induction bc with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Real.exp_add]
    rw [ih (fun q hq => hc q (by simp [hq])), Real.rpow_def_of_pos (hc p (by simp)), mul_comm (log _)]

theorem mono_eq {γ a : ℝ} (bc : List (ℝ × ℝ)) {N : ℝ} (hN : 0 < N)
    (hc : ∀ p ∈ bc, 0 < log N + p.2) : mono γ a bc N = γ * exp (logMono a bc (log N)) := by
  unfold mono logMono
  rw [prod_rpow_eq bc hc, Real.rpow_def_of_pos hN, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Lemma A7 (monomial form).** If `γ ≥ 0`, `L₀ + c_j > 0` and `∑_{b_j>0} b_j/(L₀+c_j) ≤ a`, then
`N ↦ γ N^{−a} ∏(log N + c_j)^{b_j}` is nonincreasing on `[e^{L₀}, ∞)`. -/
theorem A7_antitone {γ a : ℝ} (hγ : 0 ≤ γ) (bc : List (ℝ × ℝ)) {L0 : ℝ}
    (hc : ∀ p ∈ bc, 0 < L0 + p.2) (hA : a7sum bc L0 ≤ a) :
    AntitoneOn (mono γ a bc) (Set.Ici (exp L0)) := by
  intro N hN N' hN' hle
  simp only [Set.mem_Ici] at hN hN'
  have hN0 : 0 < N := lt_of_lt_of_le (exp_pos _) hN
  have hN0' : 0 < N' := lt_of_lt_of_le (exp_pos _) hN'
  have hL : L0 ≤ log N := by rw [← log_exp L0]; exact log_le_log (exp_pos _) hN
  have hLL : log N ≤ log N' := log_le_log hN0 hle
  have hcN : ∀ p ∈ bc, 0 < log N + p.2 := fun p hp => by have := hc p hp; linarith
  have hcN' : ∀ p ∈ bc, 0 < log N' + p.2 := fun p hp => by have := hc p hp; linarith
  rw [mono_eq bc hN0' hcN', mono_eq bc hN0 hcN]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (logMono_antitone bc hc hA hL hLL)) hγ

theorem a7sum_le_of_lower (bcl : List (ℝ × ℝ × ℝ)) {L0 : ℝ}
    (hlo : ∀ p ∈ bcl, p.2.2 ≤ p.2.1) (hpos : ∀ p ∈ bcl, 0 < L0 + p.2.2) :
    a7sum (bcl.map fun p => (p.1, p.2.1)) L0 ≤ a7sum (bcl.map fun p => (p.1, p.2.2)) L0 := by
  induction bcl with
  | nil => simp [a7sum]
  | cons p l ih =>
    have h1 : max p.1 0 / (L0 + p.2.1) ≤ max p.1 0 / (L0 + p.2.2) := by
      apply div_le_div_of_nonneg_left (le_max_right _ _) (hpos p (by simp))
      have := hlo p (by simp); linarith
    have h2 := ih (fun q hq => hlo q (by simp [hq])) (fun q hq => hpos q (by simp [hq]))
    simp only [a7sum, List.map_cons, List.sum_cons] at h2 ⊢
    linarith

/-- **A7 from lower bounds.** If the A7 condition holds for `(b_j, c_j^lo)` at `L₀` and
`c_j ≥ c_j^lo`, the monomial with the actual `c_j` is nonincreasing on `[e^{L₀}, ∞)`. -/
theorem A7_of_lower {γ a : ℝ} (hγ : 0 ≤ γ) (bcl : List (ℝ × ℝ × ℝ)) {L0 : ℝ}
    (hlo : ∀ p ∈ bcl, p.2.2 ≤ p.2.1) (hpos : ∀ p ∈ bcl, 0 < L0 + p.2.2)
    (hA : a7sum (bcl.map fun p => (p.1, p.2.2)) L0 ≤ a) :
    AntitoneOn (mono γ a (bcl.map fun p => (p.1, p.2.1))) (Set.Ici (exp L0)) := by
  apply A7_antitone hγ
  · intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have := hpos p hp; have := hlo p hp; simp only; linarith
  · exact (a7sum_le_of_lower bcl hlo hpos).trans hA

/-- `L₀ = 30`, a lower bound of `L_* = log N_*` (`Lstar_lo_le`). -/
noncomputable def LstarLo : ℝ := 30

theorem Lstar_lo_le : LstarLo ≤ log 64670000000000 := by
  unfold LstarLo
  rw [show (30 : ℝ) = log (exp 30) from (log_exp 30).symm]
  apply log_le_log (exp_pos 30)
  rw [show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
  have h := Real.exp_one_lt_d9
  calc exp 1 ^ 30 ≤ (2.7182818286 : ℝ) ^ 30 := pow_le_pow_left₀ (exp_pos 1).le h.le 30
    _ ≤ 64670000000000 := by norm_num

/-! ## Monomial data `(b_j, c_j^lo)` and their A7 checks -/

/-- Monomial 0 of `s`: `a = 0`, forms []. -/
noncomputable def monoData0 : List (ℝ × ℝ) := []
theorem mono0_pos : ∀ p ∈ monoData0, 0 < LstarLo + p.2 := by
  intro p hp; simp [monoData0] at hp
theorem mono0_A7 : a7sum monoData0 LstarLo ≤ (0 : ℝ) := by
  simp only [a7sum, monoData0, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 1 of `s`: `a = 0`, forms [B1]. -/
noncomputable def monoData1 : List (ℝ × ℝ) := [(-1, -1 / 100)]
theorem mono1_pos : ∀ p ∈ monoData1, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> norm_num [LstarLo]
theorem mono1_A7 : a7sum monoData1 LstarLo ≤ (0 : ℝ) := by
  simp only [a7sum, monoData1, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 2 of `s`: `a = 1 / 2`, forms [B1, M5]. -/
noncomputable def monoData2 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 473 / 50)]
theorem mono2_pos : ∀ p ∈ monoData2, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono2_A7 : a7sum monoData2 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData2, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 3 of `s`: `a = 1 / 2`, forms [B1, B3, B4]. -/
noncomputable def monoData3 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, -16 / 25), (1, -49 / 25)]
theorem mono3_pos : ∀ p ∈ monoData3, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono3_A7 : a7sum monoData3 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData3, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 4 of `s`: `a = 1`, forms [B1, M2, M3]. -/
noncomputable def monoData4 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 1471 / 100), (1, 1383 / 100)]
theorem mono4_pos : ∀ p ∈ monoData4, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData4, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono4_A7 : a7sum monoData4 LstarLo ≤ (1 : ℝ) := by
  simp only [a7sum, monoData4, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 5 of `s`: `a = 1`, forms [B1, B11]. -/
noncomputable def monoData5 : List (ℝ × ℝ) := [(-1, -1 / 100), (2, 87 / 20)]
theorem mono5_pos : ∀ p ∈ monoData5, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData5, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono5_A7 : a7sum monoData5 LstarLo ≤ (1 : ℝ) := by
  simp only [a7sum, monoData5, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 6 of `s`: `a = 1`, forms [B1, M4]. -/
noncomputable def monoData6 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 167 / 20)]
theorem mono6_pos : ∀ p ∈ monoData6, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData6, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono6_A7 : a7sum monoData6 LstarLo ≤ (1 : ℝ) := by
  simp only [a7sum, monoData6, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 7 of `s`: `a = 3 / 4`, forms [B1, B3, B4]. -/
noncomputable def monoData7 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, -16 / 25), (1, -49 / 25)]
theorem mono7_pos : ∀ p ∈ monoData7, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData7, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono7_A7 : a7sum monoData7 LstarLo ≤ (3 / 4 : ℝ) := by
  simp only [a7sum, monoData7, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 8 of `s`: `a = 3 / 4`, forms [B1, B4]. -/
noncomputable def monoData8 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, -49 / 25)]
theorem mono8_pos : ∀ p ∈ monoData8, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData8, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono8_A7 : a7sum monoData8 LstarLo ≤ (3 / 4 : ℝ) := by
  simp only [a7sum, monoData8, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 9 of `s`: `a = 1 / 4`, forms [B1, M1]. -/
noncomputable def monoData9 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, -29 / 50)]
theorem mono9_pos : ∀ p ∈ monoData9, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData9, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono9_A7 : a7sum monoData9 LstarLo ≤ (1 / 4 : ℝ) := by
  simp only [a7sum, monoData9, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 10 of `i`: `a = 0`, forms []. -/
noncomputable def monoData10 : List (ℝ × ℝ) := []
theorem mono10_pos : ∀ p ∈ monoData10, 0 < LstarLo + p.2 := by
  intro p hp; simp [monoData10] at hp
theorem mono10_A7 : a7sum monoData10 LstarLo ≤ (0 : ℝ) := by
  simp only [a7sum, monoData10, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 11 of `i`: `a = 0`, forms [B1]. -/
noncomputable def monoData11 : List (ℝ × ℝ) := [(-1, -1 / 100)]
theorem mono11_pos : ∀ p ∈ monoData11, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> norm_num [LstarLo]
theorem mono11_A7 : a7sum monoData11 LstarLo ≤ (0 : ℝ) := by
  simp only [a7sum, monoData11, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 12 of `i`: `a = 1 / 2`, forms [B1, M6]. -/
noncomputable def monoData12 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, -119 / 100)]
theorem mono12_pos : ∀ p ∈ monoData12, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData12, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono12_A7 : a7sum monoData12 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData12, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 13 of `i`: `a = 1`, forms [B1, M7]. -/
noncomputable def monoData13 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, -101 / 100)]
theorem mono13_pos : ∀ p ∈ monoData13, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData13, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono13_A7 : a7sum monoData13 LstarLo ≤ (1 : ℝ) := by
  simp only [a7sum, monoData13, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 14 of `i`: `a = 3 / 2`, forms [B1]. -/
noncomputable def monoData14 : List (ℝ × ℝ) := [(-1, -1 / 100)]
theorem mono14_pos : ∀ p ∈ monoData14, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData14, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> norm_num [LstarLo]
theorem mono14_A7 : a7sum monoData14 LstarLo ≤ (3 / 2 : ℝ) := by
  simp only [a7sum, monoData14, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 15 of `i`: `a = 1 / 2`, forms [B1]. -/
noncomputable def monoData15 : List (ℝ × ℝ) := [(-1, -1 / 100)]
theorem mono15_pos : ∀ p ∈ monoData15, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData15, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl <;> norm_num [LstarLo]
theorem mono15_A7 : a7sum monoData15 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData15, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 16 of `i`: `a = 1 / 2`, forms [B1, M8]. -/
noncomputable def monoData16 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 1 / 25)]
theorem mono16_pos : ∀ p ∈ monoData16, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData16, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono16_A7 : a7sum monoData16 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData16, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 17 of `i`: `a = 1 / 4`, forms [B1, M9]. -/
noncomputable def monoData17 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 963 / 50)]
theorem mono17_pos : ∀ p ∈ monoData17, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData17, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono17_A7 : a7sum monoData17 LstarLo ≤ (1 / 4 : ℝ) := by
  simp only [a7sum, monoData17, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 18 of `i`: `a = 1`, forms [B1, B3, B4, B7, M8]. -/
noncomputable def monoData18 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, -16 / 25), (1, -49 / 25), (1, 87 / 20), (1, 1 / 25)]
theorem mono18_pos : ∀ p ∈ monoData18, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData18, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono18_A7 : a7sum monoData18 LstarLo ≤ (1 : ℝ) := by
  simp only [a7sum, monoData18, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 19 of `i`: `a = 1`, forms [B1, B7, M8, M10]. -/
noncomputable def monoData19 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 87 / 20), (1, 1 / 25), (1, 539 / 5)]
theorem mono19_pos : ∀ p ∈ monoData19, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono19_A7 : a7sum monoData19 LstarLo ≤ (1 : ℝ) := by
  simp only [a7sum, monoData19, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 20 of `i`: `a = 5 / 4`, forms [B1, B7, M8, M11]. -/
noncomputable def monoData20 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 87 / 20), (1, 1 / 25), (1, 1221 / 100)]
theorem mono20_pos : ∀ p ∈ monoData20, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData20, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono20_A7 : a7sum monoData20 LstarLo ≤ (5 / 4 : ℝ) := by
  simp only [a7sum, monoData20, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 21 of `i`: `a = 5 / 4`, forms [B1, B7, B9, M8]. -/
noncomputable def monoData21 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 87 / 20), (2, 297 / 100), (1, 1 / 25)]
theorem mono21_pos : ∀ p ∈ monoData21, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData21, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono21_A7 : a7sum monoData21 LstarLo ≤ (5 / 4 : ℝ) := by
  simp only [a7sum, monoData21, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 22 of `i`: `a = 1 / 2`, forms [B1, B7, M12]. -/
noncomputable def monoData22 : List (ℝ × ℝ) := [(-1, -1 / 100), (1, 87 / 20), (1, -23 / 25)]
theorem mono22_pos : ∀ p ∈ monoData22, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData22, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono22_A7 : a7sum monoData22 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData22, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 23 of `JZn`: `a = 1 / 2`, forms [B1, M8, M13]. -/
noncomputable def monoData23 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, 1 / 25), (2, 1497 / 100)]
theorem mono23_pos : ∀ p ∈ monoData23, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData23, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono23_A7 : a7sum monoData23 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData23, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 24 of `JZn`: `a = 1 / 2`, forms [B1, B7, M8, M13, M14]. -/
noncomputable def monoData24 : List (ℝ × ℝ) := [(-3, -1 / 100), (1 / 2, 87 / 20), (1, 1 / 25), (1, 1497 / 100), (1, 1981 / 100)]
theorem mono24_pos : ∀ p ∈ monoData24, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData24, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono24_A7 : a7sum monoData24 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData24, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 25 of `JZn`: `a = 1 / 2`, forms [B1, B7, M8, M14]. -/
noncomputable def monoData25 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, 87 / 20), (1, 1 / 25), (2, 1981 / 100)]
theorem mono25_pos : ∀ p ∈ monoData25, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData25, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono25_A7 : a7sum monoData25 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData25, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 26 of `JHn`: `a = 3 / 2`, forms [B1, M8, M15]. -/
noncomputable def monoData26 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, 1 / 25), (2, 429 / 50)]
theorem mono26_pos : ∀ p ∈ monoData26, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData26, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono26_A7 : a7sum monoData26 LstarLo ≤ (3 / 2 : ℝ) := by
  simp only [a7sum, monoData26, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 27 of `JHn`: `a = 3 / 2`, forms [B1, B3, B4, M8, M15]. -/
noncomputable def monoData27 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, -16 / 25), (1, -49 / 25), (1, 1 / 25), (1, 429 / 50)]
theorem mono27_pos : ∀ p ∈ monoData27, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono27_A7 : a7sum monoData27 LstarLo ≤ (3 / 2 : ℝ) := by
  simp only [a7sum, monoData27, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 28 of `JHn`: `a = 7 / 4`, forms [B1, M2, M8, M15, M16]. -/
noncomputable def monoData28 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, 1471 / 100), (1, 1 / 25), (1, 429 / 50), (1, 311 / 25)]
theorem mono28_pos : ∀ p ∈ monoData28, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData28, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono28_A7 : a7sum monoData28 LstarLo ≤ (7 / 4 : ℝ) := by
  simp only [a7sum, monoData28, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 29 of `JHn`: `a = 7 / 4`, forms [B1, B9, M8, M15]. -/
noncomputable def monoData29 : List (ℝ × ℝ) := [(-3, -1 / 100), (2, 297 / 100), (1, 1 / 25), (1, 429 / 50)]
theorem mono29_pos : ∀ p ∈ monoData29, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData29, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono29_A7 : a7sum monoData29 LstarLo ≤ (7 / 4 : ℝ) := by
  simp only [a7sum, monoData29, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 30 of `JHn`: `a = 7 / 4`, forms [B1, M8, M15, M17]. -/
noncomputable def monoData30 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, 1 / 25), (1, 429 / 50), (1, 697 / 100)]
theorem mono30_pos : ∀ p ∈ monoData30, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData30, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono30_A7 : a7sum monoData30 LstarLo ≤ (7 / 4 : ℝ) := by
  simp only [a7sum, monoData30, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 31 of `JHn`: `a = 3 / 2`, forms [B1, B3, B4, M8]. -/
noncomputable def monoData31 : List (ℝ × ℝ) := [(-3, -1 / 100), (2, -16 / 25), (2, -49 / 25), (1, 1 / 25)]
theorem mono31_pos : ∀ p ∈ monoData31, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData31, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono31_A7 : a7sum monoData31 LstarLo ≤ (3 / 2 : ℝ) := by
  simp only [a7sum, monoData31, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 32 of `JHn`: `a = 7 / 4`, forms [B1, B3, B4, M2, M8, M16]. -/
noncomputable def monoData32 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, -16 / 25), (1, -49 / 25), (1, 1471 / 100), (1, 1 / 25), (1, 311 / 25)]
theorem mono32_pos : ∀ p ∈ monoData32, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData32, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono32_A7 : a7sum monoData32 LstarLo ≤ (7 / 4 : ℝ) := by
  simp only [a7sum, monoData32, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 33 of `JHn`: `a = 7 / 4`, forms [B1, B3, B4, B9, M8]. -/
noncomputable def monoData33 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, -16 / 25), (1, -49 / 25), (2, 297 / 100), (1, 1 / 25)]
theorem mono33_pos : ∀ p ∈ monoData33, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData33, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono33_A7 : a7sum monoData33 LstarLo ≤ (7 / 4 : ℝ) := by
  simp only [a7sum, monoData33, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 34 of `JHn`: `a = 7 / 4`, forms [B1, B3, B4, M8, M17]. -/
noncomputable def monoData34 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, -16 / 25), (1, -49 / 25), (1, 1 / 25), (1, 697 / 100)]
theorem mono34_pos : ∀ p ∈ monoData34, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData34, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono34_A7 : a7sum monoData34 LstarLo ≤ (7 / 4 : ℝ) := by
  simp only [a7sum, monoData34, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 35 of `JHn`: `a = 2`, forms [B1, M2, M8, M16]. -/
noncomputable def monoData35 : List (ℝ × ℝ) := [(-3, -1 / 100), (2, 1471 / 100), (1, 1 / 25), (2, 311 / 25)]
theorem mono35_pos : ∀ p ∈ monoData35, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData35, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono35_A7 : a7sum monoData35 LstarLo ≤ (2 : ℝ) := by
  simp only [a7sum, monoData35, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 36 of `JHn`: `a = 2`, forms [B1, B9, M2, M8, M16]. -/
noncomputable def monoData36 : List (ℝ × ℝ) := [(-3, -1 / 100), (2, 297 / 100), (1, 1471 / 100), (1, 1 / 25), (1, 311 / 25)]
theorem mono36_pos : ∀ p ∈ monoData36, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData36, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono36_A7 : a7sum monoData36 LstarLo ≤ (2 : ℝ) := by
  simp only [a7sum, monoData36, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 37 of `JHn`: `a = 2`, forms [B1, M2, M8, M16, M17]. -/
noncomputable def monoData37 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, 1471 / 100), (1, 1 / 25), (1, 311 / 25), (1, 697 / 100)]
theorem mono37_pos : ∀ p ∈ monoData37, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData37, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono37_A7 : a7sum monoData37 LstarLo ≤ (2 : ℝ) := by
  simp only [a7sum, monoData37, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 38 of `JHn`: `a = 2`, forms [B1, B9, M8]. -/
noncomputable def monoData38 : List (ℝ × ℝ) := [(-3, -1 / 100), (4, 297 / 100), (1, 1 / 25)]
theorem mono38_pos : ∀ p ∈ monoData38, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData38, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono38_A7 : a7sum monoData38 LstarLo ≤ (2 : ℝ) := by
  simp only [a7sum, monoData38, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 39 of `JHn`: `a = 2`, forms [B1, B9, M8, M17]. -/
noncomputable def monoData39 : List (ℝ × ℝ) := [(-3, -1 / 100), (2, 297 / 100), (1, 1 / 25), (1, 697 / 100)]
theorem mono39_pos : ∀ p ∈ monoData39, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData39, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono39_A7 : a7sum monoData39 LstarLo ≤ (2 : ℝ) := by
  simp only [a7sum, monoData39, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 40 of `JHn`: `a = 2`, forms [B1, M8, M17]. -/
noncomputable def monoData40 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, 1 / 25), (2, 697 / 100)]
theorem mono40_pos : ∀ p ∈ monoData40, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData40, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono40_A7 : a7sum monoData40 LstarLo ≤ (2 : ℝ) := by
  simp only [a7sum, monoData40, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 41 of `B1n`: `a = 1 / 2`, forms [B1, B5]. -/
noncomputable def monoData41 : List (ℝ × ℝ) := [(-3, -1 / 100), (3, 9 / 25)]
theorem mono41_pos : ∀ p ∈ monoData41, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData41, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono41_A7 : a7sum monoData41 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData41, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 42 of `B1n`: `a = 1 / 2`, forms [B1, B5, M18]. -/
noncomputable def monoData42 : List (ℝ × ℝ) := [(-3, -1 / 100), (2, 9 / 25), (1, 84 / 25)]
theorem mono42_pos : ∀ p ∈ monoData42, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData42, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num [LstarLo]
theorem mono42_A7 : a7sum monoData42 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData42, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 43 of `B2n`: `a = 1 / 2`, forms [B1, B6]. -/
noncomputable def monoData43 : List (ℝ × ℝ) := [(-3, -1 / 100), (3, -71 / 50)]
theorem mono43_pos : ∀ p ∈ monoData43, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData43, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono43_A7 : a7sum monoData43 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData43, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 44 of `B2n`: `a = 1 / 2`, forms [B1, B6]. -/
noncomputable def monoData44 : List (ℝ × ℝ) := [(-3, -1 / 100), (2, -71 / 50)]
theorem mono44_pos : ∀ p ∈ monoData44, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData44, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono44_A7 : a7sum monoData44 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData44, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- Monomial 45 of `B2n`: `a = 1 / 2`, forms [B1, M19]. -/
noncomputable def monoData45 : List (ℝ × ℝ) := [(-3, -1 / 100), (1, -21 / 50)]
theorem mono45_pos : ∀ p ∈ monoData45, 0 < LstarLo + p.2 := by
  intro p hp; simp only [monoData45, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num [LstarLo]
theorem mono45_A7 : a7sum monoData45 LstarLo ≤ (1 / 2 : ℝ) := by
  simp only [a7sum, monoData45, LstarLo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num

/-- All A7 checks together. -/
theorem estar_all :
    ((∀ p ∈ monoData0, 0 < LstarLo + p.2) ∧ a7sum monoData0 LstarLo ≤ (0 : ℝ)) ∧
    ((∀ p ∈ monoData1, 0 < LstarLo + p.2) ∧ a7sum monoData1 LstarLo ≤ (0 : ℝ)) ∧
    ((∀ p ∈ monoData2, 0 < LstarLo + p.2) ∧ a7sum monoData2 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData3, 0 < LstarLo + p.2) ∧ a7sum monoData3 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData4, 0 < LstarLo + p.2) ∧ a7sum monoData4 LstarLo ≤ (1 : ℝ)) ∧
    ((∀ p ∈ monoData5, 0 < LstarLo + p.2) ∧ a7sum monoData5 LstarLo ≤ (1 : ℝ)) ∧
    ((∀ p ∈ monoData6, 0 < LstarLo + p.2) ∧ a7sum monoData6 LstarLo ≤ (1 : ℝ)) ∧
    ((∀ p ∈ monoData7, 0 < LstarLo + p.2) ∧ a7sum monoData7 LstarLo ≤ (3 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData8, 0 < LstarLo + p.2) ∧ a7sum monoData8 LstarLo ≤ (3 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData9, 0 < LstarLo + p.2) ∧ a7sum monoData9 LstarLo ≤ (1 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData10, 0 < LstarLo + p.2) ∧ a7sum monoData10 LstarLo ≤ (0 : ℝ)) ∧
    ((∀ p ∈ monoData11, 0 < LstarLo + p.2) ∧ a7sum monoData11 LstarLo ≤ (0 : ℝ)) ∧
    ((∀ p ∈ monoData12, 0 < LstarLo + p.2) ∧ a7sum monoData12 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData13, 0 < LstarLo + p.2) ∧ a7sum monoData13 LstarLo ≤ (1 : ℝ)) ∧
    ((∀ p ∈ monoData14, 0 < LstarLo + p.2) ∧ a7sum monoData14 LstarLo ≤ (3 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData15, 0 < LstarLo + p.2) ∧ a7sum monoData15 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData16, 0 < LstarLo + p.2) ∧ a7sum monoData16 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData17, 0 < LstarLo + p.2) ∧ a7sum monoData17 LstarLo ≤ (1 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData18, 0 < LstarLo + p.2) ∧ a7sum monoData18 LstarLo ≤ (1 : ℝ)) ∧
    ((∀ p ∈ monoData19, 0 < LstarLo + p.2) ∧ a7sum monoData19 LstarLo ≤ (1 : ℝ)) ∧
    ((∀ p ∈ monoData20, 0 < LstarLo + p.2) ∧ a7sum monoData20 LstarLo ≤ (5 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData21, 0 < LstarLo + p.2) ∧ a7sum monoData21 LstarLo ≤ (5 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData22, 0 < LstarLo + p.2) ∧ a7sum monoData22 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData23, 0 < LstarLo + p.2) ∧ a7sum monoData23 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData24, 0 < LstarLo + p.2) ∧ a7sum monoData24 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData25, 0 < LstarLo + p.2) ∧ a7sum monoData25 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData26, 0 < LstarLo + p.2) ∧ a7sum monoData26 LstarLo ≤ (3 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData27, 0 < LstarLo + p.2) ∧ a7sum monoData27 LstarLo ≤ (3 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData28, 0 < LstarLo + p.2) ∧ a7sum monoData28 LstarLo ≤ (7 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData29, 0 < LstarLo + p.2) ∧ a7sum monoData29 LstarLo ≤ (7 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData30, 0 < LstarLo + p.2) ∧ a7sum monoData30 LstarLo ≤ (7 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData31, 0 < LstarLo + p.2) ∧ a7sum monoData31 LstarLo ≤ (3 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData32, 0 < LstarLo + p.2) ∧ a7sum monoData32 LstarLo ≤ (7 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData33, 0 < LstarLo + p.2) ∧ a7sum monoData33 LstarLo ≤ (7 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData34, 0 < LstarLo + p.2) ∧ a7sum monoData34 LstarLo ≤ (7 / 4 : ℝ)) ∧
    ((∀ p ∈ monoData35, 0 < LstarLo + p.2) ∧ a7sum monoData35 LstarLo ≤ (2 : ℝ)) ∧
    ((∀ p ∈ monoData36, 0 < LstarLo + p.2) ∧ a7sum monoData36 LstarLo ≤ (2 : ℝ)) ∧
    ((∀ p ∈ monoData37, 0 < LstarLo + p.2) ∧ a7sum monoData37 LstarLo ≤ (2 : ℝ)) ∧
    ((∀ p ∈ monoData38, 0 < LstarLo + p.2) ∧ a7sum monoData38 LstarLo ≤ (2 : ℝ)) ∧
    ((∀ p ∈ monoData39, 0 < LstarLo + p.2) ∧ a7sum monoData39 LstarLo ≤ (2 : ℝ)) ∧
    ((∀ p ∈ monoData40, 0 < LstarLo + p.2) ∧ a7sum monoData40 LstarLo ≤ (2 : ℝ)) ∧
    ((∀ p ∈ monoData41, 0 < LstarLo + p.2) ∧ a7sum monoData41 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData42, 0 < LstarLo + p.2) ∧ a7sum monoData42 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData43, 0 < LstarLo + p.2) ∧ a7sum monoData43 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData44, 0 < LstarLo + p.2) ∧ a7sum monoData44 LstarLo ≤ (1 / 2 : ℝ)) ∧
    ((∀ p ∈ monoData45, 0 < LstarLo + p.2) ∧ a7sum monoData45 LstarLo ≤ (1 / 2 : ℝ)) :=
  ⟨⟨mono0_pos, mono0_A7⟩, ⟨mono1_pos, mono1_A7⟩, ⟨mono2_pos, mono2_A7⟩, ⟨mono3_pos, mono3_A7⟩, ⟨mono4_pos, mono4_A7⟩, ⟨mono5_pos, mono5_A7⟩, ⟨mono6_pos, mono6_A7⟩, ⟨mono7_pos, mono7_A7⟩, ⟨mono8_pos, mono8_A7⟩, ⟨mono9_pos, mono9_A7⟩, ⟨mono10_pos, mono10_A7⟩, ⟨mono11_pos, mono11_A7⟩, ⟨mono12_pos, mono12_A7⟩, ⟨mono13_pos, mono13_A7⟩, ⟨mono14_pos, mono14_A7⟩, ⟨mono15_pos, mono15_A7⟩, ⟨mono16_pos, mono16_A7⟩, ⟨mono17_pos, mono17_A7⟩, ⟨mono18_pos, mono18_A7⟩, ⟨mono19_pos, mono19_A7⟩, ⟨mono20_pos, mono20_A7⟩, ⟨mono21_pos, mono21_A7⟩, ⟨mono22_pos, mono22_A7⟩, ⟨mono23_pos, mono23_A7⟩, ⟨mono24_pos, mono24_A7⟩, ⟨mono25_pos, mono25_A7⟩, ⟨mono26_pos, mono26_A7⟩, ⟨mono27_pos, mono27_A7⟩, ⟨mono28_pos, mono28_A7⟩, ⟨mono29_pos, mono29_A7⟩, ⟨mono30_pos, mono30_A7⟩, ⟨mono31_pos, mono31_A7⟩, ⟨mono32_pos, mono32_A7⟩, ⟨mono33_pos, mono33_A7⟩, ⟨mono34_pos, mono34_A7⟩, ⟨mono35_pos, mono35_A7⟩, ⟨mono36_pos, mono36_A7⟩, ⟨mono37_pos, mono37_A7⟩, ⟨mono38_pos, mono38_A7⟩, ⟨mono39_pos, mono39_A7⟩, ⟨mono40_pos, mono40_A7⟩, ⟨mono41_pos, mono41_A7⟩, ⟨mono42_pos, mono42_A7⟩, ⟨mono43_pos, mono43_A7⟩, ⟨mono44_pos, mono44_A7⟩, ⟨mono45_pos, mono45_A7⟩⟩

end Goldbach.Cert.Box
