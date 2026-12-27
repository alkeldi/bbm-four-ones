import Mathlib

/-!
# Binary weight and occupied positions

Mathlib lists the positions of the ones in increasing order. For an odd number
the first position is zero. We use this description for every exponent.
-/

namespace BBM

/-- The number of nonzero digits in the binary expansion of n. -/
def binaryWeight (n : ℕ) : ℕ := n.bitIndices.length

/-- The positions of the four ones, in increasing order. -/
theorem bitIndices_four {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    (1 + 2^a + 2^b + 2^c : ℕ).bitIndices = [0, a, b, c] := by
  have hs : [0, a, b, c].SortedLT := by
    simp [List.sortedLT_iff_pairwise]
    omega
  simpa [add_assoc] using Nat.bitIndices_sum_map_two_pow hs

/-- An odd number has weight four iff exactly three occupied positions are positive. -/
theorem odd_weight_four_iff (n : ℕ) :
    Odd n ∧ binaryWeight n = 4 ↔
      ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = 1 + 2^a + 2^b + 2^c := by
  rw [Nat.odd_iff, Nat.mod_two_eq_one_iff_testBit_zero, ← Nat.mem_bitIndices]
  constructor
  · rintro ⟨ho, hw⟩
    obtain ⟨i, a, b, c, he⟩ := List.length_eq_four.mp hw
    have hs := (Nat.bitIndices_sorted (n := n)).pairwise
    have hv := Nat.sum_map_two_pow_bitIndices n
    rw [he] at ho hs hv
    simp at hs ho
    have : i = 0 := by omega
    subst i
    exact ⟨a, b, c, by omega, by omega, by omega, by simpa [add_assoc] using hv.symm⟩
  · rintro ⟨a, b, c, ha, hab, hbc, rfl⟩
    simp [binaryWeight, bitIndices_four ha hab hbc]

/-- The lowest nonconstant bit lies beyond any prescribed initial residue 1. -/
theorem le_first_position {a b c l : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : (1 + 2^a + 2^b + 2^c : ℕ) % 2^l = 1) : l ≤ a := by
  by_contra! hlt
  have hit : a ∈ (1 + 2^a + 2^b + 2^c : ℕ).bitIndices := by
    simp [bitIndices_four ha hab hbc]
  have hh := congrArg (fun n : ℕ => n.testBit a) h
  simp [Nat.testBit_mod_two_pow, hlt, Nat.mem_bitIndices.mp hit,
    Nat.testBit_lt_two_pow (Nat.one_lt_two_pow ha.ne')] at hh

/-- Counting positions agrees with counting ones in the list of digits. -/
theorem binaryWeight_eq_count (n : ℕ) :
    binaryWeight n = (Nat.digits 2 n).count 1 := by
  unfold binaryWeight
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    cases b
    · by_cases hn : n = 0
      · simp [hn]
      rw [Nat.bit_false, Nat.digits_base_mul (by decide) (by omega)]
      simp [ih]
    · rw [Nat.bit_true, Nat.digits_eq_cons_digits_div (by decide) (by omega : 2*n+1 ≠ 0),
        show (2*n+1)/2 = n by omega, show (2*n+1)%2 = 1 by omega]
      simp [ih]

end BBM
