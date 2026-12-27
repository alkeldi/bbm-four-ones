import BBM.BinaryDigits

/-!
# The five solutions and the published exponent bound
-/

namespace BBM

/-- An odd natural number represented by a nontrivial perfect power. -/
def OddPerfectPower (n : ℕ) : Prop :=
  Odd n ∧ ∃ y q : ℕ, 2 ≤ y ∧ 2 ≤ q ∧ n = y^q

/-- Theorem 2 of Bennett, Bugeaud and Mignotte, *Perfect powers with few binary
digits and related Diophantine problems, II*, p. 526. The positions in this
bound need not be distinct. -/
def ExponentBound : Prop :=
  ∀ i j k y q : ℕ, 0 < i → 0 < j → 0 < k → 0 < y → 0 < q →
    2^i + 2^j + 2^k + 1 = y^q → q ≤ 4

/-- The solutions in (1.3) of Bennett, Bugeaud and Mignotte, with positions
in increasing order. The arguments follow the equation `y^q = 1 + 2^a + 2^b + 2^c`. -/
def Listed (y q a b c : ℕ) : Prop :=
  (q = 2 ∧ ((y, a, b, c) = (13, 3, 5, 7) ∨ (y, a, b, c) = (15, 5, 6, 7) ∨
            (y, a, b, c) = (47, 5, 7, 11) ∨ (y, a, b, c) = (111, 5, 12, 13))) ∨
  (q = 3 ∧ (y, a, b, c) = (3, 1, 3, 4))

/-- Every entry solves the equation and has a nontrivial squarefree root. -/
theorem Listed.properties {y q a b c : ℕ} (h : Listed y q a b c) :
    y^q = 1 + 2^a + 2^b + 2^c ∧ Squarefree y ∧ 1 < y := by
  rcases h with ⟨rfl, h | h | h | h⟩ | ⟨rfl, h⟩ <;>
    simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;> decide +kernel

/-- For a positive exponent, the root and its power have the same parity. -/
theorem odd_power_positions_iff {y q : ℕ} (hq : 0 < q) :
    (Odd y ∧ binaryWeight (y^q) = 4) ↔
      ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ y^q = 1 + 2^a + 2^b + 2^c := by
  rw [← Nat.odd_pow_iff hq.ne', odd_weight_four_iff]

end BBM
