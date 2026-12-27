import BBM.Statement
import BBM.Squares.InitialCases
import BBM.Squares.ResidueFamilies
import BBM.Squares.LargestExponent
import BBM.Squares.SmallExponents
import BBM.Squares.TernaryLifting
import BBM.Squares.BinaryLifting
import BBM.Squares.Approximation

/-!
# Odd squares with exactly four binary ones

The estimates give four possible roots. The binary expansion of each square
determines its three positive positions.
-/

namespace BBM

open Squares

/-- The solutions to the square equation, with positions in increasing order. -/
theorem square_positions_iff {y a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    y^2 = 1 + 2^a + 2^b + 2^c ↔ Listed y 2 a b c := by
  refine ⟨fun h => ?_, fun h => h.properties.1⟩
  have hy := Reduction.assemble InitialCases.result ResidueFamilies.result LargestExponent.result
    (SmallExponents.result TernaryLifting.result BinaryLifting.result)
    Approximation.result ha hab hbc h
  have recover {i j k : ℕ} (ord : 0 < i ∧ i < j ∧ j < k)
      (value : y^2 = 1 + 2^i + 2^j + 2^k) : a = i ∧ b = j ∧ c = k := by
    have hp := congrArg Nat.bitIndices (h.symm.trans value)
    simpa [bitIndices_four ha hab hbc, bitIndices_four ord.1 ord.2.1 ord.2.2] using hp
  rcases hy with rfl | rfl | rfl | rfl <;>
    simp [Listed] <;> exact recover (by decide) (by decide)

/-- The odd square roots, stated using the binary digit count. -/
theorem square_iff (y : ℕ) :
    (Odd y ∧ binaryWeight (y^2) = 4) ↔ y = 13 ∨ y = 15 ∨ y = 47 ∨ y = 111 := by
  constructor
  · intro h
    obtain ⟨a, b, c, ha, hab, hbc, he⟩ := (odd_power_positions_iff (by decide : 0 < 2)).mp h
    have hl := (square_positions_iff ha hab hbc).mp he
    simp only [Listed, Prod.mk.injEq] at hl
    omega
  · rintro (rfl | rfl | rfl | rfl) <;> decide +kernel

end BBM
