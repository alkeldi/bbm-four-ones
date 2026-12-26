import Squares.InitialCases
import Squares.ResidueFamilies
import Squares.LargestExponent
import Squares.SmallExponents
import Squares.TernaryLifting
import Squares.BinaryLifting
import Squares.SimultaneousApproximation

/-!
# Odd squares with exactly four binary ones

The forward implication combines the estimates on the three exponents.
The converse evaluates the four examples directly in the kernel.

The statement of `main` adapts huddster2000's Left to Solve proposal
to the `FourOnes` namespace and uses `x` for the root. See
`third_party/NOTICE.md` for attribution and Apache 2.0 terms.
-/

namespace FourOnes

/-- The square case of the Bennett–Bugeaud–Mignotte conjecture. -/
theorem main : ∀ x : ℕ, 0 < x → Odd x → s2 (x^2) = 4 →
    x = 13 ∨ x = 15 ∨ x = 47 ∨ x = 111 :=
  Reduction.assemble InitialCases.result ResidueFamilies.result LargestExponent.result
    (SmallExponents.result TernaryLifting.result BinaryLifting.result)
    SimultaneousApproximation.result

/-- Exact classification, with the digit count written out. -/
theorem classification (x : ℕ) :
    (0 < x ∧ Odd x ∧ (Nat.digits 2 (x^2)).count 1 = 4) ↔
      x = 13 ∨ x = 15 ∨ x = 47 ∨ x = 111 := by
  constructor
  · rintro ⟨hp, ho, hs⟩
    exact main x hp ho hs
  · rintro (rfl | rfl | rfl | rfl) <;> decide +kernel

end FourOnes
