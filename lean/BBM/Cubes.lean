import BBM.Statement
import BBM.Cubes.SecondDigit

/-!
# Odd cubes with exactly four binary ones

The two ternary digit tests exclude every departure from the sieve centers.
-/

namespace BBM

/-- The solution to the cube equation, with positions in increasing order. -/
theorem cube_positions_iff {y a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    y^3 = 1 + 2^a + 2^b + 2^c ↔ Listed y 3 a b c := by
  refine ⟨fun h => ?_, fun h => h.properties.1⟩
  have hy := (Cubes.reduction ha hab hbc h).resolve_right Cubes.no_passes
  simpa [Listed] using hy

/-- The odd cube root, stated using the binary digit count. -/
theorem cube_iff (y : ℕ) :
    (Odd y ∧ binaryWeight (y^3) = 4) ↔ y = 3 := by
  constructor
  · intro h
    obtain ⟨a, b, c, ha, hab, hbc, he⟩ := (odd_power_positions_iff (by decide : 0 < 3)).mp h
    have hl := (cube_positions_iff ha hab hbc).mp he
    simp only [Listed, Prod.mk.injEq] at hl
    omega
  · rintro rfl
    decide +kernel

end BBM
