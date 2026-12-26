import Cubes.Reciprocity.Primary

/-! Cubes in a quotient and cubic characters at split primes. -/

namespace BBM.Transfer.Eisen
local instance : IsDomain E := domain

def CubeMod (C Q : E) : Prop := ∃ r : E, Q ∣ r^3-C

def ε (n : ℤ) : E := w ^ (n % 3).toNat

def weight (a : ℤ) := (a-1)/3

noncomputable def splitC {p : ℕ} [Fact p.Prime] (P : Cubic E p) : E →* E :=
  P.χ.toMonoidHom.comp P.ev.toMonoidHom

end BBM.Transfer.Eisen
