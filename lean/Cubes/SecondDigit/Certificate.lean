import Cubes.SecondDigit.PrimaryFactors
import Cubes.FirstDigit.Evaluation
import Cubes.SecondDigit.FactorData
import Cubes.SecondDigit.Polynomial

/-! Data for transferring the quadratic numerator to a linear form with fixed denominator. -/

namespace BBM.Transfer.Eisen
open BBM.Finite BBM.Direct

def twoMark : Mark := ⟨-2,0⟩

/-- Fixed data for a single folded numerator, shared across levels. -/
structure Cert where
  A : E
  B : E
  p : Mark
  q : Mark
  v : Mark
  m : Mark
  r : Mark
  l : ℕ
  j : ℕ
  value : E

namespace Cert

def fc (s : Cert) : E :=
  (twoMark.swap s.p 0)^s.l * ε (weight s.p.base.norm)^s.j

def fA (s : Cert) : E := s.value * s.m.swap s.v 0

def verify (s : Cert) (a b c : E) (K : ℕ) : Bool :=
  decide (2*s.A = b^2-a*c ∧ 2*s.B = a*b-w*c^2 ∧
    c = 2^s.l*w^s.j ∧ (a.re-1)%2=0 ∧ a.im%2=0) &&
  s.p.Like (a+b*8+c*8^2) 0 && s.q.Like (8^3-w) 0 &&
  s.v.Like (s.A*8+s.B) 0 && s.m.Like s.A 0 &&
  s.r.Like (a*s.A^2-b*s.A*s.B+c*s.B^2) 1 &&
  checked s.m.base s.B s.value &&
  decide (s.fc^2*s.fA^2 ≠ 0 ∧
    s.fc^2*s.fA^2*w^K =
      s.p.swap s.q 0 * twoMark.swap s.p 0 * s.v.swap s.p 0 * s.r.swap s.v 1)

def fits (s : Cert) (x y z : ℕ) (t : Test) : Bool :=
  decide (t.d ∈ scales) &&
  s.verify (coeff x y z t.d 0) (coeff x y z t.d 1) (coeff x y z t.d 2) t.K &&
  t.Valid (s.A * (if t.d%2=0 then -1 else 1)) s.B s.r.base

end Cert

end BBM.Transfer.Eisen
