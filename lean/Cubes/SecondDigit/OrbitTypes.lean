import Mathlib.Data.Nat.ModEq

/-! The finite tests for the second ternary digit.
The sign of the tested power of two is included in the coefficient a. -/

namespace BBM.Finite

structure Factor where
  p : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  mult : ℕ
  deriving DecidableEq, Repr

structure Test where
  d : ℕ
  K : ℕ
  fs : List Factor
  deriving DecidableEq, Repr

def Factor.Hit (f : Factor) (d k i : ℕ) : Prop :=
  i < 3 ∧ ((f.a * (2^(3^k))^d + f.b)^((f.p-1)/3)) % f.p = f.r^i % f.p

def Test.Hit (t : Test) (k : ℕ) : Prop :=
  ∃ χ : Factor → ℕ, (∀ f ∈ t.fs, f.Hit t.d k (χ f)) ∧
    (t.K + (t.fs.map fun f => f.mult * χ f).sum)%3 ≠ 0

end BBM.Finite
