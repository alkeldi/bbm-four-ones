import Cubes.Reciprocity.Exchange

/-! Normalize a denominator to 1 modulo 3 and record its unit exponent. -/

namespace BBM.Transfer.Eisen

structure Mark where
  base : E
  j : ℕ

def Mark.Good (m : Mark) (a : E) (u : ℕ := 0) : Prop :=
  (3:E) ∣ m.base-1 ∧ Normal a m.base m.j u

def Mark.Like (m : Mark) (a : E) (u : ℕ := 0) : Bool :=
  decide (m.base.re%3=1 ∧ m.base.im%3=0 ∧
    (a = w^m.j * (1-w)^u * m.base ∨ a = -(w^m.j * (1-w)^u * m.base)))

theorem Mark.like {m : Mark} {a : E} {u : ℕ} (h : m.Like a u) : m.Good a u := by
  simp only [Like,decide_eq_true_eq] at h
  exact ⟨prim_iff.mpr ⟨h.1,h.2.1⟩, h.2.2⟩

def Mark.swap (m n : Mark) (u : ℕ := 0) : E :=
  ε (m.j*weight n.base.norm + u*weight n.base.re - n.j*weight m.base.norm)

end BBM.Transfer.Eisen
