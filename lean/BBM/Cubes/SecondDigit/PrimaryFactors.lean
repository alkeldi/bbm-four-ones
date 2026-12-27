import BBM.Cubes.Reciprocity.Exchange

/-! Normalize a denominator to 1 modulo 3 and record its unit exponent. -/

namespace BBM.Cubes.SecondDigit

open Reciprocity.Eisenstein

structure Mark where
  base : E
  j : ℕ

def Mark.Good (m : Mark) (a : E) (u : ℕ := 0) : Prop :=
  (3:E) ∣ m.base-1 ∧ Reciprocity.Eisenstein.Normal a m.base m.j u

def Mark.check (m : Mark) (a : E) (u : ℕ := 0) : Bool :=
  decide (m.base.re%3=1 ∧ m.base.im%3=0 ∧
    (a = w^m.j * (1-w)^u * m.base ∨ a = -(w^m.j * (1-w)^u * m.base)))

theorem Mark.good_of_check {m : Mark} {a : E} {u : ℕ} (h : m.check a u) : m.Good a u := by
  simp only [check,decide_eq_true_eq] at h
  exact ⟨prim_iff.mpr ⟨h.1,h.2.1⟩, h.2.2⟩

def Mark.swap (m n : Mark) (u : ℕ := 0) : E :=
  ε (m.j*weight n.base.norm + u*weight n.base.re - n.j*weight m.base.norm)

end BBM.Cubes.SecondDigit
