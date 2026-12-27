import BBM.Cubes.SecondDigit.PrimaryFactors

/-! Transport of primary associates and supplementary factors modulo nine.
The last two identities reduce a cubic denominator against a quadratic
numerator, and the latter against a linear denominator. -/

namespace BBM.Cubes.SecondDigit

open Reciprocity.Eisenstein

theorem Mark.transport {m : Mark} {a b : E} (h : m.Good a 0) (hab : (9:E) ∣ b-a) :
    ∃ n : Mark, n.Good b 0 ∧ n.j=m.j ∧ (9:E) ∣ n.base-m.base := by
  obtain ⟨hp,hn⟩ := h
  obtain ⟨c,hc⟩ := hab
  have hunit : w^m.j * (w^m.j)^2 = 1 := by
    rw [←pow_succ',←pow_mul,Nat.mul_comm,pow_mul,Reciprocity.cube_eq w_poly,one_pow]
  have make (z : E) (hz : Reciprocity.Eisenstein.Normal b (m.base+9*z) m.j 0) :
      ∃ n : Mark, n.Good b 0 ∧ n.j=m.j ∧ (9:E) ∣ n.base-m.base := by
    refine ⟨⟨m.base+9*z,m.j⟩,⟨?_,hz⟩,rfl,?_⟩
    · change (3:E) ∣ (m.base+9*z)-1
      rw [show m.base+9*z-1=m.base-1+3*(3*z) by ring]
      exact dvd_add hp (dvd_mul_right _ _)
    · change (9:E) ∣ (m.base+9*z)-m.base
      rw [add_sub_cancel_left]
      exact dvd_mul_right _ _
  rcases hn with hn|hn
  · apply make ((w^m.j)^2*c)
    left
    rw [pow_zero,mul_one] at hn ⊢
    linear_combination hc + hn - 9*c*hunit
  · apply make (-((w^m.j)^2*c))
    right
    rw [pow_zero,mul_one] at hn ⊢
    linear_combination hc + hn - 9*c*hunit

theorem Mark.swap_eq {m n x y : Mark} {u : ℕ} (hm : m.j=n.j) (hx : x.j=y.j)
    (hb : (9:E) ∣ m.base-n.base) (hc : (9:E) ∣ x.base-y.base) :
    m.swap x u = n.swap y u := by
  unfold Mark.swap
  rw [hm,hx]
  apply eps_eq
  obtain ⟨hn,hr⟩ := weights_mod hc
  exact ((hn.mul_left (n.j:ℤ)).add (hr.mul_left (u:ℤ))).sub
    ((weights_mod hb).1.mul_left (y.j:ℤ))

theorem Mark.w_eq {m n : Mark} (hb : (9:E) ∣ m.base-n.base) :
    ε (weight m.base.norm) = ε (weight n.base.norm) :=
  eps_eq (weights_mod hb).1

theorem res1 {a b c A B T : E} (hA : 2*A = b^2-a*c) (hB : 2*B = a*b-w*c^2) :
    a+b*T+c*T^2 ∣ c^2*(T^3-w)-2*(A*T+B) := by
  refine ⟨c*T-b,?_⟩
  linear_combination -T*hA - hB

theorem res2 (a b c A B T : E) :
    A*T+B ∣ A^2*(a+b*T+c*T^2)-(a*A^2-b*A*B+c*B^2) := by
  exact ⟨b*A+c*(A*T-B),by ring⟩

end BBM.Cubes.SecondDigit
