import BBM.Cubes.FirstDigit.Directions
import BBM.Cubes.FirstDigit.TableCheck

/-! The first ternary digit, including the character calculations. -/

namespace BBM.Cubes

open Reciprocity.Eisenstein

lemma FirstDigit.hyp_ok : FirstDigit.Hyp (fun x y => jac x y) := by
  rintro C Q hc u j C₀ Q₀ i hC₀ hQ₀ hC hQ
  have hq : Reciprocity.Eisenstein.Normal Q Q₀ i 0 := by simpa [Reciprocity.Eisenstein.Normal] using hQ
  have he := exchange (jac_den hC₀) (jac_den hQ₀) (show Reciprocity.Eisenstein.Normal C C₀ j u from hC) hq
  change jac C₀ Q * ε _ = 0 ∨ jac C₀ Q * ε _ = 1
  unfold weight at he
  rw [← he]
  exact (jac_den hQ₀).cube hq.dvd hc

theorem first_digit : Passes → ∃ k : ℕ, 2 ≤ k ∧ ∃ x y z : ℤ,
      (0 ≤ x ∧ x < 9) ∧ (0 ≤ y ∧ y < 9) ∧ (0 ≤ z ∧ z < 9) ∧
      ((x%3,y%3,z%3)=(1,0,2) ∨ (x%3,y%3,z%3)=(2,0,1)) ∧ SecondDigitTest 1 3 4 k x y z :=
  first_digit_of_table _ FirstDigit.hyp_ok (fun _ _ _ h hd => (jac_den h).congr hd) FirstDigit.table_ok

end BBM.Cubes
