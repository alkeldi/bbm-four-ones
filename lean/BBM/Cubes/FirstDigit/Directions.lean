import BBM.Cubes.FirstDigit.Orbits

/-! The two first-digit cases left after the orbit tests, both at (1, 3, 4). -/

namespace BBM.Cubes

open Reciprocity.Eisenstein

namespace FirstDigit

def ExpectedDirection (x y z : ℤ) : Prop :=
  (x,y,z) = (1,0,2) ∨ (x,y,z) = (2,0,1)

lemma cases012 {J : E → E → E} (H : Hyp J) (hc : Congr J) (ht : Table J)
    {k : ℕ} (hk : 2 ≤ k) {x y z : ℤ} (hx : 0 ≤ x ∧ x < 3) (hy : 0 ≤ y ∧ y < 3)
    (hz : 0 ≤ z ∧ z < 3) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (pass : FirstDigitTest 0 1 2 k x y z) : False := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  obtain ⟨hz,hz'⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z
  · simp at hn
  · exact False.elim (reject_row H hc ht pass hk 144 ts012001 checked012001)
  · exact False.elim (reject_row H hc ht pass hk 144 ts012002 checked012002)
  · exact False.elim (reject_row H hc ht pass hk 252 ts012010 checked012010)
  · exact False.elim (reject_row H hc ht pass hk 252 ts012011 checked012011)
  · exact False.elim (reject_row H hc ht pass hk 36 ts012012 checked012012)
  · exact False.elim (reject_row H hc ht pass hk 252 ts012020 checked012020)
  · exact False.elim (reject_row H hc ht pass hk 36 ts012021 checked012021)
  · exact False.elim (reject_row H hc ht pass hk 252 ts012022 checked012022)
  · exact False.elim (reject_row H hc ht pass hk 387 ts012100 checked012100)
  · exact False.elim (reject_row H hc ht pass hk 171 ts012101 checked012101)
  · exact False.elim (reject_row H hc ht pass hk 63 ts012102 checked012102)
  · exact False.elim (reject_row H hc ht pass hk 171 ts012110 checked012110)
  · exact False.elim (reject_row H hc ht pass hk 387 ts012111 checked012111)
  · exact False.elim (reject_row H hc ht pass hk 63 ts012112 checked012112)
  · exact False.elim (reject_row H hc ht pass hk 117 ts012120 checked012120)
  · exact False.elim (reject_row H hc ht pass hk 117 ts012121 checked012121)
  · exact False.elim (reject_row H hc ht pass hk 225 ts012122 checked012122)
  · exact False.elim (reject_row H hc ht pass hk 387 ts012200 checked012200)
  · exact False.elim (reject_row H hc ht pass hk 63 ts012201 checked012201)
  · exact False.elim (reject_row H hc ht pass hk 171 ts012202 checked012202)
  · exact False.elim (reject_row H hc ht pass hk 117 ts012210 checked012210)
  · exact False.elim (reject_row H hc ht pass hk 225 ts012211 checked012211)
  · exact False.elim (reject_row H hc ht pass hk 117 ts012212 checked012212)
  · exact False.elim (reject_row H hc ht pass hk 171 ts012220 checked012220)
  · exact False.elim (reject_row H hc ht pass hk 63 ts012221 checked012221)
  · exact False.elim (reject_row H hc ht pass hk 387 ts012222 checked012222)

lemma cases134 {J : E → E → E} (H : Hyp J) (hc : Congr J) (ht : Table J)
    {k : ℕ} (hk : 2 ≤ k) {x y z : ℤ} (hx : 0 ≤ x ∧ x < 3) (hy : 0 ≤ y ∧ y < 3)
    (hz : 0 ≤ z ∧ z < 3) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (pass : FirstDigitTest 1 3 4 k x y z) : ExpectedDirection x y z := by
  obtain ⟨hx,hx'⟩ := hx
  obtain ⟨hy,hy'⟩ := hy
  obtain ⟨hz,hz'⟩ := hz
  interval_cases x <;> interval_cases y <;> interval_cases z
  · simp at hn
  · exact False.elim (reject_row H hc ht pass hk 603 ts134001 checked134001)
  · exact False.elim (reject_row H hc ht pass hk 603 ts134002 checked134002)
  · exact False.elim (reject_row H hc ht pass hk 819 ts134010 checked134010)
  · exact False.elim (reject_row H hc ht pass hk 171 ts134011 checked134011)
  · exact False.elim (reject_row H hc ht pass hk 387 ts134012 checked134012)
  · exact False.elim (reject_row H hc ht pass hk 819 ts134020 checked134020)
  · exact False.elim (reject_row H hc ht pass hk 387 ts134021 checked134021)
  · exact False.elim (reject_row H hc ht pass hk 171 ts134022 checked134022)
  · exact False.elim (reject_row H hc ht pass hk 1737 ts134100 checked134100)
  · exact False.elim (reject_row H hc ht pass hk 9 ts134101 checked134101)
  · simp [ExpectedDirection]
  · exact False.elim (reject_row H hc ht pass hk 657 ts134110 checked134110)
  · exact False.elim (reject_row H hc ht pass hk 1953 ts134111 checked134111)
  · exact False.elim (reject_row H hc ht pass hk 171 ts134112 checked134112)
  · exact False.elim (reject_row H hc ht pass hk 171 ts134120 checked134120)
  · exact False.elim (reject_row H hc ht pass hk 657 ts134121 checked134121)
  · exact False.elim (reject_row H hc ht pass hk 1521 ts134122 checked134122)
  · exact False.elim (reject_row H hc ht pass hk 1737 ts134200 checked134200)
  · simp [ExpectedDirection]
  · exact False.elim (reject_row H hc ht pass hk 9 ts134202 checked134202)
  · exact False.elim (reject_row H hc ht pass hk 171 ts134210 checked134210)
  · exact False.elim (reject_row H hc ht pass hk 1521 ts134211 checked134211)
  · exact False.elim (reject_row H hc ht pass hk 657 ts134212 checked134212)
  · exact False.elim (reject_row H hc ht pass hk 657 ts134220 checked134220)
  · exact False.elim (reject_row H hc ht pass hk 171 ts134221 checked134221)
  · exact False.elim (reject_row H hc ht pass hk 1953 ts134222 checked134222)

end FirstDigit

theorem first_digit_of_table (J : E → E → E) (H : FirstDigit.Hyp J)
    (hcongr : ∀ C Q Q' : E, (3:E) ∣ C-1 → C ∣ Q-Q' → J C Q = J C Q')
    (ht : FirstDigit.Table J) : Passes → ∃ k : ℕ, 2 ≤ k ∧ ∃ x y z : ℤ,
      (0 ≤ x ∧ x < 9) ∧ (0 ≤ y ∧ y < 9) ∧ (0 ≤ z ∧ z < 9) ∧
      ((x%3,y%3,z%3)=(1,0,2) ∨ (x%3,y%3,z%3)=(2,0,1)) ∧ SecondDigitTest 1 3 4 k x y z := by
  rintro ⟨a,b,c,k,hcenter,hk,x,y,z,hx,hy,hz,hn,h1,h2⟩
  have hpass := FirstDigit.pass_mod h1
  simp only [Prod.mk.injEq] at hcenter
  rcases hcenter with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact False.elim (FirstDigit.cases012 H hcongr ht hk (by omega) (by omega) (by omega) hn hpass)
  · exact ⟨k,hk,x,y,z,hx,hy,hz,
      FirstDigit.cases134 H hcongr ht hk (by omega) (by omega) (by omega) hn hpass,h2⟩

end BBM.Cubes
