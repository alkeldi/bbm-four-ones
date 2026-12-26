import Cubes.FirstDigit.Directions
import Cubes.FirstDigit.TableCheck

/-! The first-stage classification, including the character calculations. -/
namespace BBM.Direct
open BBM.Transfer.Eisen

lemma Stage.hyp_ok : Stage.Hyp (fun x y => jac x y) := by
  rintro C Q ⟨r,hr⟩ u j C₀ Q₀ i hC₀ hQ₀ hC hQ
  have hq : BBM.Transfer.Eisen.Normal Q Q₀ i 0 := by simpa [BBM.Transfer.Eisen.Normal] using hQ
  have dQ : Q₀ ∣ Q := by
    rcases hQ with hQ|hQ
    · rw [hQ]; exact dvd_mul_left _ _
    · rw [hQ]; exact dvd_neg.mpr (dvd_mul_left _ _)
  have he := exchange (jac_den hC₀) (jac_den hQ₀) (show BBM.Transfer.Eisen.Normal C C₀ j u from hC) hq
  change jac C₀ Q * ε _ = 0 ∨ jac C₀ Q * ε _ = 1
  have h := (jac_den hQ₀).congr (dQ.trans hr)
  unfold weight at he
  rw [← he, ← h, map_pow]
  by_cases hz : jac Q₀ r = 0
  · left; rw [hz]; norm_num
  · right; exact four_cube ((jac_den hQ₀).four _) hz

theorem stageOne_closed : Passes → ∃ k : ℕ, 2 ≤ k ∧ ∃ x y z : ℤ,
      (0 ≤ x ∧ x < 9) ∧ (0 ≤ y ∧ y < 9) ∧ (0 ≤ z ∧ z < 9) ∧
      ((x%3,y%3,z%3)=(1,0,2) ∨ (x%3,y%3,z%3)=(2,0,1)) ∧ testTwo 1 3 4 k x y z :=
  stageOne _ Stage.hyp_ok (fun _ _ _ h hd => (jac_den h).congr hd) Stage.table_ok

end BBM.Direct
