import Cubes.FirstDigit.Conclusion
import Cubes.SecondDigit.Bridge
import Cubes.SecondDigit.Certificates
import Cubes.SecondDigit.Coverage

/-!
# Odd cubes with exactly four binary ones

The two ternary digit tests exclude every departure from the sieve centers.
-/
namespace BBM.Direct

open BBM.Transfer.Eisen

/-- No nonzero common ternary departure can pass both moving tests. -/
theorem no_passes : ¬ Passes := by
  intro h
  obtain ⟨k,hk,x,y,z,hx,hy,hz,ht,h2⟩ := stageOne_closed h
  simp only [Prod.mk.injEq] at ht
  have hd : (x.toNat%3=1 ∧ y.toNat%3=0 ∧ z.toNat%3=2) ∨
      (x.toNat%3=2 ∧ y.toNat%3=0 ∧ z.toNat%3=1) := by omega
  have hx' : x.toNat < 9 := by omega
  have hy' : y.toNat < 9 := by omega
  have hz' : z.toNat < 9 := by omega
  obtain ⟨t,hm,hit⟩ := BBM.Finite.coverage hx' hy' hz' hd hk
  obtain ⟨s,hs⟩ := BBM.Finite.certificates hx' hy' hz' hd t hm
  apply Cert.reject hk _ hs hit
  simpa only [Int.toNat_of_nonneg hx.1,Int.toNat_of_nonneg hy.1,
    Int.toNat_of_nonneg hz.1] using h2

end BBM.Direct

namespace BBM

/-- The only odd cube with four ones in binary is 27 = 1 + 2 + 8 + 16. -/
theorem cube_classification {y a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) :
    y^3 = 1 + 2^a + 2^b + 2^c ↔ y = 3 ∧ a = 1 ∧ b = 3 ∧ c = 4 := by
  constructor
  · intro h
    exact (Direct.reduction ha hab hbc h).resolve_right Direct.no_passes
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    decide +kernel

end BBM
