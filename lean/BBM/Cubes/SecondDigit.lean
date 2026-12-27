import BBM.Cubes.FirstDigit
import BBM.Cubes.SecondDigit.CertificateProof
import BBM.Cubes.SecondDigit.CertificateData
import BBM.Cubes.SecondDigit.Coverage

/-! The second ternary digit excludes both survivors of the first test. -/

namespace BBM.Cubes

open SecondDigit

/-- No nonzero common ternary departure can pass both moving tests. -/
theorem no_passes : ¬ Passes := by
  intro h
  obtain ⟨k, hk, x, y, z, hx, hy, hz, ht, h₂⟩ := first_digit h
  simp only [Prod.mk.injEq] at ht
  have hd : (x.toNat % 3 = 1 ∧ y.toNat % 3 = 0 ∧ z.toNat % 3 = 2) ∨
      (x.toNat % 3 = 2 ∧ y.toNat % 3 = 0 ∧ z.toNat % 3 = 1) := by omega
  have hx' : x.toNat < 9 := by omega
  have hy' : y.toNat < 9 := by omega
  have hz' : z.toNat < 9 := by omega
  obtain ⟨t, hm, hit⟩ := coverage hx' hy' hz' hd hk
  obtain ⟨s, hs⟩ := certificates hx' hy' hz' hd t hm
  apply Cert.reject hk _ hs hit
  simpa only [Int.toNat_of_nonneg hx.1, Int.toNat_of_nonneg hy.1,
    Int.toNat_of_nonneg hz.1] using h₂

end BBM.Cubes
