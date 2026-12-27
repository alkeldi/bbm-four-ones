import Mathlib

/-! Multipliers for the second ternary digit. The sign convention keeps
the base congruent to 8 modulo 18 for every allowed multiplier. -/

namespace BBM.Cubes.SecondDigit

def scales : List ℕ := [1,2,4,5,7,8,10,14,20,28,35,40,56]

theorem scales_ok : ∀ d ∈ scales, 0 < d ∧ 2*d ∣ 560 ∧ Nat.Coprime d 9 := by
  decide +kernel

private theorem signed_unit (k : ℕ) (hk : 2 ≤ k) :
    ((-2:ℤ)^(3^k)) ≡ 1 [ZMOD 9] := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ, pow_mul]
    simpa only [one_pow] using ih.pow 3

/-- T = -((-2)^(3^k))^d, the same value as (-1)^(d+1)*2^(d*3^k). -/
def signedBase (k d : ℕ) := -(((-2:ℤ)^(3^k))^d)

theorem signed_value (k d : ℕ) :
    signedBase k d = (-1:ℤ)^(d+1) * 2^(d*3^k) := by
  have hodd := (show Odd (3:ℕ) by decide).pow (n:=k)
  unfold signedBase
  rw [hodd.neg_pow, neg_eq_neg_one_mul ((2:ℤ)^(3^k)), mul_pow, ← pow_mul, pow_succ, Nat.mul_comm (3^k)]
  ring

theorem signed_mod {k d : ℕ} (hk : 2 ≤ k) (hd : d ∈ scales) :
    signedBase k d ≡ 8 [ZMOD 18] := by
  have h1 := ((signed_unit k hk).pow d).neg
  rw [one_pow] at h1
  change signedBase k d ≡ -1 [ZMOD 9] at h1
  have h2 : (2:ℤ) ∣ signedBase k d := by
    rw [signed_value]
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (Nat.mul_pos (scales_ok d hd).1
      (by positivity : 0 < (3:ℕ)^k)).ne') _
  unfold Int.ModEq at *
  omega

end BBM.Cubes.SecondDigit
