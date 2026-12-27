import Mathlib

/-! The first ternary digit uses a single state to recover both powers
of 2 in the moving modulus. The recurrence holds for every modulus. -/

namespace BBM.Cubes.FirstDigit

def firstState (M k : ℕ) := 2^((3^k-1)/2) % M

theorem firstState_succ (M k : ℕ) : firstState M (k+1) = (2*(firstState M k)^3)%M := by
  have hp := (show Odd (3:ℕ) by decide).pow (n:=k)
  obtain ⟨j,hj⟩ := hp
  unfold firstState
  rw [pow_succ 3 k, show (3^k*3-1)/2 = 1+(3^k-1)/2*3 by omega,
    pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.mul_mod 2 ((_ % M)^3), Nat.pow_mod _ 3 M]

theorem firstState_powers (M k d : ℕ) (hd : Odd d) :
    2^(d*3^k)%M = (2^d*(firstState M k)^(2*d))%M ∧
    2^((d*3^k+1)/2)%M = (2^((d+1)/2)*(firstState M k)^d)%M := by
  have hp := (show Odd (3:ℕ) by decide).pow (n:=k)
  obtain ⟨j,hj⟩ := hp
  obtain ⟨i,hi⟩ := hd
  have ha : d*3^k = d + (3^k-1)/2*(2*d) := by
    rw [hj,show (2*j+1-1)/2=j by omega]; ring
  have hb : (d*3^k+1)/2 = (d+1)/2 + (3^k-1)/2*d := by
    rw [hj,show (2*j+1-1)/2=j by omega,hi]
    ring_nf
    omega
  unfold firstState
  constructor
  · rw [ha, pow_add, pow_mul]
    exact (Nat.ModEq.refl _ |>.mul (Nat.ModEq.pow _ (Nat.mod_mod _ _).symm))
  · rw [hb, pow_add, pow_mul]
    exact (Nat.ModEq.refl _ |>.mul (Nat.ModEq.pow _ (Nat.mod_mod _ _).symm))

end BBM.Cubes.FirstDigit
