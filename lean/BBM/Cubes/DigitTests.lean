import BBM.Cubes.Reduction
import BBM.Cubes.MovingModuli

/-! Every additional solution requires a triple of small residues that
passes both families of moving-modulus tests, at the same level k. -/

namespace BBM.Cubes

def FirstDigitTest (a b c k : ℕ) (x y z : ℤ) : Prop :=
  ∀ (d : ℕ) (h : ℤ), 4 * (d : ℤ) ∣ 560 → (d : ℤ)*h ≡ 1 [ZMOD 3] →
  ∀ {R : Type} [CommRing R] (u : Rˣ) (w U : R), (u : R) = 2 → w^2+w+1 = 0 →
  ((2:R)^(d*3^k) = w ∨ (U^2 = 2*2^(d*3^k) ∧
    (1+w^2*2^(d*3^k)+w*U = 0 ∨ 1+w^2*2^(d*3^k)-w*U = 0))) →
  ∃ r : R, r^3 = 1 + 2^a*w^((x*h%3).toNat) + 2^b*w^((y*h%3).toNat) +
    2^c*w^((z*h%3).toNat)

def SecondDigitTest (a b c k : ℕ) (x y z : ℤ) : Prop :=
  ∀ (d : ℕ) (h : ℤ), 2 * (d : ℤ) ∣ 560 → (d : ℤ)*h ≡ 1 [ZMOD 9] →
  ∀ {R : Type} [CommRing R] (u : Rˣ) (w T : R), (u : R) = 2 → w^2+w+1 = 0 →
  (T = 2^(d*3^k) ∨ T = -2^(d*3^k)) → T^3 = w →
  ∃ r : R, r^3 = 1 + 2^a*T^((x*h%9).toNat) + 2^b*T^((y*h%9).toNat) +
    2^c*T^((z*h%9).toNat)

def Passes : Prop :=
  ∃ a b c k : ℕ, ((a,b,c) = (0,1,2) ∨ (a,b,c) = (1,3,4)) ∧ 2 ≤ k ∧
  ∃ x y z : ℤ, (0 ≤ x ∧ x < 9) ∧ (0 ≤ y ∧ y < 9) ∧ (0 ≤ z ∧ z < 9) ∧
    (x%3 ≠ 0 ∨ y%3 ≠ 0 ∨ z%3 ≠ 0) ∧
    FirstDigitTest a b c k x y z ∧ SecondDigitTest a b c k x y z

private lemma mod3 (x h : ℤ) : x%9*h%3 = x*h%3 := by
  rw [Int.mul_emod, show x%9%3=x%3 by omega, ← Int.mul_emod]

private lemma mod9 (x h : ℤ) : x%9*h%9 = x*h%9 := by
  rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]

private lemma tests {a b c k : ℕ} {x y z : ℤ}
    (ht : (a,b,c) = (0,1,2) ∨ (a,b,c) = (1,3,4)) (hk : 2 ≤ k)
    (hx : 560 ∣ x) (hy : 560 ∣ y) (hz : 560 ∣ z)
    (hn : ¬ 3 ∣ x ∨ ¬ 3 ∣ y ∨ ¬ 3 ∣ z)
    (hc : CubeAt (a+3^k*x) (b+3^k*y) (c+3^k*z)) : Passes := by
  refine ⟨a,b,c,k,ht,hk,x%9,y%9,z%9,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro d h hd hh R _ u w U hu hw hT
    obtain ⟨r,hr⟩ := hc u hu
    rw [mod3, mod3, mod3]
    exact ⟨r, MovingModuli.first hu hw hT hh (hd.trans hx) (hd.trans hy) (hd.trans hz) hr⟩
  · intro d h hd hh R _ u w T hu hw hT hT3
    obtain ⟨r,hr⟩ := hc u hu
    rw [mod9, mod9, mod9]
    exact ⟨r, MovingModuli.second hu hw hT hT3 hh (hd.trans hx) (hd.trans hy) (hd.trans hz) hr⟩

theorem reduction {y a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (h : y^3 = 1+2^a+2^b+2^c) :
    (y=3 ∧ a=1 ∧ b=3 ∧ c=4) ∨ Passes := by
  rcases first_step ha hab hbc h with h0|⟨t,v,w,ht,k,hk,x,l,z,hx,hl,hz,hn,hc⟩
  · exact Or.inl h0
  right
  rcases ht with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact tests (a:=0) (b:=1) (c:=2) (by simp) hk hx hl hz hn hc
  · exact tests (a:=1) (b:=3) (c:=4) (by simp) hk hx hl hz hn hc

end BBM.Cubes
