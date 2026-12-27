import BBM.Cubes.Reciprocity.Primary
import BBM.Cubes.DigitTests
import BBM.Cubes.FirstDigit.State

/-! Congruence tests with varying moduli for the first ternary digit. -/

namespace BBM.Cubes.FirstDigit

open Reciprocity.Eisenstein

inductive Kind where
  | direct
  | plus
  | minus

def qAt (j : Kind) (T U : E) : E :=
  match j with
  | .direct => T - w
  | .plus => 1+w^2*T+w*U
  | .minus => 1+w^2*T-w*U

def C (a b c : ℕ) (x y z h : ℤ) : E :=
  1 + 2^a*w^((x*h%3).toNat) + 2^b*w^((y*h%3).toNat) +
    2^c*w^((z*h%3).toNat)

def bigQ (j : Kind) (d k : ℕ) : E :=
  qAt j (2^(d*3^k)) (2^((d*3^k+1)/2))

lemma bigQ_law (j : Kind) {d k : ℕ} (hd : Odd d)
    {R : Type} [CommRing R] (f : E →+* R) (hf : f (bigQ j d k) = 0) :
    IsUnit (2:R) ∧
    ((2:R)^(d*3^k) = f w ∨
      ((2:R)^((d*3^k+1)/2))^2 = 2*2^(d*3^k) ∧
      (1+f w^2*2^(d*3^k)+f w*2^((d*3^k+1)/2) = 0 ∨
       1+f w^2*2^(d*3^k)-f w*2^((d*3^k+1)/2) = 0)) := by
  have ho := hd.mul ((show Odd (3:ℕ) by decide).pow (n:=k))
  have hpos := ho.pos
  have ht : (2:R) ∣ 2^(d*3^k) := dvd_pow_self _ hpos.ne'
  have hu : (2:R) ∣ 2^((d*3^k+1)/2) := dvd_pow_self _ (by omega)
  have ht' := dvd_mul_of_dvd_right ht (f w^2)
  have hu' := dvd_mul_of_dvd_right hu (f w)
  have heq : ((2:R)^((d*3^k+1)/2))^2 = 2*2^(d*3^k) := by
    obtain ⟨u,hu⟩ := ho
    rw [← pow_mul,show (d*3^k+1)/2*2 = d*3^k+1 by omega,pow_succ']
  cases j with
  | direct =>
    simp only [bigQ,qAt,map_sub,map_pow,map_ofNat,sub_eq_zero] at hf
    refine ⟨isUnit_of_dvd_one ?_,Or.inl hf⟩
    have hw : f w^3=1 := by rw [← map_pow, Reciprocity.cube_eq w_poly,map_one]
    rw [← hw, ← hf]
    exact ht.trans (dvd_pow_self _ (by decide : 3 ≠ 0))
  | plus =>
    simp only [bigQ,qAt,map_add,map_mul,map_pow,map_ofNat,map_one] at hf
    refine ⟨isUnit_of_dvd_one ?_, Or.inr ⟨heq,Or.inl hf⟩⟩
    rw [add_assoc] at hf
    exact (eq_neg_of_add_eq_zero_left hf).symm ▸ dvd_neg.mpr (dvd_add ht' hu')
  | minus =>
    simp only [bigQ,qAt,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one] at hf
    refine ⟨isUnit_of_dvd_one ?_, Or.inr ⟨heq,Or.inr hf⟩⟩
    rw [add_sub_assoc] at hf
    exact (eq_neg_of_add_eq_zero_left hf).symm ▸ dvd_neg.mpr (dvd_sub ht' hu')

theorem cube_mod_test {a b c k d : ℕ} {x y z h : ℤ} (pass : FirstDigitTest a b c k x y z)
    (j : Kind) (hd : Odd d) (hm : 4 * (d:ℤ) ∣ 560) (hh : (d:ℤ)*h ≡ 1 [ZMOD 3]) :
    ∃ r : E, bigQ j d k ∣ r^3 - C a b c x y z h := by
  let I := Ideal.span {bigQ j d k}
  let f := Ideal.Quotient.mk I
  have hf : f (bigQ j d k) = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_refl _)
  obtain ⟨hu,HT⟩ := bigQ_law j hd f hf
  have hw : f w^2 + f w + 1 = 0 := by
    simpa only [map_add,map_one,map_zero,map_pow] using congrArg f w_poly
  obtain ⟨u,hu'⟩ := hu
  obtain ⟨R,hR⟩ := pass d h hm hh u (f w) (2^((d*3^k+1)/2)) hu' hw HT
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective R
  refine ⟨r,(Ideal.Quotient.eq_zero_iff_dvd _ _).mp ?_⟩
  change f (r^3-C a b c x y z h) = 0
  change f r = R at hr
  simp only [C,map_sub,map_pow,map_add,map_mul,map_one,map_ofNat,hr,sub_eq_zero]
  exact hR

lemma pass_mod {a b c k : ℕ} {x y z : ℤ} (pass : FirstDigitTest a b c k x y z) :
    FirstDigitTest a b c k (x%3) (y%3) (z%3) := by
  intro d h hd hh R _ u w U hu hw hf
  have hr (m : ℤ) : m%3*h%3 = m*h%3 := by
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
  rw [hr,hr,hr]
  exact pass d h hd hh u w U hu hw hf

end BBM.Cubes.FirstDigit
