import BBM.Cubes.DigitTests
import BBM.Cubes.SecondDigit.Multipliers
import BBM.Cubes.Reciprocity.Characters

/-! Transfer of the second ternary test to the Eisenstein polynomial.
Reduction modulo T³−w groups exponents by their residues modulo three. -/

namespace BBM.Cubes.SecondDigit

open Reciprocity.Eisenstein

theorem signed_base_cast (k d : ℕ) :
    (↑(signedBase k d) : E) =
      (if d%2=0 then -1 else 1) * (↑((2^(3^k))^d : ℕ) : E) := by
  rw [signed_value]
  push_cast
  rw [← pow_mul (2:E), Nat.mul_comm (3^k)]
  rcases Nat.even_or_odd d with h|h
  · rw [if_pos (Nat.even_iff.mp h),pow_succ,h.neg_one_pow,one_mul]
  · rw [if_neg (by have := Nat.odd_iff.mp h; omega),pow_succ,h.neg_one_pow,neg_mul_neg,one_mul]

private def inv9 (d : ℕ) := d^5%9

private theorem inv9_ok : ∀ d ∈ scales, d * inv9 d % 9 = 1 := by
  decide +kernel

private def piece (r j : ℕ) : E := if r%3 = j then w^(r/3) else 0

/-- Coefficient of T^j after reducing the lifted numerator modulo T³−w. -/
def coeff (x y z d j : ℕ) : E :=
  (if j=0 then 1 else 0) + 2^1*piece (x*inv9 d%9) j +
    2^3*piece (y*inv9 d%9) j + 2^4*piece (z*inv9 d%9) j

private lemma piece_eval {R : Type} [CommRing R] (f : E →+* R)
    {T : R} (ht : T^3=f w) (r : ℕ) :
    T^r = f (piece r 0) + f (piece r 1)*T + f (piece r 2)*T^2 := by
  have hr : T^r = f w ^ (r/3) * T ^ (r%3) := by
    rw [← ht,← pow_mul,← pow_add,Nat.div_add_mod]
  rw [hr]
  rcases show r%3=0 ∨ r%3=1 ∨ r%3=2 by omega with h|h|h <;> simp [piece,h]

private lemma poly_eval {R : Type} [CommRing R] (f : E →+* R) (T : E)
    (ht : f T ^ 3 = f w) (x y z d : ℕ) :
    f (coeff x y z d 0 + coeff x y z d 1*T + coeff x y z d 2*T^2) =
      1 + 2^1*f T^(((x:ℤ)*inv9 d%9).toNat) + 2^3*f T^(((y:ℤ)*inv9 d%9).toNat) +
        2^4*f T^(((z:ℤ)*inv9 d%9).toNat) := by
  have hi (a : ℕ) : ((a:ℤ)*inv9 d%9).toNat = a*inv9 d%9 := by
    rw [← Nat.cast_mul]
    omega
  rw [hi,hi,hi,piece_eval f ht (x*inv9 d%9),piece_eval f ht (y*inv9 d%9),
    piece_eval f ht (z*inv9 d%9)]
  simp only [coeff,if_true,if_false,show (1:ℕ)≠0 by decide,show (2:ℕ)≠0 by decide,
    map_add,map_mul,map_pow,map_ofNat,map_one,map_zero]
  ring

theorem poly_cube {x y z k d : ℕ} (h : SecondDigitTest 1 3 4 k (↑x) (↑y) (↑z))
    (hd : d ∈ scales) (hk : 2 ≤ k) :
    let T := (↑(signedBase k d) : E)
    CubeMod (coeff x y z d 0 + coeff x y z d 1*T + coeff x y z d 2*T^2) (T^3-w) := by
  intro T
  let I := Ideal.span {T^3-w}
  let f := Ideal.Quotient.mk I
  have hw : f w^2 + f w + 1 = 0 := by
    simpa only [map_add,map_one,map_zero,map_pow] using congrArg f w_poly
  have ht : f T^3 = f w := by
    have ht0 : f (T^3-w) = 0 := (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr (dvd_refl _)
    rwa [map_sub,map_pow,sub_eq_zero] at ht0
  have hv : f T = 2^(d*3^k) ∨ f T = -2^(d*3^k) := by
    unfold T
    rw [signed_base_cast]
    push_cast
    rw [map_mul,map_pow,map_pow,map_ofNat,← pow_mul, Nat.mul_comm (3^k)]
    split <;> simp
  have htwo : IsUnit (2 : E ⧸ I) := by
    apply isUnit_of_dvd_one
    rw [← Reciprocity.cube_eq hw,← ht]
    have hk' : 0 < (3:ℕ)^k := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hk)
    have hpos := Nat.mul_pos (scales_ok d hd).1 hk'
    have hdiv : (2 : E ⧸ I) ∣ f T := by
      rcases hv with ht'|ht' <;> rw [ht'] <;>
        first | exact dvd_pow_self _ hpos.ne' | exact dvd_neg.mpr (dvd_pow_self _ hpos.ne')
    exact dvd_trans hdiv (dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0))
      (dvd_pow_self _ (by decide : 3 ≠ 0)))
  obtain ⟨u,hu⟩ := htwo
  have hd' : 2*(d:ℤ) ∣ 560 := by exact_mod_cast (scales_ok d hd).2.1
  have hi : (d:ℤ)*inv9 d ≡ 1 [ZMOD 9] := by
    change ((d:ℤ)*inv9 d)%9 = 1
    exact_mod_cast inv9_ok d hd
  obtain ⟨R,hR⟩ := h d (inv9 d) hd' hi u (f w) (f T) hu hw hv ht
  obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective R
  refine ⟨r,(Ideal.Quotient.eq_zero_iff_dvd _ _).mp ?_⟩
  change f r = R at hr
  change f (r^3-(coeff x y z d 0 + coeff x y z d 1*T + coeff x y z d 2*T^2)) = 0
  rw [map_sub,map_pow,hr,poly_eval f T ht,hR,sub_self]

end BBM.Cubes.SecondDigit
