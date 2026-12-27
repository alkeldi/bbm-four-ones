import BBM.Cubes.Reciprocity.InertGauss

/-! Cubic residue symbols at inert rational primes. The q² Frobenius
on the Gauss sum supplies reciprocity with a split Jacobi-sum prime. -/

namespace BBM.Cubes.Reciprocity.Eisenstein

open InertData
local instance : IsDomain E := domain

/-- The lifted Euler character on Eisenstein integers modulo an inert prime. -/
noncomputable def inert (q : ℕ) [Fact q.Prime] (h : q % 3 = 2) : E →*₀ E where
  toFun x := (lift_exists h x).choose
  map_zero' := red_inj h (lift_exists h 0).choose_spec.1 (by simp)
    (by rw [(lift_exists h 0).choose_spec.2, map_zero, zero_pow d_ne])
  map_one' := red_inj h (lift_exists h 1).choose_spec.1 (by simp)
    (by rw [(lift_exists h 1).choose_spec.2, map_one, one_pow])
  map_mul' x y := red_inj h (lift_exists h (x*y)).choose_spec.1
    (by rw [mul_pow,(lift_exists h x).choose_spec.1,(lift_exists h y).choose_spec.1])
    (by rw [(lift_exists h (x*y)).choose_spec.2, map_mul, mul_pow, map_mul,
      (lift_exists h x).choose_spec.2, (lift_exists h y).choose_spec.2])

variable {q : ℕ} [hq : Fact q.Prime] (h : q % 3 = 2)

theorem inert_four (x : E) : inert q h x ^ 4 = inert q h x :=
  (lift_exists h x).choose_spec.1

lemma inert_reduce (x : E) : red h (inert q h x) = (red h x)^((q*q-1)/3) :=
  (lift_exists h x).choose_spec.2

theorem inert_zero (x : E) : inert q h x = 0 ↔ (q:E) ∣ x := by
  rw [← red_zero h]
  constructor
  · intro hx
    by_contra hn
    exact pow_ne_zero ((q*q-1)/3) hn (by rw [← inert_reduce, hx, map_zero])
  · intro hx
    apply red_inj h (inert_four h x) (by simp)
    rw [inert_reduce,hx,zero_pow d_ne,map_zero]

theorem inert_add (x z : E) : inert q h (x+(q:E)*z) = inert q h x := by
  apply red_inj h (inert_four h _) (inert_four h _)
  rw [inert_reduce,inert_reduce,map_add,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,add_zero]

theorem inert_w : inert q h w = w^((q*q-1)/3) := by
  have hw : w^4 = w := by rw [show (4:ℕ)=3+1 by decide,pow_succ,cube_eq w_poly,one_mul]
  apply red_inj h (inert_four h _) (by rw [← pow_mul,mul_comm _ 4,pow_mul,hw])
  rw [inert_reduce,map_pow]

theorem inert_rat (n : ℤ) (hn : ¬(q:ℤ) ∣ n) : inert q h (n:E) = 1 := by
  apply red_inj h (inert_four h _) (by simp)
  rw [inert_reduce,map_intCast,map_one]
  have hc : (n : K q) ≠ 0 := mt (CharP.intCast_eq_zero_iff (K q) q n).mp hn
  have h1 : (n : K q)^(q-1)=1 := by
    apply mul_right_cancel₀ hc
    rw [← pow_succ, Nat.sub_add_cancel hq.out.pos, one_mul]
    exact map_intCast (frobenius (K q) q) n
  have hd : (q*q-1)/3 = (q-1)*((q+1)/3) := by
    have hh : (q-1)*((q+1)/3)*3 = q*q-1 := by
      rw [mul_assoc, show (q+1)/3*3 = q+1 by omega]
      have := hq.out.two_le
      rw [Nat.sub_mul, one_mul, mul_add, mul_one]
      omega
    conv => lhs; rw [← hh, Nat.mul_div_cancel _ (by decide : 0 < 3)]
  rw [hd,pow_mul,h1,one_pow]

theorem inert_split {p : ℕ} [hp : Fact p.Prime] (P : Cubic E p) :
    inert q h P.J = P.χ (q:ZMod p) := by
  have hpq : p ≠ q := by have := P.mod_three; omega
  have hp' : ¬(q:ℤ) ∣ (p:ℤ) := by
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hpq.symm
  have hrat : (p : K q)^((q*q-1)/3) = 1 := by
    have he := inert_reduce h (p:E)
    have ht : inert q h (p:E) = 1 := by simpa using inert_rat h p hp'
    rw [ht,map_one,map_natCast] at he
    exact he.symm
  have hc : P.χ.ringHomComp (red h) ≠ 1 := by
    intro he
    apply P.nontrivial
    ext x : 1
    have hx : (1 : MulChar (ZMod p) E) x = 1 := by
      rw [MulChar.one_apply]; exact x.isUnit
    rw [hx]
    apply red_inj h (P.char_four _) (by simp)
    rw [← MulChar.ringHomComp_apply,he,MulChar.one_apply,map_one]
    exact x.isUnit
  have h3 : P.χ.ringHomComp (red h) ^ 3 = 1 := by
    rw [MulChar.ringHomComp_pow,P.cube]; simp
  have ht := transfer_inert hpq h hc h3
  rw [Nat.cast_mul, MulChar.ringHomComp_apply, map_mul, map_mul, jacobiSum_ringHomComp,
    mul_pow, hrat, one_mul, ← Cubic.J] at ht
  have hu : IsUnit (q : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp.1 hq.1]
    exact hpq
  have hc3 : (red h (P.χ (q:ZMod p)))^3 = 1 := by
    rw [← map_pow, ← MulChar.pow_apply' _ (by decide : 3 ≠ 0), P.cube,
      MulChar.one_apply hu, map_one]
  apply red_inj h (inert_four h _) (P.char_four _)
  rw [inert_reduce]
  calc
    _ = (red h (P.χ (q:ZMod p)))^3 * (red h P.J)^((q*q-1)/3) := by rw [hc3,one_mul]
    _ = red h (P.χ (q:ZMod p)) * 1 := by rw [← ht]; ring
    _ = _ := mul_one _

end BBM.Cubes.Reciprocity.Eisenstein
