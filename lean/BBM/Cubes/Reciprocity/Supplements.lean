import BBM.Cubes.Reciprocity.Conjugate

/-! Reciprocity at the conjugate prime and the ramified-prime supplement.
The reduction to rational moduli uses the split and inert transfer laws. -/

namespace BBM.Cubes.Reciprocity.Eisenstein

local instance : IsDomain E := domain
variable {p : ℕ} [hp : Fact p.Prime]

namespace SuppData

lemma self_conjugate (P : Cubic E p) : splitC P (star P.J) = 1 := by
  let m : ℤ := P.J.re + P.J.re - P.J.im
  have hm : (m:E) = P.J + star P.J := by
    dsimp [m]
    ext <;> simp
    ring
  have h3 : ¬3 ∣ m := by
    have h := prim_iff.mp (prim_J P)
    simp only [QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg] at h
    unfold m
    omega
  have hn : (m : ZMod p) ≠ 0 := by
    rw [← map_intCast P.ev,hm,map_add,P.ev_J,zero_add]
    exact ev_star_J_ne_zero P
  have hd : (m:E) ∣ P.J^2 - ((-(p:ℤ):ℤ):E)*w^0 := by
    have hN : P.J * star P.J = (p:E) := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, J_norm, map_natCast]
    refine ⟨P.J,?_⟩
    rw [hm,Int.cast_neg,Int.cast_natCast,← hN,pow_zero]
    ring
  have hs := square P (-(p:ℤ)) 0 m h3 hn hd
  rw [splitC_apply,hm,map_add,P.ev_J,zero_add,← splitC_apply] at hs
  simp only [Nat.cast_zero,zero_mul,eps_zero] at hs
  have hh := four_cube (split_four P (star P.J)) (split_nonzero P _ (ev_star_J_ne_zero P))
  rw [show (3:ℕ)=2+1 by decide,pow_succ,hs,one_mul] at hh
  exact hh

lemma weight_identity {a b : ℤ} (ha : a%3=1) (hb : b%3=0) :
    (4 * weight ((a-2*b)^2))%3 = (2*weight ((a-b)^2)+weight a)%3 := by
  have h1 := weight_mul (a:=a-2*b) (b:=a-2*b) (by omega) (by omega)
  have h2 := weight_mul (a:=a-b) (b:=a-b) (by omega) (by omega)
  rw [sq,sq]
  unfold weight at *
  omega

end SuppData

theorem split_same (P T : Cubic E p) : splitC P T.J = splitC T P.J := by
  rcases J_unique P T with h|h
  · rw [splitC_apply,splitC_apply,h,P.ev_J,← h,T.ev_J,MulChar.map_zero,MulChar.map_zero]
  · have h' : P.J = star T.J := by rw [h,star_star]
    rw [h,SuppData.self_conjugate,h',SuppData.self_conjugate]

theorem split_lam (P : Cubic E p) : splitC P (1-w) = ε (weight (-P.J).re) := by
  let a := (-P.J).re
  let b := (-P.J).im
  let m := a-2*b
  let n := a-b
  obtain ⟨ha,hb⟩ : a%3=1 ∧ b%3=0 := prim_iff.mp (prim_J P)
  have hj : -P.J = (a:E)+(b:E)*w := by
    dsimp [a,b]
    ext <;> simp [w]
  have hj' : P.J = -((a:E)+(b:E)*w) := by rw [←hj,neg_neg]
  have hn : (n:E) = (a:E)-(b:E) := by rw [show n=a-b from rfl,Int.cast_sub]
  have hm : (m:E) = (a:E)-2*(b:E) := by
    unfold m
    push_cast
    rfl
  have hn' : (n:ZMod p) ≠ 0 := by
    have hid : star P.J = w^2 * P.J - (1-w^2)*(n:E) := by
      rw [hj',star_neg,star_add,star_mul,star_intCast,star_intCast,
        show star w = w^2 by decide +kernel,hn]
      linear_combination (b:E) * (cube_eq w_poly)
    intro hz
    apply ev_star_J_ne_zero P
    rw [hid,map_sub,map_mul,P.ev_J,map_mul,map_intCast,hz]
    ring
  have hm' : (m:ZMod p) = (n:ZMod p) * P.ev (1-w) := by
    have hid : (m:E) = (n:E)*(1-w)-w*P.J := by
      rw [hm,hn,hj']
      linear_combination -(b:E) * w_poly
    rw [← map_intCast P.ev,hid,map_sub,map_mul,map_mul,P.ev_J,map_intCast,mul_zero,sub_zero]
  have hmn : (m:ZMod p) ≠ 0 := by
    rw [hm',map_sub,map_one]
    exact mul_ne_zero hn' (sub_ne_zero.mpr (ev_w_ne P).symm)
  have hn2 : (n:E) ∣ P.J^2 - ((b^2:ℤ):E)*w^1 := by
    refine ⟨(a:E)+(b:E)*w+(b:E)*(1+w),?_⟩
    rw [hn,hj',Int.cast_pow]
    linear_combination (b:E)^2 * w_poly
  have hm2 : (m:E) ∣ P.J^2 - ((-3*b^2:ℤ):E)*w^2 := by
    refine ⟨(a:E)+(b:E)*w+(b:E)*(2+w),?_⟩
    rw [hm,hj']
    push_cast
    linear_combination 4*(b:E)^2 * w_poly
  have hn4 := SuppData.square P (b^2) 1 n (by unfold n; omega) hn' hn2
  have hm4 := SuppData.square P (-3*b^2) 2 m (by unfold m; omega) hmn hm2
  have hen : splitC P n = ε (2*weight (n^2)) := by
    rw [← split_four,show (4:ℕ)=2*2 by decide,pow_mul,hn4,eps_pow]
    norm_num
  have hem : splitC P m = ε (4*weight (m^2)) := by
    rw [← split_four,show (4:ℕ)=2*2 by decide,pow_mul,hm4,eps_pow]
    norm_num
    ring_nf
  apply mul_left_cancel₀ (SuppData.split_nonzero P (n:E) (by rw [map_intCast]; exact hn'))
  calc
    _ = splitC P m := by rw [split_cast,splitC_apply,split_cast,hm',map_mul]
    _ = _ := by
      rw [hem,hen,← eps_add]
      exact eps_eq (SuppData.weight_identity ha hb)

end BBM.Cubes.Reciprocity.Eisenstein
