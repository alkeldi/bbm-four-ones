import BBM.Cubes.Reciprocity.Eisenstein
import Mathlib.FieldTheory.Finite.GaloisField

/-! The quadratic extension of the residue field at an inert prime. -/

namespace BBM.Cubes.Reciprocity.Eisenstein

namespace InertData

local instance : IsDomain E := domain
variable {q : ℕ} [hq : Fact q.Prime]

abbrev K (q : ℕ) [Fact q.Prime] := GaloisField q 2

noncomputable local instance : Fintype (K q) := Fintype.ofFinite _

lemma card_K : Fintype.card (K q) = q*q := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by decide : 2 ≠ 0), sq]

lemma four_le_sq : 4 ≤ q*q := Nat.mul_le_mul hq.out.two_le hq.out.two_le

omit hq in
lemma mod_three (h : q % 3 = 2) : (q*q) % 3 = 1 := by
  rw [Nat.mul_mod,h]

lemma d_ne : (q*q-1)/3 ≠ 0 := by
  have := four_le_sq (q:=q)
  omega

lemma exists_root (h : q % 3 = 2) :
    ∃ t : K q, t^2+t+1=0 ∧ t ≠ 1 := by
  classical
  let d := (q*q-1)/3
  have hlt : d < Nat.card (K q)ˣ := by
    rw [Nat.card_eq_fintype_card,Fintype.card_units,card_K]
    have := four_le_sq (q:=q)
    unfold d
    omega
  obtain ⟨u,hu⟩ := exists_pow_ne_one_of_isCyclic (show d ≠ 0 from d_ne) hlt
  have hne : (u : K q)^d ≠ 1 := by
    intro hh
    apply hu
    apply Units.ext
    simpa using hh
  have hd : ((u : K q)^d)^3 = 1 := by
    rw [← pow_mul, show d*3 = Fintype.card (K q)-1 by
      rw [card_K]; have := mod_three h; unfold d; omega]
    exact FiniteField.pow_card_sub_one_eq_one _ u.ne_zero
  refine ⟨_, ?_, hne⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination hd

noncomputable def t (h : q % 3 = 2) : K q := (exists_root h).choose

lemma t_eq (h : q % 3 = 2) : (t h)^2+t h+1=0 := (exists_root h).choose_spec.1
lemma t_ne (h : q % 3 = 2) : t h ≠ 1 := (exists_root h).choose_spec.2

noncomputable def red (h : q % 3 = 2) : E →+* K q :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1) (A := K q)
    ⟨t h, by simp only [neg_smul, one_smul]; linear_combination t_eq h⟩).toRingHom

lemma red_eval (h : q % 3 = 2) (x : E) :
    red h x = (x.re : K q) + x.im * t h := by
  change (x.re • (1 : K q)) + x.im • t h = _
  simp

lemma red_w (h : q % 3 = 2) : red h w = t h := by
  rw [red_eval]; simp [w]

lemma red_zero (h : q % 3 = 2) (x : E) : red h x = 0 ↔ (q:E) ∣ x := by
  constructor
  · rw [red_eval]
    intro hx
    have hxy := congrArg (frobenius (K q) q) hx
    rw [map_add,map_mul,map_intCast,map_intCast,map_zero] at hxy
    have hne : frobenius (K q) q (t h) ≠ t h := by
      change (t h)^q ≠ t h
      have ho : orderOf (t h) = 3 := orderOf_eq_prime (cube_eq (t_eq h)) (t_ne h)
      rw [← pow_mod_orderOf, ho, h]
      intro hh
      have hc := cube_eq (t_eq h)
      rw [show (3:ℕ)=2+1 by decide,pow_succ,hh,← pow_two,hh] at hc
      exact t_ne h hc
    have h0 : (x.im : K q) * (frobenius (K q) q (t h) - t h) = 0 := by
      linear_combination hxy - hx
    have hi := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne)
    rw [hi,zero_mul,add_zero] at hx
    obtain ⟨a,ha⟩ := (CharP.intCast_eq_zero_iff (K q) q _).mp hx
    obtain ⟨b,hb⟩ := (CharP.intCast_eq_zero_iff (K q) q _).mp hi
    exact ⟨⟨a,b⟩,by ext <;> simp [ha,hb]⟩
  · rintro ⟨a,rfl⟩
    rw [map_mul,map_natCast,CharP.cast_eq_zero,zero_mul]

lemma red_inj (h : q % 3 = 2) {x y : E} (hx : x^4=x) (hy : y^4=y)
    (he : red h x = red h y) : x = y :=
  roots_inj (red h) w_poly (by rw [red_w]; exact t_ne h) hx hy he

lemma lift_exists (h : q % 3 = 2) (x : E) :
    ∃ a : E, a ^ 4 = a ∧ red h a = (red h x)^((q*q-1)/3) := by
  classical
  let d := (q*q-1)/3
  have hh : ((red h x)^d)^4 = (red h x)^d := by
    have hd : d ≠ 0 := d_ne
    have hm := mod_three h
    rw [← pow_mul, show d * 4 = Fintype.card (K q) + (d - 1) by rw [card_K]; unfold d; omega,
      pow_add, FiniteField.pow_card]
    conv => rhs; rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
  have hw4 : w ^ 4 = w := by rw [show (4 : ℕ) = 3+1 by decide, pow_succ, cube_eq w_poly, one_mul]
  rcases roots (t_eq h) hh with e|e|e|e
  · exact ⟨0, by simp [← show d = (q*q-1)/3 from rfl,e]⟩
  · exact ⟨1, by simp [← show d = (q*q-1)/3 from rfl,e]⟩
  · exact ⟨w, hw4, by rw [red_w]; exact e.symm⟩
  · exact ⟨w^2, by rw [← pow_mul, mul_comm 2 4, pow_mul, hw4], by rw [map_pow,red_w]; exact e.symm⟩

end InertData
end BBM.Cubes.Reciprocity.Eisenstein
