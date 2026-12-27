import BBM.Cubes.Reciprocity.CubeRoots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-! Eisenstein integers, the norm of a Jacobi sum and reduction at a split prime. -/

namespace BBM.Cubes.Reciprocity.Eisenstein

abbrev E := QuadraticAlgebra ℤ (-1) (-1)
def w : E := QuadraticAlgebra.omega

theorem w_poly : w ^ 2 + w + 1 = 0 := by decide +kernel

theorem n_pos (x : E) (hx : x ≠ 0) : 0 < x.norm := by
  rw [QuadraticAlgebra.norm_def]
  by_cases hi : x.im = 0
  · have hr : x.re ≠ 0 := by
      intro h
      apply hx
      ext <;> simp [h,hi]
    rw [hi]
    nlinarith [sq_pos_of_ne_zero hr]
  · nlinarith [sq_pos_of_ne_zero hi, sq_nonneg (2*x.re-x.im)]

local instance noZero : NoZeroDivisors E where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    by_contra! hz
    have ht := mul_pos (n_pos x hz.1) (n_pos y hz.2)
    rw [← map_mul, h, QuadraticAlgebra.norm_zero] at ht
    exact lt_irrefl _ ht

local instance domain : IsDomain E := NoZeroDivisors.to_isDomain E

variable {p : ℕ} [hp : Fact p.Prime]

theorem star_char (P : Cubic E p) (x : ZMod p) : star (P.χ x) = (P.χ⁻¹) x := by
  have hs : star (P.χ x) = P.χ x ^ 2 := by
    rcases roots w_poly (P.char_four x) with h|h|h|h
    · rw [h]; simp
    · rw [h]; simp
    · rw [h]; ext <;> norm_num [w, pow_two]
    · rw [h]; ext <;> norm_num [w, pow_two]
  rw [hs, ← MulChar.pow_apply' _ (by decide : 2 ≠ 0)]
  have he : P.χ ^ 2 = P.χ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    simpa [pow_succ] using P.cube
  rw [he]

theorem J_norm (P : Cubic E p) : P.J.norm = p := by
  have he := P.norm_J (starRingEnd E) (star_char P) (algebraMap E (FractionRing E))
    (IsFractionRing.injective _ _)
  change P.J * star P.J = (p : E) at he
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at he
  have hu := congrArg QuadraticAlgebra.re he
  simpa using hu

noncomputable def atRoot (t : ZMod p) (ht : t ^ 2 + t + 1 = 0) : E →+* ZMod p :=
  (QuadraticAlgebra.lift (R := ℤ) (a := -1) (b := -1) (A := ZMod p)
    ⟨t, by simp only [neg_smul, one_smul]; linear_combination ht⟩).toRingHom

lemma atRoot_eval (t : ZMod p) (ht : t ^ 2 + t + 1 = 0) (x : E) :
    atRoot t ht x = (x.re : ZMod p) + x.im * t := by
  change (x.re • (1 : ZMod p)) + x.im • t = _
  simp

lemma atRoot_w (t : ZMod p) (ht : t ^ 2 + t + 1 = 0) :
    atRoot t ht w = t := by rw [atRoot_eval]; simp [w]

theorem atRoot_character (t : ZMod p) (ht : t ^ 2 + t + 1 = 0) (h1 : t ≠ 1) :
    ∃ P : Cubic E p, P.ev = atRoot t ht := by
  have hc := cube_eq ht
  have hn : t ≠ 0 := by
    intro hz; rw [hz,zero_pow (by decide : 3 ≠ 0)] at hc; exact zero_ne_one hc
  have hd : 3 ∣ p - 1 := by
    rw [← orderOf_eq_prime hc h1]
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hn
  have hm : p % 3 = 1 := by have := hp.out.two_le; omega
  exact exists_cubic hm (atRoot t ht) w_poly (by rw [atRoot_w]; exact h1)

end BBM.Cubes.Reciprocity.Eisenstein

namespace BBM.Cubes.Reciprocity.Eisenstein

local instance domain' : IsDomain E := domain
variable {p : ℕ} [hp : Fact p.Prime]

lemma ev_eval (P : Cubic E p) (x : E) :
    P.ev x = x.re + x.im * P.ev w := by
  have he : x = (x.re : E) + (x.im : E) * w := by
    ext <;> simp [w]
  conv => lhs; rw [he, map_add, map_mul, map_intCast, map_intCast]

lemma ev_w_ne (P : Cubic E p) : P.ev w ≠ 1 := by
  intro h
  have he := P.kernel w (by rw [show (4 : ℕ) = 3+1 by decide, pow_succ, cube_eq w_poly, one_mul]) h
  exact (by decide +kernel : w ≠ 1) he

lemma val_neq (P : Cubic E p) : P.ev w ^ 2 ≠ P.ev w := by
  have hc : P.ev w ^ 3 = 1 := by rw [← map_pow,cube_eq w_poly,map_one]
  intro h
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, h, ← pow_two, h] at hc
  exact ev_w_ne P hc

lemma both_zero (P : Cubic E p) {x : E} (hx : P.ev x = 0) (hy : P.ev (star x) = 0) :
    (p : E) ∣ x := by
  have he : P.ev (star x) = x.re + x.im * P.ev w ^ 2 := by
    have ha : star x = (x.re : E) + (x.im : E) * w ^ 2 := by
      ext <;> simp [w,pow_two]
    conv => lhs; rw [ha,map_add,map_mul,map_intCast,map_intCast,map_pow]
  rw [ev_eval] at hx
  rw [he] at hy
  have h0 : (x.im : ZMod p) * (P.ev w ^ 2 - P.ev w) = 0 := by
    linear_combination hy - hx
  have hi := (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (val_neq P))
  rw [hi,zero_mul,add_zero] at hx
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  exact ⟨⟨a,b⟩,by ext <;> simp [ha,hb]⟩

theorem J_dvd (P : Cubic E p) {x : E} (hx : P.ev x = 0) : P.J ∣ x := by
  have he : (p : E) ∣ x * star P.J := by
    apply both_zero P
    · rw [map_mul,hx,zero_mul]
    · rw [star_mul, star_star, map_mul, P.ev_J, zero_mul]
  obtain ⟨a,ha⟩ := he
  refine ⟨a, ?_⟩
  have hm : P.J * star P.J = (p : E) := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, J_norm, map_natCast]
  apply mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p : E) ≠ 0)
  calc
    _ = P.J * (x * star P.J) := by rw [← hm]; ring
    _ = _ := by rw [ha]; ring

theorem unit_cases {x : E} (h : x.norm = 1) :
    x = 1 ∨ x = -1 ∨ x = w ∨ x = -w ∨ x = w^2 ∨ x = -w^2 := by
  obtain ⟨a,b⟩ := x
  change a*a+(-1)*a*b-(-1)*b*b = 1 at h
  have ha : a ^ 2 < 2 := by nlinarith [sq_nonneg (2*b-a)]
  have hb : b ^ 2 < 2 := by nlinarith [sq_nonneg (2*a-b)]
  have ha' : -1 ≤ a := by by_contra! h'; nlinarith
  have hb' : -1 ≤ b := by by_contra! h'; nlinarith
  have ha'' : a ≤ 1 := by by_contra! h'; nlinarith
  have hb'' : b ≤ 1 := by by_contra! h'; nlinarith
  interval_cases a <;> interval_cases b <;> first | decide +kernel | norm_num at h

end BBM.Cubes.Reciprocity.Eisenstein
