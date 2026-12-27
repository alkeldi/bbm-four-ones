import BBM.Cubes.Reciprocity.CubicTests
import BBM.Cubes.Reciprocity.Inert

/-! Powers of the cube root of unity and identities for the prime characters. -/

namespace BBM.Cubes.Reciprocity.Eisenstein

local instance : IsDomain E := domain

lemma eps_eq {m n : ℤ} (h : m % 3 = n % 3) : ε m = ε n := by
  unfold ε
  rw [h]

lemma eps_nat (n : ℕ) : ε n = w^n := by
  unfold ε
  rw [show ((n:ℤ)%3).toNat = n%3 by omega]
  conv => rhs; rw [← Nat.mod_add_div n 3,pow_add,pow_mul,cube_eq w_poly,one_pow,mul_one]

lemma eps_add (a b : ℤ) : ε (a+b) = ε a * ε b := by
  calc
    _ = ε (↑((a%3).toNat + (b%3).toNat) : ℤ) := eps_eq (by omega)
    _ = _ := by rw [eps_nat,pow_add]; rfl

lemma eps_pow (a : ℤ) (n : ℕ) : ε a ^ n = ε (n*a) := by
  induction n with
  | zero => simp [ε]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul,one_mul,eps_add]

@[simp] lemma eps_zero : ε 0 = 1 := by decide +kernel

lemma eps_four (i : ℤ) : ε i ^ 4 = ε i := by rw [eps_pow]; apply eps_eq; omega

lemma weights_mod {x y : E} (h : (9:E) ∣ x-y) :
    weight x.norm ≡ weight y.norm [ZMOD 3] ∧ weight x.re ≡ weight y.re [ZMOD 3] := by
  obtain ⟨z,hz⟩ := h
  have he : x = y + 9*z := by rw [← hz]; ring
  have hr : (9:ℤ) ∣ x.re - y.re := by
    exact ⟨z.re,by rw [he]; simp [show (9:E).re = 9 by rfl, show (9:E).im = 0 by rfl]⟩
  have hn : (9:ℤ) ∣ x.norm - y.norm := by
    refine ⟨z.re*(2*y.re-y.im)+z.im*(2*y.im-y.re)+9*z.norm, ?_⟩
    rw [he]
    simp [QuadraticAlgebra.norm_def,show (9:E).re = 9 by rfl,show (9:E).im = 0 by rfl]
    ring
  unfold Int.ModEq weight
  omega

lemma weight_mul {a b : ℤ} (ha : a%3=1) (hb : b%3=1) :
    weight (a*b) % 3 = (weight a + weight b)%3 := by
  have h : a*b = 1 + 3*(a/3+b/3) + 9*(a/3*(b/3)) := by
    calc
      _ = (1+3*(a/3))*(1+3*(b/3)) := congrArg₂ (· * ·) (by omega) (by omega)
      _ = _ := by ring
  unfold weight
  omega

lemma sq_mod {m : ℤ} (hm : ¬3 ∣ m) : m^2 % 3 = 1 := by
  rw [pow_two,Int.mul_emod]
  rcases show m%3=1 ∨ m%3=2 by omega with h|h <;> rw [h] <;> decide

lemma w_power (n : ℕ) (h : 1 ≤ n) :
    w ^ ((n-1)/3) = ε (weight n) := by
  rw [←eps_nat]; apply eps_eq; unfold weight; omega

lemma neg_one_char (f : E →* E) (h : ∀ x, f x ^ 4 = f x) : f (-1) = 1 := by
  rw [←h,←map_pow,show (-1:E)^4=1 by norm_num,map_one]

lemma neg_char (f : E →* E) (h : ∀ x, f x ^ 4 = f x) (x : E) : f (-x) = f x := by
  rw [←neg_one_mul x,map_mul,neg_one_char f h,one_mul]

lemma four_cube {x : E} (h : x^4 = x) (hx : x ≠ 0) : x^3 = 1 := by
  apply mul_right_cancel₀ hx
  rw [one_mul,←pow_succ,h]

lemma cast_dvd {m : ℤ} {x : E} : (m:E) ∣ x ↔ m ∣ x.re ∧ m ∣ x.im := by
  constructor
  · rintro ⟨z,rfl⟩
    simp
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨⟨a,b⟩,by ext <;> simp [ha,hb]⟩

lemma prim_iff {x : E} : (3:E) ∣ x - 1 ↔ x.re%3=1 ∧ x.im%3=0 := by
  rw [←show ((3:ℤ):E)=3 by norm_num,cast_dvd]
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one]
  omega

lemma prim_norm {x : E} (h : (3:E) ∣ x-1) : x.norm%3=1 := by
  obtain ⟨hr,hi⟩ := prim_iff.mp h
  rw [QuadraticAlgebra.norm_def]
  have h : (3:ℤ) ∣ x.re*x.re+(-1)*x.re*x.im-(-1)*x.im*x.im-1 := by
    have hr' : (3:ℤ) ∣ x.re-1 := by omega
    have hi' : (3:ℤ) ∣ x.im := by omega
    rw [show x.re*x.re+(-1)*x.re*x.im-(-1)*x.im*x.im-1 =
      (x.re-1)*(x.re+1) + x.im*(x.im-x.re) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hr' (x.re+1)) (dvd_mul_of_dvd_left hi' (x.im-x.re))
  omega

lemma prim_mul {x y : E} (hx : (3:E) ∣ x-1) (hy : (3:E) ∣ y-1) : (3:E) ∣ x*y-1 := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx _) hy

lemma prim_cancel {x y : E} (hx : (3:E) ∣ x-1) (h : (3:E) ∣ x*y-1) : (3:E) ∣ y-1 := by
  rw [show y-1 = x*y-1-(x-1)*y by ring]
  exact dvd_sub h (dvd_mul_of_dvd_left hx _)

variable {p : ℕ} [hp : Fact p.Prime]

lemma splitC_apply (P : Cubic E p) (x : E) : splitC P x = P.χ (P.ev x) := rfl

lemma split_four (P : Cubic E p) (x : E) : splitC P x ^ 4 = splitC P x :=
  P.char_four _

lemma split_w (P : Cubic E p) : splitC P w = ε (weight p) := by
  rw [←w_power p hp.out.pos]
  apply roots_inj P.ev w_poly (ev_w_ne P) (split_four P _)
  · rw [w_power p hp.out.pos]; exact eps_four _
  · rw [splitC_apply,P.reduce,map_pow]

lemma split_congr (P : Cubic E p) {x y : E} (h : P.J ∣ x-y) :
    splitC P x = splitC P y := by
  obtain ⟨z,hz⟩ := h
  have he := congrArg P.ev hz
  rw [map_sub,map_mul,P.ev_J,zero_mul,sub_eq_zero] at he
  rw [splitC_apply,splitC_apply,he]

lemma split_cast (P : Cubic E p) (m : ℤ) : splitC P m = P.χ (m:ZMod p) := by
  rw [splitC_apply,map_intCast]

lemma prim_J (P : Cubic E p) : (3:E) ∣ -P.J-1 := by
  rw [show -P.J-1=-(P.J+1) by ring]
  exact dvd_neg.mpr (J_primary P)

end BBM.Cubes.Reciprocity.Eisenstein
