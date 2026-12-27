import BBM.Cubes.Reciprocity.Characters

/-! Extend prime characters to products of primary Eisenstein integers. -/

namespace BBM.Cubes.Reciprocity.Eisenstein

local instance : IsDomain E := domain

/-- A primary denominator together with a choice of its product character. -/
inductive Den : E → (E →* E) → Prop
| one : Den 1 1
| split {p : ℕ} [Fact p.Prime] (P : Cubic E p) : Den (-P.J) (splitC P)
| inertP {q : ℕ} [Fact q.Prime] (h : q%3=2) : Den (-(q:E)) (inert q h).toMonoidHom
| mul {x y : E} {f g : E →* E} : Den x f → Den y g → Den (x*y) (f*g)

variable {x y z : E} {f g : E →* E}

lemma Den.primary (d : Den x f) : (3:E) ∣ x-1 := by
  induction d with
  | one => simp
  | split P => exact prim_J P
  | inertP h => rw [prim_iff]; simp; omega
  | mul _ _ hi hj => exact prim_mul hi hj

lemma Den.four (d : Den x f) (a : E) : f a ^ 4 = f a := by
  induction d with
  | one => simp
  | split P => exact split_four P _
  | inertP h => exact inert_four h _
  | mul _ _ hi hj => rw [MonoidHom.mul_apply,mul_pow,hi,hj]

lemma Den.congr (d : Den x f) (h : x ∣ y-z) : f y = f z := by
  induction d with
  | one => rfl
  | split P => exact split_congr P (neg_dvd.mp h)
  | @inertP q _ hq =>
    obtain ⟨a,ha⟩ := neg_dvd.mp h
    rw [show y=z+(q:E)*a by linear_combination ha]
    exact inert_add hq z a
  | mul _ _ hi hj =>
    rw [MonoidHom.mul_apply,MonoidHom.mul_apply,hi (dvd_of_mul_right_dvd h),
      hj (dvd_of_mul_left_dvd h)]

lemma Den.cube {Q Q₀ C : E} {f : E →* E} (d : Den Q₀ f)
    (hd : Q₀ ∣ Q) (h : CubeMod C Q) : f C = 0 ∨ f C = 1 := by
  obtain ⟨r,hr⟩ := h
  have hh := d.congr (hd.trans hr)
  rw [← hh, map_pow]
  by_cases hz : f r = 0
  · left; rw [hz]; simp
  · exact Or.inr (four_cube (d.four _) hz)

lemma Den.wval (d : Den x f) : f w = ε (weight x.norm) := by
  induction d with
  | one => rw [map_one]; rfl
  | split P => rw [split_w,QuadraticAlgebra.norm_neg,J_norm]
  | @inertP q hq h =>
    change inert q h w = _
    rw [inert_w,w_power _ (Nat.mul_pos hq.out.pos hq.out.pos),
      QuadraticAlgebra.norm_neg,QuadraticAlgebra.norm_natCast,Nat.cast_mul,pow_two]
  | mul dx dy hi hj =>
    rw [MonoidHom.mul_apply,hi,hj,←eps_add,map_mul]
    exact eps_eq (weight_mul (prim_norm dx.primary) (prim_norm dy.primary)).symm

end BBM.Cubes.Reciprocity.Eisenstein
