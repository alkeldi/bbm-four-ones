import Mathlib

/-! Ternary departure moduli. The exponents are signed, so this applies also
after translating a negative center. All arithmetic takes place in any
commutative ring in which 2 is represented by the given unit. -/

namespace BBM.Cubes.MovingModuli

variable {R : Type*} [CommRing R] {u : Rˣ}

private theorem power {a k L d b p : ℕ} {h e : ℤ} {X : R}
    (hu : (u:R) = 2) (hp : p ≠ 0) (hX : X^p = 1)
    (hbase : ((2:R)^(d*3^k))^L = X^b)
    (hres : L*(d:ℤ)*h ≡ b [ZMOD (p:ℤ)]) (he : L*(d:ℤ) ∣ e) :
    (↑(u^((a:ℤ)+3^k*e)) : R) = 2^a * X^((e*h%(p:ℤ)).toNat) := by
  obtain ⟨z,rfl⟩ := he
  obtain ⟨v,hv⟩ := IsUnit.of_pow_eq_one hX hp
  subst X
  have hvp : v^(p:ℤ) = 1 := by
    apply Units.ext
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hX, Units.val_one]
  have h1 : u^(((d*3^k)*L:ℕ):ℤ) = v^(b:ℤ) := by
    apply Units.ext
    rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      hu, pow_mul, hbase]
  have h2 : (b:ℤ)*z ≡ L*(d:ℤ)*z*h [ZMOD (p:ℤ)] := by
    rw [show L*(d:ℤ)*z*h = L*(d:ℤ)*h*z by ring]
    exact hres.symm.mul_right z
  have h3 : v^((b:ℤ)*z) = v^((L*(d:ℤ)*z*h%(p:ℤ)).toNat) := by
    rw [zpow_eq_zpow_emod _ hvp, h2, ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp))]
  have heq : 3^k*(L*(d:ℤ)*z) = (((d*3^k)*L:ℕ):ℤ)*z := by push_cast; ring
  rw [zpow_add, zpow_natCast, heq, zpow_mul, h1, ← zpow_mul, h3,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hu]

theorem first_base {T U w : R} (hw : w^2+w+1=0)
    (ht : T = w ∨ (U^2 = 2*T ∧
      (1+w^2*T+w*U = 0 ∨ 1+w^2*T-w*U = 0))) : T^4 = w := by
  have hw3 : w^3 = 1 := by linear_combination (w-1) * hw
  rcases ht with rfl|⟨hu,ht⟩
  · rw [show 4 = 3+1 by rfl, pow_succ, hw3, one_mul]
  have hprod : (1+w^2*T+w*U)*(1+w^2*T-w*U) = 1 + w*T^2 := by
    linear_combination w*T^2*hw3 - w^2*hu
  have hx : 1 + w*T^2 = 0 := by
    rw [← hprod]
    rcases ht with h|h <;> simp [h]
  linear_combination (-(T^4) + w^2*T^2 + w) * hw3 + w^2 * (T^2-w^2) * hx

/-- The first digit for either split factor or the ordinary linear modulus. -/
theorem first {a b c k d : ℕ} {x y z h : ℤ} {r w U : R}
    (hu : (u:R) = 2) (hw : w^2+w+1 = 0)
    (ht : (2:R)^(d*3^k) = w ∨ (U^2 = 2*2^(d*3^k) ∧
      (1+w^2*2^(d*3^k)+w*U = 0 ∨ 1+w^2*2^(d*3^k)-w*U = 0)))
    (hh : (d:ℤ)*h ≡ 1 [ZMOD 3])
    (hx : 4*(d:ℤ) ∣ x) (hy : 4*(d:ℤ) ∣ y) (hz : 4*(d:ℤ) ∣ z)
    (hr : r^3 = 1 + (↑(u^((a:ℤ)+3^k*x)) : R) +
      (↑(u^((b:ℤ)+3^k*y)) : R) + (↑(u^((c:ℤ)+3^k*z)) : R)) :
    r^3 = 1 + 2^a*w^((x*h%3).toNat) + 2^b*w^((y*h%3).toNat) +
      2^c*w^((z*h%3).toNat) := by
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have ht' : ((2:R)^(d*3^k))^4 = w^1 := by rw [pow_one]; exact first_base hw ht
  have hres : 4*(d:ℤ)*h ≡ 1 [ZMOD 3] := by
    rw [mul_assoc]
    exact (hh.mul_left 4).trans (by decide)
  have he (a : ℕ) (e : ℤ) := power (a := a) (e := e) (k := k) (d := d) (p := 3) (h := h) hu (by decide) hw3 ht' hres
  rw [hr, he a x hx, he b y hy, he c z hz]
  norm_num

/-- The second digit. Either sign of T is allowed since all three powers
of T in the original expression have even integral exponents. -/
theorem second {a b c k d : ℕ} {x y z h : ℤ} {r w T : R}
    (hu : (u:R) = 2) (hw : w^2+w+1 = 0)
    (ht : T = 2^(d*3^k) ∨ T = -2^(d*3^k)) (hc : T^3 = w)
    (hh : (d:ℤ)*h ≡ 1 [ZMOD 9])
    (hx : 2*(d:ℤ) ∣ x) (hy : 2*(d:ℤ) ∣ y) (hz : 2*(d:ℤ) ∣ z)
    (hr : r^3 = 1 + (↑(u^((a:ℤ)+3^k*x)) : R) +
      (↑(u^((b:ℤ)+3^k*y)) : R) + (↑(u^((c:ℤ)+3^k*z)) : R)) :
    r^3 = 1 + 2^a*T^((x*h%9).toNat) + 2^b*T^((y*h%9).toNat) +
      2^c*T^((z*h%9).toNat) := by
  have ht9 : T^9 = 1 := by
    rw [show 9 = 3*3 by rfl, pow_mul, hc]
    linear_combination (w-1)*hw
  have ht' : ((2:R)^(d*3^k))^2 = T^2 := by
    rcases ht with rfl|rfl <;> ring
  have hres : 2*(d:ℤ)*h ≡ 2 [ZMOD 9] := by
    rw [mul_assoc]
    exact (hh.mul_left 2).trans (by decide)
  have he (a : ℕ) (e : ℤ) := power (a := a) (e := e) (k := k) (d := d) (p := 9) (h := h) hu (by decide) ht9 ht' hres
  rw [hr, he a x hx, he b y hy, he c z hz]
  norm_num

end BBM.Cubes.MovingModuli
