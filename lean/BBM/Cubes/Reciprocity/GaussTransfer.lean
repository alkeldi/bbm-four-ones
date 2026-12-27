import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic

/-!
Gauss-sum transfer for a pair of rational primes. The exponent-three case is a
short application of Mathlib's general Jacobi and Gauss sum identities.
-/

namespace BBM.Cubes.Reciprocity

open AddChar MulChar

lemma char_neg_one {F K : Type*} [Field F] [Field K]
    {χ : MulChar F K} (h3 : χ ^ 3 = 1) : χ (-1) = 1 := by
  have hv := congrArg (fun ψ : MulChar F K => ψ (-1)) h3
  change (χ ^ 3) (-1) = (1 : MulChar F K) (-1) at hv
  rw [pow_apply' _ (by decide : 3 ≠ 0), ← map_pow, show (-1 : F) ^ 3 = -1 by ring] at hv
  simpa [MulChar.one_apply] using hv

lemma transfer_char {F K : Type*} [Field F] [Fintype F] [Field K]
    (r : ℕ) [Fact r.Prime] [CharP K r]
    (hr : r % 3 = 1) (hu : IsUnit (r : F))
    (hn : (Fintype.card F : K) ≠ 0) {χ : MulChar F K}
    (hc : χ ≠ 1) (h3 : χ ^ 3 = 1) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    χ r * ((Fintype.card F : K) * jacobiSum χ χ) ^ ((r - 1) / 3) = 1 := by
  have ho : orderOf χ = 3 := orderOf_eq_prime h3 hc
  have he := gaussSum_pow_eq_prod_jacobiSum (χ := χ) (by omega) hψ
  rw [ho, char_neg_one h3, one_mul, show Finset.Ico 1 (3 - 1 : ℕ) = {1} by decide,
    Finset.prod_singleton, pow_one] at he
  have hd : r = 3 * ((r - 1) / 3) + 1 := by omega
  have hcr : χ ^ r = χ := by
    conv => lhs; rw [hd, pow_succ, pow_mul, h3, one_pow, one_mul]
  apply mul_right_cancel₀ (gaussSum_ne_zero_of_nontrivial hn hc hψ)
  rw [← he, mul_assoc, ← pow_mul, ← pow_succ, ← hd, one_mul, gaussSum_frob,
    hcr, AddChar.pow_mulShift]
  exact gaussSum_mulShift χ ψ hu.unit

theorem transfer_half {p r : ℕ} [hp : Fact p.Prime] [hr : Fact r.Prime]
    (hpr : p ≠ r) (hmod : r % 3 = 1)
    {χ : MulChar (ZMod p) (ZMod r)} (hc : χ ≠ 1) (h3 : χ ^ 3 = 1) :
    χ r * ((p : ZMod r) * jacobiSum χ χ) ^ ((r - 1) / 3) = 1 := by
  have hne : ringChar (ZMod r) ≠ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n, ZMod.ringChar_zmod_n]
    exact Ne.symm hpr
  let ψ := FiniteField.primitiveChar (ZMod p) (ZMod r) hne
  let K := CyclotomicField ψ.n (ZMod r)
  let ι := algebraMap (ZMod r) K
  have hchar : ringChar K = r :=
    (Algebra.ringChar_eq (ZMod r) K).symm.trans (ZMod.ringChar_zmod_n r)
  have hcp := ringChar.charP K
  rw [hchar] at hcp
  have hu : IsUnit (r : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp.1 hr.1]
    exact hpr
  have hn : (Fintype.card (ZMod p) : K) ≠ 0 := by
    rw [ZMod.card, Ne, CharP.cast_eq_zero_iff K r, Nat.prime_dvd_prime_iff_eq hr.1 hp.1]
    exact Ne.symm hpr
  have hc' : χ.ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff ι.injective).mpr hc
  have h3' : χ.ringHomComp ι ^ 3 = 1 := by rw [ringHomComp_pow, h3]; simp
  have he := transfer_char r hmod hu hn hc' h3' ψ.prim
  rw [ZMod.card, ringHomComp_apply, jacobiSum_ringHomComp] at he
  apply ι.injective
  rw [map_mul, map_pow, map_mul, map_natCast ι, map_one]
  exact he

end BBM.Cubes.Reciprocity

namespace BBM.Cubes.Reciprocity

/-- A cubic character lifted from a prime field, together with its reduction.
The kernel condition only concerns the three cube roots of unity and zero. -/
structure Cubic (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] where
  mod_three : p % 3 = 1
  χ : MulChar (ZMod p) R
  ev : R →+* ZMod p
  nontrivial : χ ≠ 1
  cube : χ ^ 3 = 1
  reduce (x : ZMod p) : ev (χ x) = x ^ ((p - 1) / 3)
  kernel (x : R) : x ^ 4 = x → ev x = 1 → x = 1

namespace Cubic
variable {R : Type*} [CommRing R] {p r : ℕ} [Fact p.Prime] [Fact r.Prime]

noncomputable def J (P : Cubic R p) : R := jacobiSum P.χ P.χ

lemma char_four (P : Cubic R p) (x : ZMod p) : P.χ x ^ 4 = P.χ x := by
  rw [← MulChar.pow_apply' _ (by decide : 4 ≠ 0), show (4 : ℕ) = 3 + 1 by decide,
    pow_succ, P.cube, one_mul]

lemma comp_nontrivial (P : Cubic R p) (T : Cubic R r) :
    P.χ.ringHomComp T.ev ≠ 1 := by
  intro h
  apply P.nontrivial
  ext x
  have ho : (1 : MulChar (ZMod p) R) x = 1 := by
    rw [MulChar.one_apply]; exact x.isUnit
  rw [ho]
  apply T.kernel _ (P.char_four x)
  rw [← MulChar.ringHomComp_apply, h, MulChar.one_apply]; exact x.isUnit

lemma paired (P : Cubic R p) (T : Cubic R r) (hpr : p ≠ r) :
    P.χ r * T.χ p * T.χ (T.ev P.J) = 1 := by
  have hc : P.χ.ringHomComp T.ev ^ 3 = 1 := by
    rw [MulChar.ringHomComp_pow, P.cube]; simp
  have ht := transfer_half hpr T.mod_three (P.comp_nontrivial T) hc
  rw [MulChar.ringHomComp_apply, jacobiSum_ringHomComp] at ht
  apply T.kernel
  · rw [mul_pow, mul_pow, P.char_four, T.char_four, T.char_four]
  · rw [map_mul, map_mul, T.reduce, T.reduce, mul_assoc, ← mul_pow]
    exact ht

theorem reciprocity (P : Cubic R p) (T : Cubic R r) (hpr : p ≠ r) :
    P.χ (P.ev T.J) = T.χ (T.ev P.J) := by
  have h := P.paired T hpr
  have h' := T.paired P (Ne.symm hpr)
  calc
    _ = (P.χ r * T.χ p * T.χ (T.ev P.J)) * P.χ (P.ev T.J) := by rw [h, one_mul]
    _ = (T.χ p * P.χ r * P.χ (P.ev T.J)) * T.χ (T.ev P.J) := by ring
    _ = _ := by rw [h', one_mul]

end Cubic
end BBM.Cubes.Reciprocity

namespace BBM.Cubes.Reciprocity.Cubic

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

theorem ev_J (P : Cubic R p) : P.ev P.J = 0 := by
  let d := (p - 1) / 3
  have hl : 2 * d < p - 1 := by
    have h := hp.out.two_le
    unfold d
    omega
  have ex (x : ZMod p) : x ^ d * (1-x) ^ d =
      ∑ i ∈ Finset.range (d + 1), x ^ (d+i) * ((-1)^i * (Nat.choose d i : ZMod p)) := by
    rw [show 1-x = -x+1 by ring, add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add, neg_eq_neg_one_mul x, mul_pow, one_pow]
    ring
  unfold J jacobiSum
  rw [map_sum]
  simp_rw [map_mul, P.reduce]
  change ∑ x : ZMod p, x ^ d * (1 - x) ^ d = 0
  simp_rw [ex]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  rw [← Finset.sum_mul, FiniteField.sum_pow_lt_card_sub_one, zero_mul]
  rw [ZMod.card]
  have := Finset.mem_range.mp hi
  omega

end BBM.Cubes.Reciprocity.Cubic

namespace BBM.Cubes.Reciprocity.Cubic

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

theorem norm_J (P : Cubic R p) (τ : R →+* R)
    (hτ : ∀ x, τ (P.χ x) = (P.χ⁻¹) x)
    {K : Type*} [Field K] [CharZero K] (ι : R →+* K) (hi : Function.Injective ι) :
    P.J * τ P.J = p := by
  have hc : P.χ.ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff hi).mpr P.nontrivial
  have hs : P.χ.ringHomComp ι * P.χ.ringHomComp ι ≠ 1 := by
    intro h
    have h3 : P.χ.ringHomComp ι ^ 3 = 1 := by
      rw [MulChar.ringHomComp_pow, P.cube]
      simp
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, pow_two, h, one_mul] at h3
    exact hc h3
  have hch : ringChar K ≠ ringChar (ZMod p) := by
    rw [ringChar.eq_zero, ZMod.ringChar_zmod_n]
    exact hp.out.ne_zero.symm
  have hm := jacobiSum_mul_jacobiSum_inv hch hc hc hs
  have he : P.χ.ringHomComp τ = P.χ⁻¹ := by
    ext x
    exact hτ x
  have he' : (P.χ.ringHomComp ι)⁻¹ = (P.χ⁻¹).ringHomComp ι := by
    ext x
    rw [MulChar.inv_apply', MulChar.ringHomComp_apply, MulChar.ringHomComp_apply,
      MulChar.inv_apply']
  rw [he', ← he, jacobiSum_ringHomComp, jacobiSum_ringHomComp,
    jacobiSum_ringHomComp, ZMod.card] at hm
  apply hi
  rw [map_mul, map_natCast]
  exact hm

end BBM.Cubes.Reciprocity.Cubic
