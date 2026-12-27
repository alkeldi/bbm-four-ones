import BBM.Cubes.Reciprocity.InertBase

/-! Gauss-sum identities for the cubic character at an inert prime. -/

namespace BBM.Cubes.Reciprocity.Eisenstein.InertData

open AddChar MulChar

lemma transfer_square {F L : Type*} [Field F] [Fintype F] [Field L]
    (q : ℕ) [Fact q.Prime] [CharP L q]
    (h : q % 3 = 2) (hu : IsUnit ((q*q : ℕ) : F))
    (hn : (Fintype.card F : L) ≠ 0) {χ : MulChar F L}
    (hc : χ ≠ 1) (h3 : χ ^ 3 = 1) {ψ : AddChar F L} (hψ : ψ.IsPrimitive) :
    χ ((q*q : ℕ) : F) * ((Fintype.card F : L) * jacobiSum χ χ) ^ ((q*q - 1) / 3) = 1 := by
  have ho : orderOf χ = 3 := orderOf_eq_prime h3 hc
  have he := gaussSum_pow_eq_prod_jacobiSum (χ := χ) (by omega) hψ
  rw [ho, char_neg_one h3, one_mul, show Finset.Ico 1 (3 - 1 : ℕ) = {1} by decide,
    Finset.prod_singleton, pow_one] at he
  have hd : q*q = 3 * ((q*q - 1) / 3) + 1 := by have := mod_three h; omega
  have hcr : χ ^ (q*q) = χ := by
    rw [← pow_mod_orderOf, ho, mod_three h, pow_one]
  have hg : gaussSum χ ψ ^ (q*q) = gaussSum (χ ^ (q*q)) (ψ ^ (q*q)) := by
    rw [pow_mul, gaussSum_frob, gaussSum_frob, ← pow_mul, ← pow_mul]
  apply mul_right_cancel₀ (gaussSum_ne_zero_of_nontrivial hn hc hψ)
  rw [← he, mul_assoc, ← pow_mul, ← pow_succ, ← hd, one_mul, hg, hcr, AddChar.pow_mulShift]
  exact gaussSum_mulShift χ ψ hu.unit

variable {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]

theorem transfer_inert
    (hpq : p ≠ q) (h : q % 3 = 2)
    {χ : MulChar (ZMod p) (K q)} (hc : χ ≠ 1) (h3 : χ ^ 3 = 1) :
    χ ((q*q : ℕ) : ZMod p) * ((p : K q) * jacobiSum χ χ) ^ ((q*q - 1) / 3) = 1 := by
  have hne : ringChar (K q) ≠ ringChar (ZMod p) := by
    rw [ringChar.eq _ q, ZMod.ringChar_zmod_n]
    exact Ne.symm hpq
  let ψ := FiniteField.primitiveChar (ZMod p) (K q) hne
  let L := CyclotomicField ψ.n (K q)
  let ι := algebraMap (K q) L
  have hchar : ringChar L = q :=
    (Algebra.ringChar_eq (K q) L).symm.trans (ringChar.eq _ q)
  have hcp := ringChar.charP L
  rw [hchar] at hcp
  have hq' : IsUnit (q : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp.1 hq.1]
    exact hpq
  have hu : IsUnit ((q*q : ℕ) : ZMod p) := by rw [Nat.cast_mul]; exact hq'.mul hq'
  have hn : (Fintype.card (ZMod p) : L) ≠ 0 := by
    rw [ZMod.card, Ne, CharP.cast_eq_zero_iff L q, Nat.prime_dvd_prime_iff_eq hq.1 hp.1]
    exact Ne.symm hpq
  have hc' : χ.ringHomComp ι ≠ 1 := (MulChar.ringHomComp_ne_one_iff ι.injective).mpr hc
  have h3' : χ.ringHomComp ι ^ 3 = 1 := by rw [ringHomComp_pow, h3]; simp
  have he := transfer_square q h hu hn hc' h3' ψ.prim
  rw [ZMod.card, ringHomComp_apply, jacobiSum_ringHomComp] at he
  apply ι.injective
  rw [map_mul, map_pow, map_mul, map_natCast ι, map_one]
  exact he

end BBM.Cubes.Reciprocity.Eisenstein.InertData
