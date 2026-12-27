import BBM.Cubes.Reciprocity.GaussTransfer

/-! Detect cubic character values after mapping the cube roots of unity to a field. -/

namespace BBM.Cubes.Reciprocity

lemma cube_eq {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 + w + 1 = 0) :
    w ^ 3 = 1 := by
  linear_combination (w - 1) * hw

lemma roots {R : Type*} [CommRing R] [IsDomain R]
    {w : R} (hw : w ^ 2 + w + 1 = 0) {x : R} (hx : x ^ 4 = x) :
    x = 0 ∨ x = 1 ∨ x = w ∨ x = w ^ 2 := by
  have h : x * (x - 1) * (x - w) * (x - w ^ 2) = 0 := by
    linear_combination hx + (x * (x - 1)) * (cube_eq hw) - (x ^ 2 * (x - 1)) * hw
  simp only [mul_eq_zero, sub_eq_zero] at h
  tauto

lemma roots_inj {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    (f : R →+* K) {w : R} (hw : w ^ 2 + w + 1 = 0) (hne : f w ≠ 1)
    {x y : R} (hx : x ^ 4 = x) (hy : y ^ 4 = y) (he : f x = f y) : x = y := by
  have hc : f w ^ 3 = 1 := by rw [← map_pow, cube_eq hw, map_one]
  have h0 : f w ≠ 0 := by intro h; rw [h, zero_pow (by decide : 3 ≠ 0)] at hc; exact zero_ne_one hc
  have h2 : f w ^ 2 ≠ 1 := by
    intro h; rw [show (3 : ℕ) = 2+1 by decide, pow_succ, h, one_mul] at hc; exact hne hc
  have h3 : f w ^ 2 ≠ f w := by
    intro h; rw [pow_two] at h; exact hne (mul_left_cancel₀ h0 (h.trans (mul_one _).symm))
  have h4 := pow_ne_zero 2 h0
  rcases roots hw hx with rfl|rfl|rfl|rfl <;> rcases roots hw hy with rfl|rfl|rfl|rfl <;>
    simp only [map_zero, map_one, map_pow] at he <;> first | rfl | exfalso; solve_by_elim [Ne.symm, zero_ne_one]

lemma exists_cubic {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [hp : Fact p.Prime] (hmod : p % 3 = 1) (f : R →+* ZMod p)
    {w : R} (hw : w ^ 2 + w + 1 = 0) (hne : f w ≠ 1) :
    ∃ P : Cubic R p, P.ev = f := by
  let d := (p-1)/3
  have hp2 := hp.out.two_le
  have hd : d ≠ 0 := by unfold d; omega
  have hl : d < p - 1 := by unfold d; omega
  have hr : f w ^ 2 + f w + 1 = 0 := by
    simpa only [map_zero, map_pow, map_one, map_add] using congrArg f hw
  have hex (x : ZMod p) : ∃ a : R, a ^ 4 = a ∧ f a = x ^ d := by
    have hh : (x ^ d) ^ 4 = x ^ d := by
      rw [← pow_mul, show d * 4 = p + (d - 1) by unfold d; omega, pow_add, ZMod.pow_card]
      conv => rhs; rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    have hw4 : w ^ 4 = w := by rw [show (4 : ℕ) = 3+1 by decide, pow_succ, cube_eq hw, one_mul]
    rcases roots hr hh with h|h|h|h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
    · exact ⟨w, hw4,h.symm⟩
    · exact ⟨w^2, by rw [← pow_mul, mul_comm 2 4, pow_mul, hw4], by rw [map_pow,h]⟩
  choose c hc he using hex
  let χ : MulChar (ZMod p) R :=
    { toFun := c
      map_one' := roots_inj f hw hne (hc 1) (by simp : (1:R)^4=1) (by rw [he, one_pow, map_one])
      map_mul' := fun x y =>
        roots_inj f hw hne (hc (x*y)) (show (c x * c y)^4 = c x * c y by rw [mul_pow,hc,hc])
          (by rw [he,map_mul,he,he,mul_pow])
      map_nonunit' := by
        intro x hx
        have hz : x = 0 := by simpa [isUnit_iff_ne_zero] using hx
        exact roots_inj f hw hne (hc x) (by simp : (0:R)^4=0) (by rw [he,hz,zero_pow hd,map_zero]) }
  have hn : χ ≠ 1 := by
    intro hh
    have hcard : d < Nat.card (ZMod p)ˣ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
      exact hl
    obtain ⟨x,hx⟩ := exists_pow_ne_one_of_isCyclic hd hcard
    apply hx
    have hs : f (χ x) = (x : ZMod p) ^ d := he x
    rw [hh, MulChar.one_apply_coe, map_one] at hs
    apply Units.ext
    simpa using hs.symm
  have hc3 : χ ^ 3 = 1 := by
    ext x
    have h4 : χ x ^ 4 = χ x := hc x
    have hz := (x.isUnit.map χ).ne_zero
    rw [show (4 : ℕ) = 3+1 by decide, pow_succ] at h4
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    exact mul_right_cancel₀ hz (h4.trans (one_mul _).symm)
  refine ⟨⟨hmod, χ, f, hn, hc3, he, ?_⟩, rfl⟩
  intro x hx hh
  exact roots_inj f hw hne hx (by simp : (1:R)^4=1) (by rw [hh,map_one])

end BBM.Cubes.Reciprocity
