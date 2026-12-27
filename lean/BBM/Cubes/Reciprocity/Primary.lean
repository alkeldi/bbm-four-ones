import BBM.Cubes.Reciprocity.Eisenstein

/-!
Primary normalization of cubic Jacobi sums and the two reductions at a
rational prime congruent to one modulo three.
-/

namespace BBM.Cubes.Reciprocity.Eisenstein

local instance : IsDomain E := domain

variable {p : ℕ} [hp : Fact p.Prime]

lemma w_primitive : IsPrimitiveRoot w 3 := by
  have h : orderOf w = 3 := orderOf_eq_prime (cube_eq w_poly) (by decide +kernel)
  rw [← h]
  exact IsPrimitiveRoot.orderOf w

/-- The cubic Jacobi sum is congruent to -1 modulo 3. -/
theorem J_primary (P : Cubic E p) : (3 : E) ∣ P.J + 1 := by
  have hd : 3 ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card]
    have h := P.mod_three
    omega
  obtain ⟨z,_,hz⟩ := exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3)
    P.cube P.cube hd w_primitive
  unfold Cubic.J
  rw [hz, show (w - 1) ^ 2 = -3 * w by decide +kernel]
  exact ⟨-z*w,by ring⟩

/-- Each split prime admits a character lifted to the fixed Eisenstein ring. -/
theorem exists_split (p : ℕ) [hprime : Fact p.Prime] (hp : p % 3 = 1) :
    ∃ _P : Cubic E p, True := by
  let d := (p-1)/3
  have hp2 := hprime.out.two_le
  have hd : d ≠ 0 := by unfold d; omega
  have hcard : d < Nat.card (ZMod p)ˣ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ZMod.card]
    unfold d
    omega
  obtain ⟨x,hx⟩ := exists_pow_ne_one_of_isCyclic hd hcard
  let t := (x : ZMod p) ^ d
  have h1 : t ≠ 1 := by
    intro he
    apply hx
    apply Units.ext
    simpa using he
  have hc : t ^ 3 = 1 := by
    unfold t
    rw [← pow_mul, show d*3 = p-1 by unfold d; omega]
    exact ZMod.pow_card_sub_one_eq_one x.ne_zero
  have ht : t^2 + t + 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h1)
    linear_combination hc
  obtain ⟨P,_⟩ := atRoot_character t ht h1
  exact ⟨P,trivial⟩

/-- There are just two possible evaluations, interchanged by conjugation. -/
theorem ev_eq_or_star (P T : Cubic E p) :
    T.ev = P.ev ∨ T.ev = P.ev.comp (starRingEnd E) := by
  have hP : P.ev w^2 + P.ev w + 1 = 0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg P.ev w_poly
  have hT : T.ev w^2 + T.ev w + 1 = 0 := by
    simpa only [map_add,map_pow,map_one,map_zero] using congrArg T.ev w_poly
  have h : (T.ev w - P.ev w) * (T.ev w - P.ev w ^ 2) = 0 := by
    linear_combination hT - T.ev w * hP + cube_eq hP
  have he (f : E →+* ZMod p) (he : T.ev w = f w) : T.ev = f := by
    apply RingHom.ext
    intro x
    have hxx : x = (x.re : E) + (x.im : E) * w := by ext <;> simp [w]
    rw [hxx,map_add,map_mul,map_intCast,map_intCast,map_add,map_mul,map_intCast,
      map_intCast,he]
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (he _ (sub_eq_zero.mp h))
  · right
    apply he
    change T.ev w = P.ev (star w)
    rw [show star w = w ^ 2 by decide +kernel,map_pow]
    exact sub_eq_zero.mp h

lemma char_eq_of_ev_eq (P T : Cubic E p) (he : T.ev = P.ev) : T.χ = P.χ := by
  apply MulChar.ext'
  intro x
  apply roots_inj P.ev w_poly (ev_w_ne P) (T.char_four x) (P.char_four x)
  rw [P.reduce,← he,T.reduce]

lemma char_eq_of_ev_star (P T : Cubic E p)
    (he : T.ev = P.ev.comp (starRingEnd E)) :
    T.χ = P.χ.ringHomComp (starRingEnd E) := by
  apply MulChar.ext'
  intro x
  rw [MulChar.ringHomComp_apply]
  change T.χ x = star (P.χ x)
  apply roots_inj T.ev w_poly (ev_w_ne T) (T.char_four x)
  · rw [← star_pow,P.char_four]
  · rw [T.reduce,he]
    change _ = P.ev (star (star (P.χ x)))
    rw [star_star,P.reduce]

lemma J_eq_of_ev_star (P T : Cubic E p)
    (he : T.ev = P.ev.comp (starRingEnd E)) :
    T.J = star P.J := by
  unfold Cubic.J
  rw [char_eq_of_ev_star P T he,jacobiSum_ringHomComp]
  rfl

/-- The conjugate Jacobi sum occurs at the other split prime. -/
theorem other_split (P : Cubic E p) : ∃ T : Cubic E p, T.J = star P.J := by
  have hw : (P.ev.comp (starRingEnd E)) w ≠ 1 := by
    change P.ev (star w) ≠ 1
    intro h
    have he := P.kernel (star w) (by decide +kernel) h
    exact (by decide +kernel : star w ≠ 1) he
  obtain ⟨T,he⟩ := exists_cubic P.mod_three _ w_poly hw
  exact ⟨T,J_eq_of_ev_star P T he⟩

theorem J_unique (P T : Cubic E p) : T.J = P.J ∨ T.J = star P.J := by
  rcases ev_eq_or_star P T with h|h
  · left
    unfold Cubic.J
    rw [char_eq_of_ev_eq P T h]
  · exact Or.inr (J_eq_of_ev_star P T h)

lemma ev_star_J_ne_zero (P : Cubic E p) : P.ev (star P.J) ≠ 0 := by
  intro h
  have hd := map_dvd QuadraticAlgebra.norm (both_zero P P.ev_J h)
  rw [QuadraticAlgebra.norm_natCast,J_norm] at hd
  have hh : p ^ 2 ∣ p := by exact_mod_cast hd
  have hle := Nat.le_of_dvd hp.out.pos hh
  nlinarith [hp.out.two_le]

end BBM.Cubes.Reciprocity.Eisenstein
