import BBM.Cubes.Reciprocity.Characters

/-! Conjugate split primes and the character of a rational integer. -/

namespace BBM.Cubes.Reciprocity.Eisenstein.SuppData

local instance : IsDomain E := domain

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma split_add (P : Cubic E p) (x z : E) :
    splitC P (x+(p:E)*z) = splitC P x := by
  rw [splitC_apply,splitC_apply,map_add,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,add_zero]

lemma split_nonzero (P : Cubic E p) (x : E) (hx : P.ev x ≠ 0) :
    splitC P x ≠ 0 := (isUnit_iff_ne_zero.mpr hx).map P.χ |>.ne_zero

lemma other (P : Cubic E p) : ∃ T : Cubic E p,
    T.ev = P.ev.comp (starRingEnd E) := by
  have hw : (P.ev.comp (starRingEnd E)) w ≠ 1 := by
    change P.ev (star w) ≠ 1
    intro h
    have he := P.kernel (star w) (by decide +kernel) h
    exact (by decide +kernel : star w ≠ 1) he
  exact exists_cubic P.mod_three _ w_poly hw

lemma product_rat (U V : Cubic E q) (he : V.ev = U.ev.comp (starRingEnd E)) (z : ℤ) :
    splitC U z * splitC V z = 0 ∨ splitC U z * splitC V z = 1 := by
  rw [split_cast,split_cast,char_eq_of_ev_star U V he,MulChar.ringHomComp_apply]
  change U.χ z * star (U.χ z) = 0 ∨ U.χ z * star (U.χ z) = 1
  rcases roots w_poly (U.char_four z) with h | h | h | h <;> rw [h] <;> decide +kernel

theorem rational_character (P : Cubic E p) (hq3 : q%3 ≠ 0) (hpq : p ≠ q) :
    ∃ D : E →* E, D P.J = splitC P q ∧ D w = ε (weight ((q:ℤ)^2)) ∧
      (∀ x z : E, D (x+(q:E)*z) = D x) ∧ (∀ z : ℤ, D z = 0 ∨ D z = 1) := by
  rcases show q%3=1 ∨ q%3=2 by omega with hs|hi
  · obtain ⟨U,_⟩ := exists_split q hs
    obtain ⟨V,he⟩ := other U
    refine ⟨splitC U * splitC V,?_,?_,?_,?_⟩
    · have ht : U.J * V.J = (q:E) := by
        rw [J_eq_of_ev_star U V he, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
          J_norm,map_natCast]
      have h1 : splitC U P.J = splitC P U.J := (P.reciprocity U hpq).symm
      have h2 : splitC V P.J = splitC P V.J := (P.reciprocity V hpq).symm
      rw [MonoidHom.mul_apply,h1,h2,← map_mul,ht]
    · rw [MonoidHom.mul_apply,split_w,split_w,← eps_add,sq]
      exact eps_eq (weight_mul (by omega) (by omega)).symm
    · intro x z
      rw [MonoidHom.mul_apply,split_add,split_add,MonoidHom.mul_apply]
    · exact product_rat U V he
  · refine ⟨(inert q hi).toMonoidHom, ?_, ?_, inert_add hi, ?_⟩
    · change inert q hi P.J = P.χ (P.ev q)
      rw [inert_split, map_natCast P.ev]
    · change inert q hi w = _
      rw [inert_w,w_power (q*q) (Nat.mul_pos hq.out.pos hq.out.pos),Nat.cast_mul,sq]
    · intro z
      by_cases hz : (q:ℤ) ∣ z
      · left
        apply (inert_zero hi _).mpr
        obtain ⟨a,ha⟩ := hz
        rw [ha,Int.cast_mul,Int.cast_natCast]
        exact dvd_mul_right _ _
      · exact .inr (inert_rat hi z hz)

end BBM.Cubes.Reciprocity.Eisenstein.SuppData

namespace BBM.Cubes.Reciprocity.Eisenstein.SuppData

local instance : IsDomain E := domain
variable {p : ℕ} [hp : Fact p.Prime]

theorem square_nat (P : Cubic E p) (z : ℤ) (j m : ℕ)
    (hm : ¬3 ∣ m) (hn : (m : ZMod p) ≠ 0) (hd : (m:E) ∣ P.J^2 - (z:E)*w^j) :
    splitC P m ^ 2 = ε ((j:ℤ)*weight ((m:ℤ)^2)) := by
  induction m using Nat.recOnMul with
  | zero => exact False.elim (hm (dvd_zero _))
  | one => simp [weight]
  | prime q hq =>
    have : Fact q.Prime := ⟨hq⟩
    have hpq : p ≠ q := by
      intro h
      apply hn
      rw [← h,CharP.cast_eq_zero]
    obtain ⟨D,hD,hw,ha,hz⟩ := rational_character P (q:=q) (by omega) hpq
    obtain ⟨r,hr⟩ := hd
    have he : splitC P q ^ 2 = D z * ε (↑j * weight ((q:ℤ)^2)) := by
      rw [← hD,← map_pow,sub_eq_iff_eq_add'.mp hr,ha,map_mul,map_pow,hw,eps_pow]
    rcases hz z with h|h
    · have hn' : splitC P q ≠ 0 := split_nonzero P _ (by rw [map_natCast]; exact hn)
      rw [h,zero_mul] at he
      exact False.elim (pow_ne_zero 2 hn' he)
    · rwa [h,one_mul] at he
  | mul a b ha hb =>
    rw [Nat.cast_mul] at hn hd ⊢
    have ha3 : ¬3 ∣ a := fun e => hm (dvd_mul_of_dvd_left e _)
    have hb3 : ¬3 ∣ b := fun e => hm (dvd_mul_of_dvd_right e _)
    have ha' := ha ha3 (left_ne_zero_of_mul hn) (dvd_trans (dvd_mul_right _ _) hd)
    have hb' := hb hb3 (right_ne_zero_of_mul hn) (dvd_trans (dvd_mul_left _ _) hd)
    rw [map_mul,mul_pow,ha',hb',← eps_add,← mul_add,Nat.cast_mul,mul_pow]
    apply eps_eq
    have h := weight_mul (sq_mod (m:=(a:ℤ)) (by omega)) (sq_mod (m:=(b:ℤ)) (by omega))
    rw [Int.mul_emod, Int.mul_emod (j:ℤ) (weight _),h]

theorem square (P : Cubic E p) (z : ℤ) (j : ℕ) (m : ℤ)
    (hm : ¬3 ∣ m) (hn : (m : ZMod p) ≠ 0) (hd : (m:E) ∣ P.J^2 - (z:E)*w^j) :
    splitC P m ^ 2 = ε ((j:ℤ)*weight (m^2)) := by
  rcases Int.natAbs_eq m with h|h
  · rw [h,Int.cast_natCast] at hd hn ⊢
    exact square_nat P z j _ (by omega) hn hd
  · rw [h,Int.cast_neg,Int.cast_natCast] at hd hn ⊢
    rw [neg_char _ (split_four P),neg_sq]
    exact square_nat P z j _ (by omega) (neg_ne_zero.mp hn) (neg_dvd.mp hd)

end BBM.Cubes.Reciprocity.Eisenstein.SuppData
