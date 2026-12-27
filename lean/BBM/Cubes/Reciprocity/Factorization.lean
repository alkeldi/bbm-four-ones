import BBM.Cubes.Reciprocity.Products

/-! Construct a product character for every denominator congruent to 1 modulo 3. -/

namespace BBM.Cubes.Reciprocity.Eisenstein

local instance : IsDomain E := domain

lemma prim_unit {x : E} (h : (3:E) ∣ x-1) (hn : x.norm=1) : x=1 := by
  rcases unit_cases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  all_goals exact False.elim ((by decide +kernel : ¬ _) (prim_iff.mp h))

lemma norm_cast (x : E) : x * star x = (x.norm : E) := by
  rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  simp

lemma prime_piece {x : E} (h : (3:E) ∣ x-1) (hn : x.norm ≠ 1) :
    ∃ y f, Den y f ∧ y ∣ x ∧ 1 < y.norm := by
  have hx := prim_norm h
  have hp : 0 < x.norm := n_pos x (by intro e; rw [e,QuadraticAlgebra.norm_zero] at hx; omega)
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd (show x.norm.toNat ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp'⟩
  have hd' : (p:ℤ) ∣ x.norm := by
    have hh : (p:ℤ) ∣ (x.norm.toNat:ℤ) := by exact_mod_cast hd
    rwa [Int.toNat_of_nonneg hp.le] at hh
  have ht : p%3 ≠ 0 := by
    intro he
    have hh : (3:ℤ) ∣ x.norm := dvd_trans (by omega : (3:ℤ) ∣ p) hd'
    omega
  have hp2 := hp'.two_le
  rcases show p%3=1 ∨ p%3=2 by omega with h1|h2
  · obtain ⟨P,_⟩ := exists_split p h1
    have he : P.ev x * P.ev (star x) = 0 := by
      rw [←map_mul,norm_cast,map_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd'
    have hj : ∃ T : Cubic E p, T.J ∣ x := by
      rcases mul_eq_zero.mp he with e|e
      · exact ⟨P,J_dvd P e⟩
      obtain ⟨T,ht⟩ := other_split P
      obtain ⟨u,hu⟩ := J_dvd P e
      refine ⟨T,star u,?_⟩
      simpa [ht,mul_comm] using congrArg star hu
    obtain ⟨T,hT⟩ := hj
    exact ⟨_,_,Den.split T,neg_dvd.mpr hT,by rw [QuadraticAlgebra.norm_neg,J_norm]; omega⟩
  · have he : inert p h2 x * inert p h2 (star x) = 0 := by
      rw [←map_mul,norm_cast,inert_zero]
      exact_mod_cast (map_dvd (Int.castRingHom E) hd')
    have hdv : (p:E) ∣ x := by
      simp only [mul_eq_zero,inert_zero] at he
      rcases he with e|⟨u,hu⟩
      · exact e
      exact ⟨star u,by simpa [mul_comm] using congrArg star hu⟩
    refine ⟨_,_,Den.inertP h2,neg_dvd.mpr hdv,?_⟩
    rw [QuadraticAlgebra.norm_neg,QuadraticAlgebra.norm_natCast]
    nlinarith [show (2:ℤ) ≤ p by omega]

theorem exists_den (x : E) (h : (3:E) ∣ x-1) : ∃ f, Den x f := by
  by_cases hn : x.norm=1
  · rw [prim_unit h hn]; exact ⟨_,Den.one⟩
  obtain ⟨y,g,d,⟨z,rfl⟩,hy⟩ := prime_piece h hn
  have hz := prim_cancel d.primary h
  have hp : 0 < z.norm := by
    apply n_pos
    intro e
    have hr := prim_norm hz
    rw [e,QuadraticAlgebra.norm_zero] at hr
    omega
  obtain ⟨f,hf⟩ := exists_den z hz
  exact ⟨_,d.mul hf⟩
termination_by x.norm.toNat
decreasing_by
  subst x
  rw [map_mul]
  have hh : z.norm < y.norm*z.norm := by nlinarith
  omega

open Classical in
noncomputable def jac (x : E) : E →* E :=
  if h : (3:E) ∣ x-1 then (exists_den x h).choose else 1

lemma jac_den {x : E} (h : (3:E) ∣ x-1) : Den x (jac x) := by
  unfold jac
  rw [dif_pos h]
  exact (exists_den x h).choose_spec

end BBM.Cubes.Reciprocity.Eisenstein
