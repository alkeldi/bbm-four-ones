import BBM.Cubes.SecondDigit.FactorData

/-! Match a primary generator certified by ordinary integers with the
negative Jacobi sum for the character at its specified root. -/

namespace BBM.Cubes.SecondDigit

open Reciprocity Reciprocity.Eisenstein
local instance : IsDomain E := domain

private theorem primary_unit {x : E} (hn : x.norm = 1) (hp : (3:E) ∣ x-1) : x = 1 := by
  rw [prim_iff] at hp
  rcases unit_cases hn with rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  all_goals exfalso; revert hp; decide +kernel

private theorem identify {p : ℕ} [hp : Fact p.Prime] (P : Cubic E p) {x : E}
    (h0 : P.ev x = 0) (hn : x.norm = (p:ℤ)) (hprim : (3:E) ∣ x-1) :
    x = -P.J := by
  obtain ⟨u,hu⟩ := neg_dvd.mpr (J_dvd P h0)
  rw [hu,map_mul,QuadraticAlgebra.norm_neg,J_norm] at hn
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hun : u.norm = 1 := mul_left_cancel₀ hp' (hn.trans (mul_one _).symm)
  rw [hu] at hprim
  rw [hu,primary_unit hun (prim_cancel (prim_J P) hprim),mul_one]

private theorem reduce_spec (f : Factor) (x : E) :
    (f.reduce x : ZMod f.p) = (x.re : ZMod f.p) + x.im * f.r := by
  rw [Factor.reduce, ZMod.intCast_mod]
  push_cast
  rfl

theorem Factor.lift {f : Factor} {d k i : ℕ} {A B : E}
    (h : f.Hit d k i) (hc : f.valid A B = true) (hp : f.p.Prime) :
    ∃ g : E →* E, Den f.gen g ∧
    g (A * (↑((2^(3^k))^d : ℕ) : E) + B) = w^i := by
  let _ : Fact f.p.Prime := ⟨hp⟩
  rw [Factor.valid, decide_eq_true_eq] at hc
  obtain ⟨_,hr,hr1,hg1,hg2,hgn,hgv,hA,hB⟩ := hc
  have hpoly : (f.r:ZMod f.p)^2 + f.r + 1 = 0 := by
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hr)
    push_cast at he
    exact he
  have hrne : (f.r:ZMod f.p) ≠ 1 := by
    intro h1
    apply hr1
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one] using h1)
  obtain ⟨P,hP⟩ := atRoot_character _ hpoly hrne
  have hv (x : E) : P.ev x = (f.reduce x : ZMod f.p) := by
    rw [hP, atRoot_eval, reduce_spec]
  have h0 : P.ev f.gen = 0 := by rw [hv, hgv, Int.cast_zero]
  have hgen := identify P h0 hgn (prim_iff.mpr ⟨hg1,hg2⟩)
  refine ⟨splitC P, hgen.symm ▸ Den.split P, ?_⟩
  apply roots_inj P.ev w_poly (ev_w_ne P) (split_four P _)
  · rw [← eps_nat]
    exact eps_four _
  · have e := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h.2
    rw [splitC_apply,P.reduce,map_add,map_mul,hv A,hv B,hA,hB,map_natCast,
      map_pow,hP,atRoot_w]
    push_cast at e ⊢
    exact e

end BBM.Cubes.SecondDigit
