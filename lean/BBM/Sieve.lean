import Mathlib

/-!
# Lifting residue triples up to permutation

The cube sieve starts at modulus one. Each step lifts all three positions,
allowing repeated and zero residues.
-/

namespace BBM.Sieve

abbrev Triple := ℕ × ℕ × ℕ

def Hits (a b c m : ℕ) (ts : List Triple) : Prop :=
  ∃ x y z, [a,b,c].Perm [x,y,z] ∧ (x%m,y%m,z%m) ∈ ts

def inPerm (ts : List Triple) (x y z : ℕ) : Bool :=
  ts.contains (x,y,z) || ts.contains (x,z,y) || ts.contains (y,x,z) ||
  ts.contains (y,z,x) || ts.contains (z,x,y) || ts.contains (z,y,x)

lemma match_sound {ts : List Triple} {x y z n : ℕ}
    (h : inPerm ts (x%n) (y%n) (z%n) = true) : Hits x y z n ts := by
  have xy : [x,y,z].Perm [y,x,z] := List.Perm.swap _ _ _
  have yz : [x,y,z].Perm [x,z,y] := List.Perm.cons _ (List.Perm.swap _ _ _)
  have zx : [x,y,z].Perm [z,x,y] := yz.trans (List.Perm.swap _ _ _)
  simp only [inPerm, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (((((h|h)|h)|h)|h)|h)
  · exact ⟨_,_,_, List.Perm.refl _, h⟩
  · exact ⟨_,_,_, yz, h⟩
  · exact ⟨_,_,_, xy, h⟩
  · exact ⟨y,z,x, xy.trans (List.Perm.cons _ (List.Perm.swap _ _ _)), h⟩
  · exact ⟨_,_,_, zx, h⟩
  · exact ⟨z,y,x, zx.trans (List.Perm.cons _ (List.Perm.swap _ _ _)), h⟩

lemma lift_idx {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (x : ℕ) :
    ∃ i ∈ List.range k, x%m + m*i = x%(m*k) := by
  refine ⟨x%(m*k)/m, List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ?_), ?_⟩
  · rw [mul_comm k m]
    exact Nat.mod_lt _ (mul_pos hm hk)
  · exact (congrArg (· + m*(x%(m*k)/m)) (Nat.mod_mod_of_dvd x (dvd_mul_right m k)).symm).trans
      (Nat.mod_add_div (x%(m*k)) m)

abbrev rows1 : List Triple := [(0,0,0)]

lemma at1 {a b c : ℕ} : Hits a b c 1 rows1 :=
  ⟨_,_,_, List.Perm.refl _, by simp [rows1, Nat.mod_one]⟩

end BBM.Sieve
