import Mathlib

/-! A finite sieve on exponent classes, allowing repeated and zero classes.
    All finite checks are reduced in the Lean kernel. -/

namespace BBM
namespace Sieve

abbrev Triple := ℕ × ℕ × ℕ

def Hits (a b c m : ℕ) (ts : List Triple) : Prop :=
  ∃ x y z, [a,b,c].Perm [x,y,z] ∧ (x%m,y%m,z%m) ∈ ts

def good (n p : ℕ) : Prop :=
  2^n%p = 1 ∧ (p = 9 ∨ p = 27 ∨ p.Prime ∧ p%3 = 1)

def ok (p r : ℕ) : Bool :=
  if p == 9 || p == 27 then r == 0 || r%9 == 1 || r%9 == 8
  else r == 0 || r^(p/3)%p == 1

lemma cube_ok {p n : ℕ} (hp : good n p) (y : ℕ) : ok p (y^3%p) = true := by
  rcases hp.2 with rfl | rfl | ⟨hprime,hmod⟩
  · rw [Nat.pow_mod]
    exact (List.all_eq_true.mp (by decide +kernel :
      (List.range 9).all (fun i => ok 9 (i^3%9)) = true)) _ (List.mem_range.mpr (Nat.mod_lt y (by decide)))
  · rw [Nat.pow_mod]
    exact (List.all_eq_true.mp (by decide +kernel :
      (List.range 27).all (fun i => ok 27 (i^3%27)) = true)) _ (List.mem_range.mpr (Nat.mod_lt y (by decide)))
  · have h9 : p ≠ 9 := by omega
    have h27 : p ≠ 27 := by omega
    simp only [ok, beq_iff_eq, h9, h27, Bool.or_eq_true, false_or, if_false]
    have : Fact p.Prime := ⟨hprime⟩
    by_cases h : (y : ZMod p) = 0
    · left
      have hz : y^3 ≡ 0 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp [h]
      exact hz
    · right
      have ho : (y^3)^(p/3) ≡ 1 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow, ← pow_mul,
          show 3*(p/3) = p-1 by omega, ZMod.pow_card_sub_one_eq_one h, Nat.cast_one]
      rw [← Nat.pow_mod]
      exact (show (y^3)^(p/3)%p = 1%p from ho).trans (Nat.mod_eq_of_lt hprime.one_lt)

lemma period {p n : ℕ} (hp : good n p) (x : ℕ) : 2^x ≡ 2^(x%n) [MOD p] := by
  have hc : 2^n ≡ 1 [MOD p] := by
    have h : 1 < p := by rcases hp.2 with rfl | rfl | ⟨h,_⟩ <;> first | decide | exact h.one_lt
    exact hp.1.trans (Nat.mod_eq_of_lt h).symm
  have t := (hc.pow (x/n)).mul (Nat.ModEq.refl (2^(x%n)))
  rw [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at t
  exact t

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

/- For large exponent periods, first reduce by a certified Fermat period.
   The shorter of the two exponent representatives saves kernel work. -/
def short (p x : ℕ) : ℕ := if p == 9 || p == 27 then x else x%(p-1)

lemma shorten {p n : ℕ} (hp : good n p) (x : ℕ) :
    2^x ≡ 2^(short p x) [MOD p] := by
  unfold short
  split
  · exact Nat.ModEq.refl _
  · rename_i hn
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hn
    obtain ⟨hprime,hmod⟩ := (hp.2.resolve_left hn.1).resolve_left hn.2
    have : Fact p.Prime := ⟨hprime⟩
    have h2 : 2 < p := by have := hprime.one_lt; omega
    have hnz : (↑(2:ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have he : 2 ≡ 0 [MOD p] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero]
        exact hz
      have : 2%p = 0%p := he
      rw [Nat.mod_eq_of_lt h2, Nat.zero_mod] at this
      contradiction
    have he : 2^(p-1) ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
      exact ZMod.pow_card_sub_one_eq_one hnz
    exact period (n:=p-1) (p:=p)
      ⟨(show 2^(p-1)%p = 1%p from he).trans (Nat.mod_eq_of_lt hprime.one_lt), hp.2⟩ x

def scan (m k : ℕ) (ps : List ℕ) (src dst : List Triple) : Bool :=
  src.all fun t =>
    (List.range k).all fun i =>
      (List.range k).all fun j =>
        (List.range k).all fun l =>
          let x := t.1+m*i
          let y := t.2.1+m*j
          let z := t.2.2+m*l
          !(ps.all fun p => ok p ((1+2^(short p x)+2^(short p y)+2^(short p z))%p)) || inPerm dst x y z

lemma lift_idx {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (x : ℕ) :
    ∃ i ∈ List.range k, x%m + m*i = x%(m*k) := by
  refine ⟨x%(m*k)/m, List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hm).mpr ?_), ?_⟩
  · rw [mul_comm k m]
    exact Nat.mod_lt _ (mul_pos hm hk)
  · exact (congrArg (· + m*(x%(m*k)/m)) (Nat.mod_mod_of_dvd x (dvd_mul_right m k)).symm).trans
      (Nat.mod_add_div (x%(m*k)) m)

lemma step {a b c y m k : ℕ} {ps : List ℕ} {src dst : List Triple}
    (h : y^3 = 1+2^a+2^b+2^c) (old : Hits a b c m src)
    (hm : 0 < m) (hk : 0 < k) (good_ps : ∀ p ∈ ps, good (m*k) p)
    (verified : scan m k ps src dst = true) : Hits a b c (m*k) dst := by
  obtain ⟨x,u,z,perm,mem⟩ := old
  have eq : y^3 = 1+2^x+2^u+2^z := by
    have he := (perm.map (fun t => 2^t : ℕ → ℕ)).sum_eq
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at he
    omega
  obtain ⟨i,hi,ei⟩ := lift_idx hm hk x
  obtain ⟨j,hj,ej⟩ := lift_idx hm hk u
  obtain ⟨l,hl,el⟩ := lift_idx hm hk z
  have test : (ps.all fun p => ok p ((1+2^(short p (x%(m*k)))+2^(short p (u%(m*k)))+2^(short p (z%(m*k))))%p)) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    have g := good_ps p hp
    have per (w : ℕ) := (period g w).trans (shorten g (w%(m*k)))
    have he : (1+2^x+2^u+2^z)%p = (1+2^(short p (x%(m*k)))+2^(short p (u%(m*k)))+2^(short p (z%(m*k))))%p :=
      (((Nat.ModEq.refl 1).add (per x)).add (per u)).add (per z)
    rw [← he, ← eq]
    exact cube_ok g _
  unfold scan at verified
  have hv := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp verified _ mem) _ hi) _ hj) _ hl
  dsimp only at hv
  rw [ei,ej,el,test] at hv
  obtain ⟨x',u',z',p',m'⟩ := match_sound (x:=x) (y:=u) (z:=z) (n:=m*k) (ts:=dst) hv
  exact ⟨_,_,_,perm.trans p',m'⟩



set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

abbrev rows1 : List Triple := [(0,0,0)]

lemma at1 {a b c : ℕ} : Hits a b c 1 rows1 :=
  ⟨_,_,_, List.Perm.refl _, by simp [rows1, Nat.mod_one]⟩

abbrev rows6 : List Triple := [(0, 0, 5), (0, 1, 2), (0, 1, 5), (1, 3, 4), (1, 4, 4)]

private lemma check6 : scan 1 6 [7, 9] rows1 rows6 = true := by decide +kernel

lemma at6 {a b c y : ℕ} (h : y^3 = 1+2^a+2^b+2^c) : Hits a b c 6 rows6 := by
  refine step h at1 (by decide) (by decide) ?_ check6
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold good
  norm_num

abbrev rows12 : List Triple := [(0, 1, 2), (0, 1, 8), (0, 6, 11), (1, 3, 4), (1, 3, 10), (1, 5, 6), (1, 9, 10), (4, 4, 7), (4, 7, 10), (5, 6, 6), (6, 7, 11), (7, 9, 10)]

private lemma check12 : scan 6 2 [13] rows6 rows12 = true := by decide +kernel

lemma at12 {a b c y : ℕ} (h : y^3 = 1+2^a+2^b+2^c) : Hits a b c 12 rows12 := by
  refine step h (at6 h) (by decide) (by decide) ?_ check12
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold good
  norm_num

abbrev rows36 : List Triple := [(0, 1, 2), (0, 1, 20), (1, 3, 4), (1, 12, 32), (1, 33, 34), (10, 19, 28), (10, 28, 31), (20, 24, 25), (28, 31, 34)]

private lemma check36 : scan 12 3 [19, 27, 37, 73, 109] rows12 rows36 = true := by decide +kernel

lemma at36 {a b c y : ℕ} (h : y^3 = 1+2^a+2^b+2^c) : Hits a b c 36 rows36 := by
  refine step h (at12 h) (by decide) (by decide) ?_ check36
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold good
  norm_num

abbrev rows180 : List Triple := [(0, 1, 2), (0, 1, 92), (1, 3, 4), (1, 177, 178)]

private lemma check180 : scan 36 5 [31, 61, 151, 181, 331, 631, 1321] rows36 rows180 = true := by decide +kernel

lemma at180 {a b c y : ℕ} (h : y^3 = 1+2^a+2^b+2^c) : Hits a b c 180 rows180 := by
  refine step h (at36 h) (by decide) (by decide) ?_ check180
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold good
  norm_num

abbrev rows360 : List Triple := [(0, 1, 2), (0, 1, 182), (1, 3, 4), (1, 177, 178), (1, 183, 184), (1, 357, 358)]

private lemma check360 : scan 180 2 [241, 433] rows180 rows360 = true := by decide +kernel

lemma at360 {a b c y : ℕ} (h : y^3 = 1+2^a+2^b+2^c) : Hits a b c 360 rows360 := by
  refine step h (at180 h) (by decide) (by decide) ?_ check360
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold good
  norm_num
  decide +kernel

abbrev rows720 : List Triple := [(0, 1, 2), (0, 1, 362), (1, 3, 4), (1, 717, 718)]

private lemma check720 : scan 360 2 [97, 577, 673] rows360 rows720 = true := by decide +kernel

lemma at720 {a b c y : ℕ} (h : y^3 = 1+2^a+2^b+2^c) : Hits a b c 720 rows720 := by
  refine step h (at360 h) (by decide) (by decide) ?_ check720
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold good
  norm_num
  decide +kernel

abbrev rows5040 : List Triple := [(0, 1, 2), (0, 1, 2522), (1, 3, 4), (1, 5037, 5038)]

private lemma check5040 : scan 720 7 [43, 127, 211, 337, 421] rows720 rows5040 = true := by decide +kernel

lemma at5040 {a b c y : ℕ} (h : y^3 = 1+2^a+2^b+2^c) : Hits a b c 5040 rows5040 := by
  refine step h (at720 h) (by decide) (by decide) ?_ check5040
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold good
  norm_num
  decide +kernel

abbrev rows10080 : List Triple := [(0, 1, 2), (0, 1, 5042), (1, 3, 4), (1, 10077, 10078)]

private lemma check10080 : scan 5040 2 [193, 1153] rows5040 rows10080 = true := by decide +kernel

lemma at10080 {a b c y : ℕ} (h : y^3 = 1+2^a+2^b+2^c) : Hits a b c 10080 rows10080 := by
  refine step h (at5040 h) (by decide) (by decide) ?_ check10080
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const]
  unfold good
  norm_num
  decide +kernel

end Sieve

theorem centers {y a b c : ℕ} (h : y^3 = 1+2^a+2^b+2^c) :
    ∃ i j k, [a,b,c].Perm [i,j,k] ∧
      ((i%5040 = 0 ∧ j%5040 = 1 ∧ k%5040 = 2) ∨
       (i%5040 = 1 ∧ j%5040 = 3 ∧ k%5040 = 4) ∨
       (i%5040 = 1 ∧ j%5040 = 5037 ∧ k%5040 = 5038)) := by
  obtain ⟨i,j,k,perm,row⟩ := Sieve.at10080 h
  refine ⟨_,_,_,perm,?_⟩
  simp only [Sieve.rows10080, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at row
  rw [← Nat.mod_mod_of_dvd i (by decide : 5040 ∣ 10080),
      ← Nat.mod_mod_of_dvd j (by decide : 5040 ∣ 10080),
      ← Nat.mod_mod_of_dvd k (by decide : 5040 ∣ 10080)]
  rcases row with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;>
    rw [h1,h2,h3] <;> decide

end BBM
