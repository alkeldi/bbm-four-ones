import Cubes.Centers

/-! Reduce the original equation to the first nonzero base-three digit
of three signed shifts. The normalized root is a cube in every
commutative ring in which two is a unit, including the negative center. -/
namespace BBM.Direct

def Cubic (A B C : ℤ) : Prop :=
  ∀ {R : Type} [CommRing R] (u : Rˣ), (u:R) = 2 →
    ∃ z : R, z^3 = 1 + (↑(u^A) : R) + (↑(u^B) : R) + (↑(u^C) : R)

private lemma positive {y a b c : ℕ}
    (h : y^3 = 1+2^a+2^b+2^c) : Cubic a b c := by
  intro R _ u hu
  refine ⟨y, ?_⟩
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, hu]
  have eq := congrArg (fun n : ℕ => (n:R)) h
  push_cast at eq
  exact eq

private lemma translate {A B C : ℤ} (h : Cubic A B C) (ha : 3 ∣ A) :
    Cubic (B-A) (-A) (C-A) := by
  obtain ⟨p,rfl⟩ := ha
  intro R inst u hu
  obtain ⟨z,hz⟩ := h u hu
  refine ⟨z * (↑(u^(-p)) : R), ?_⟩
  have he : ((↑(u^(-p)) : R)) ^ 3 = (↑(u^(-(3*p))) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 2
    ring
  have hc : (↑(u^(3*p)) : R) * (↑(u^(-(3*p))) : R) = 1 := by
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [mul_pow, he, hz, sub_eq_add_neg, sub_eq_add_neg, zpow_add, zpow_add,
    Units.val_mul, Units.val_mul]
  linear_combination hc

/-- Strip common factors of 3 but keep all the factors of 560. -/
private lemma strip (a b c : ℤ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ j : ℕ, ∃ x y z : ℤ, a = 3^j*x ∧ b = 3^j*y ∧ c = 3^j*z ∧
      (¬ 3 ∣ x ∨ ¬ 3 ∣ y ∨ ¬ 3 ∣ z) := by
  by_cases hd : 3 ∣ a ∧ 3 ∣ b ∧ 3 ∣ c
  · obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩,⟨k,rfl⟩⟩ := hd
    obtain ⟨l,x,y,z,hx,hy,hz,hnz⟩ := strip i j k (by omega)
    exact ⟨l+1,x,y,z,by rw [hx,pow_succ]; ring,by rw [hy,pow_succ]; ring,
      by rw [hz,pow_succ]; ring,hnz⟩
  · exact ⟨0,a,b,c,by simp,by simp,by simp,by omega⟩
termination_by a.natAbs+b.natAbs+c.natAbs
decreasing_by omega

def Direction : Prop :=
  ∃ t v w : ℤ, ((t=0 ∧ v=1 ∧ w=2) ∨ (t=1 ∧ v=3 ∧ w=4)) ∧
  ∃ k : ℕ, 2 ≤ k ∧ ∃ x y z : ℤ, 560 ∣ x ∧ 560 ∣ y ∧ 560 ∣ z ∧
    (¬ 3 ∣ x ∨ ¬ 3 ∣ y ∨ ¬ 3 ∣ z) ∧ Cubic (t+3^k*x) (v+3^k*y) (w+3^k*z)

private theorem direction {A B C t v w : ℤ}
    (ht : (t=0 ∧ v=1 ∧ w=2) ∨ (t=1 ∧ v=3 ∧ w=4))
    (hc : Cubic A B C) (h1 : 5040 ∣ A-t) (h2 : 5040 ∣ B-v)
    (h3 : 5040 ∣ C-w) (hne : A ≠ t ∨ B ≠ v ∨ C ≠ w) : Direction := by
  obtain ⟨a,ha⟩ := h1
  obtain ⟨b,hb⟩ := h2
  obtain ⟨c,hd⟩ := h3
  obtain ⟨j,x,y,z,hx,hy,hz,hnz⟩ := strip a b c (by omega)
  refine ⟨t,v,w,ht,j+2,by omega,560*x,560*y,560*z,by simp,by simp,by simp,by omega,?_⟩
  rw [hx] at ha
  rw [hy] at hb
  rw [hz] at hd
  rw [pow_add, show t+3^j*3^2*(560*x) = A by linear_combination -ha,
    show v+3^j*3^2*(560*y) = B by linear_combination -hb,
    show w+3^j*3^2*(560*z) = C by linear_combination -hd]
  exact hc

/-- Any further cube forces a nonzero ternary departure from one of
two centers which must remain a cube in every ring with two invertible. -/
theorem first_step {y a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (h : y^3 = 1+2^a+2^b+2^c) :
    (y=3 ∧ a=1 ∧ b=3 ∧ c=4) ∨ Direction := by
  obtain ⟨i,j,k,hperm,hrow⟩ := BBM.centers h
  have hs := (hperm.map (fun n : ℕ => 2^n)).sum_eq
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  have he : y^3 = 1+2^i+2^j+2^k := by omega
  have hii := hperm.symm.subset (show i ∈ [i,j,k] by simp)
  have haa := hperm.subset (show a ∈ [a,b,c] by simp)
  have hbb := hperm.subset (show b ∈ [a,b,c] by simp)
  have hcc := hperm.subset (show c ∈ [a,b,c] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hii haa hbb hcc
  have hc : Cubic i j k := positive he
  rcases hrow with h0 | h1 | h2
  · right
    exact direction (t:=0) (v:=1) (w:=2) (by simp) hc (by omega) (by omega)
      (by omega) (by omega)
  · by_cases hsmall : i=1 ∧ j=3 ∧ k=4
    · obtain ⟨rfl,rfl,rfl⟩ := hsmall
      have hy : y=3 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp
        (show y^3 = 3^3 by rw [he]; decide)
      left; omega
    right
    exact direction (t:=1) (v:=3) (w:=4) (by simp) hc (by omega) (by omega)
      (by omega) (by omega)
  · right
    have hn : Cubic j k i := positive (show y^3 = 1+2^j+2^k+2^i by omega)
    exact direction (t:=1) (v:=3) (w:=4) (by simp) (translate hn (by omega)) (by omega)
      (by omega) (by omega) (by omega)

end BBM.Direct
