import Mathlib

/-!
# Lifting the exponents of an odd square

After fixing the smallest positive exponent, lift the two remaining positions
one digit at a time. A Jacobi symbol of −1 rules out a pair of residues.
If every nonzero pair of digits is excluded at every level, the positions
equal their prescribed integer representatives.
-/

namespace BBM.Squares.Lifting

/-! ## Congruences and the first nonzero digit -/

def rep (t : ℤ) (m : ℕ) : ℕ := (t % m).toNat

theorem rep_mod (t : ℤ) {m : ℕ} (hm : 0 < m) :
    (rep t m : ℤ) ≡ t [ZMOD (m:ℤ)] := by
  unfold rep Int.ModEq
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), Int.emod_emod]

theorem lift_digit {b t : ℤ} {m p : ℕ}
    (hp : 0 < p) (h : b ≡ t [ZMOD ↑m]) :
    ∃ i : ℕ, i < p ∧ b ≡ t + m*i [ZMOD ↑(m*p)] := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp h.symm
  have hr := rep_mod v hp
  refine ⟨rep v p, ?_, ?_⟩
  · unfold rep
    have := Int.emod_lt_of_pos v (show (0:ℤ)<p by omega)
    omega
  · obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp hr.symm
    apply Int.modEq_iff_dvd.mpr
    refine ⟨u,?_⟩
    push_cast
    rw [show b = t + ↑m * v by omega, show (rep v p:ℤ) = v+↑p*u by omega]
    ring

def Excluded (a m : ℕ) (B C : ℤ) : Prop :=
  ∃ q : ℕ, (2 : ZMod q)^m = 1 ∧
    jacobiSym ((1+2^a+2^(rep B m)+2^(rep C m) : ℕ) : ℤ) q = -1

theorem non_exclusion {a b c x m : ℕ} {B C : ℤ} (hm : 0 < m)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^c)
    (hb : (b:ℤ) ≡ B [ZMOD ↑m]) (hc : (c:ℤ) ≡ C [ZMOD ↑m]) :
    ¬ Excluded a m B C := by
  rintro ⟨q,hp,hj⟩
  have hb' := Int.natCast_modEq_iff.mp (hb.trans (rep_mod B hm).symm)
  have hc' := Int.natCast_modEq_iff.mp (hc.trans (rep_mod C hm).symm)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(x:ZMod q),?_⟩
  rw [← sq, ← Nat.cast_pow, hsq]
  push_cast
  rw [pow_eq_pow_of_modEq hb' hp, pow_eq_pow_of_modEq hc' hp]

def RejectStep (a m p : ℕ) (B C : ℤ) : Prop :=
  ∀ i j : ℕ, i < p → j < p → (i ≠ 0 ∨ j ≠ 0) →
    Excluded a (m*p) (B + m*i) (C + m*j)

theorem lift_step {x a b c m p : ℕ} {B C : ℤ} (hm : 0 < m) (hp : 1 < p)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^c)
    (hb : (b:ℤ) ≡ B [ZMOD ↑m]) (hc : (c:ℤ) ≡ C [ZMOD ↑m])
    (h : RejectStep a m p B C) :
    (b:ℤ) ≡ B [ZMOD ↑(m*p)] ∧ (c:ℤ) ≡ C [ZMOD ↑(m*p)] := by
  obtain ⟨i,hi,hb'⟩ := lift_digit (show 0<p by omega) hb
  obtain ⟨j,hj,hc'⟩ := lift_digit (show 0<p by omega) hc
  by_cases hh : i ≠ 0 ∨ j ≠ 0
  · exact False.elim (non_exclusion (Nat.mul_pos hm (by omega) : 0 < m*p) hsq hb' hc' (h i j hi hj hh))
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    simpa [hi0,hj0] using And.intro hb' hc'

def Levels (a m p : ℕ) (B C : ℤ) : Prop :=
  ∀ k : ℕ, RejectStep a (m*p^k) p B C

theorem limit_eq {b t : ℤ} {m p : ℕ} (hm : 0 < m) (hp : 1 < p)
    (h : ∀ k : ℕ, b ≡ t [ZMOD ↑(m*p^k)]) : b=t := by
  let k := (t-b).natAbs
  have lt : k < m*p^k :=
    lt_of_lt_of_le Nat.lt_two_pow_self
      ((Nat.pow_le_pow_left hp k).trans (Nat.le_mul_of_pos_left _ hm))
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (Int.modEq_iff_dvd.mp (h k)) (by rw [Int.natAbs_natCast]; exact lt))).symm

theorem rigid {x a b c m p : ℕ} {B C : ℤ} (hm : 0 < m) (hp : 1 < p)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^c)
    (hb : (b:ℤ) ≡ B [ZMOD ↑m]) (hc : (c:ℤ) ≡ C [ZMOD ↑m])
    (h : Levels a m p B C) : (b:ℤ) = B ∧ (c:ℤ) = C := by
  have all (k : ℕ) :
      (b:ℤ) ≡ B [ZMOD ↑(m*p^k)] ∧ (c:ℤ) ≡ C [ZMOD ↑(m*p^k)] := by
    induction k with
    | zero => simpa using And.intro hb hc
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact lift_step (Nat.mul_pos hm (pow_pos (by omega) _)) hp hsq ih.1 ih.2 (h k)
  exact ⟨limit_eq hm hp (fun k => (all k).1),limit_eq hm hp (fun k => (all k).2)⟩

theorem jacobi_of_prime_casts {n : ℕ} {x y : ℤ} (hn : 0 < n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → (x : ZMod p) = (y : ZMod p)) :
    jacobiSym x n = jacobiSym y n := by
  have hp : ∀ p ∈ n.primeFactorsList, p ≠ 0 :=
    fun _ hmem => (Nat.prime_of_mem_primeFactorsList hmem).ne_zero
  rw [← Nat.prod_primeFactorsList hn.ne', jacobiSym.list_prod_right hp,
    jacobiSym.list_prod_right hp]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hmem
  apply jacobiSym.mod_left'
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    (h p (Nat.prime_of_mem_primeFactorsList hmem) (Nat.dvd_of_mem_primeFactorsList hmem))

/-! ## Auxiliary prime tests for the initial lift

For each odd prime in the list, `2^5040` has order dividing `q`.
The test checks the possible pairs of shifts modulo `q`, allowing a
triangular range when the two shifts enter symmetrically.
-/

namespace PrimeSieve

def Valid (q : ℕ) (ps : List ℕ) : Prop :=
  ∀ p ∈ ps, p.Prime ∧ p%2 = 1 ∧ ((2^5040%p)^q)%p = 1

theorem period_test {q : ℕ} {ps : List ℕ}
    (h : ∀ p ∈ ps, p.Prime)
    (g : ∀ p ∈ ps, p%2 = 1 ∧ ((2^5040%p)^q)%p = 1) : Valid q ps :=
  fun p hp => ⟨h p hp, g p hp⟩

private def loop (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f k && loop f k

def check (rhs : ℕ → ℕ → ℕ → ℕ) (width : ℕ → ℕ → ℕ) (q : ℕ) (ps : List ℕ) : Bool :=
  loop (fun i => loop (fun j =>
    (i == 0 && j == 0) || ps.any (fun p =>
      decide (1 < ((rhs (2^5040%p) i j % p)^((p-1)/2)) % p))) (width q i)) q

private theorem loop_at {f : ℕ → Bool} {k i : ℕ} (h : loop f k) (hi : i < k) : f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [loop, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | hl
    · exact ih h.2 hl
    · exact hl.symm ▸ h.1

private theorem fermat {p s x : ℕ} (hp : p.Prime) (ho : p%2 = 1)
    (hs : Nat.ModEq p s (x^2)) : (s%p)^((p-1)/2)%p ≤ 1 := by
  have h := ((Nat.mod_modEq s p).trans hs).pow ((p-1)/2)
  rw [← pow_mul,show 2*((p-1)/2) = p-1 by omega] at h
  have hp2 := hp.two_le
  rcases Nat.coprime_or_dvd_of_prime hp x with hc|hd
  · have h₁ := h.trans (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm)
    unfold Nat.ModEq at h₁
    rw [h₁,Nat.mod_eq_of_lt (by omega : 1<p)]
  · have hd' : p ∣ x^(p-1) := dvd_pow hd (by omega)
    have h₀ := h.trans (Nat.modEq_zero_iff_dvd.mpr hd')
    rw [Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp h₀)]
    omega

private theorem period {p q : ℕ} (hp : p.Prime)
    (h : ((2^5040%p)^q)%p = 1) (a : ℕ) :
    Nat.ModEq p ((2^5040%p)^(a%q)) ((2^5040)^a) := by
  have h1 : Nat.ModEq p ((2^5040)^q) 1 := by
    refine ((Nat.mod_modEq (2^5040) p).pow q).symm.trans ?_
    unfold Nat.ModEq
    rw [h,Nat.mod_eq_of_lt hp.one_lt]
  have hr := (Nat.ModEq.refl ((2^5040)^(a%q)) (n:=p)).mul (h1.pow (a/q))
  rw [one_pow,mul_one,← pow_mul _ q (a/q),← pow_add,Nat.mod_add_div] at hr
  exact ((Nat.mod_modEq (2^5040) p).pow _).trans hr.symm

theorem lift {rhs : ℕ → ℕ → ℕ → ℕ} {width : ℕ → ℕ → ℕ}
    {x a b q : ℕ} {ps : List ℕ} (hq : 0 < q)
    (hv : Valid q ps) (hr : check rhs width q ps) (hs : x^2 = rhs (2^5040) a b)
    (hw : b%q < width q (a%q))
    (compat : ∀ p : ℕ, (∀ z : ℕ, Nat.ModEq p ((2^5040%p)^(z%q)) ((2^5040)^z)) →
      Nat.ModEq p (rhs (2^5040%p) (a%q) (b%q)) (rhs (2^5040) a b)) :
    q ∣ a ∧ q ∣ b := by
  unfold check at hr
  have r := loop_at hr (Nat.mod_lt a hq)
  have h := loop_at r hw
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at h
  rcases h with h|⟨p,hp,ht⟩
  · exact ⟨Nat.dvd_of_mod_eq_zero h.1,Nat.dvd_of_mod_eq_zero h.2⟩
  obtain ⟨hpr,hod,hper⟩ := hv p hp
  have he : Nat.ModEq p (rhs (2^5040%p) (a%q) (b%q)) (x^2) := by
    rw [hs]
    exact compat p (period hpr hper)
  exact (not_lt_of_ge (fermat hpr hod he) (of_decide_eq_true ht)).elim

theorem combine {m n B C : ℕ} (hc : Nat.Coprime m n)
    (h₁ : m ∣ B ∧ m ∣ C) (h₂ : n ∣ B ∧ n ∣ C) :
    m*n ∣ B ∧ m*n ∣ C :=
  ⟨hc.mul_dvd_of_dvd_of_dvd h₁.1 h₂.1,hc.mul_dvd_of_dvd_of_dvd h₁.2 h₂.2⟩

end PrimeSieve

/-! ## Ternary digits and the modulus T² − T + 1 -/

/-- Common period from the initial lift of the small exponents. -/
def H : ℕ := 1149129604657548554040

/-- The center (13, 13, −16) needs an extra factor of 71. -/
def period (a : ℕ) (B C : ℤ) : ℤ :=
  if a=13 ∧ B=13 ∧ C= -16 then 71*↑H else ↑H

def cycl (T : ℕ) := T^2+1-T

lemma cycl_odd {T : ℕ} (ht : T%2=0) : Odd (cycl T) := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) T
  have : T^2%2=0 := by rw [sq,Nat.mul_mod,ht]
  apply Nat.odd_iff.mpr
  unfold cycl
  omega

lemma relation (T : ℕ) :
    (T : ZMod (cycl T)) ^ 2 = T - 1 := by
  have h := ZMod.natCast_self (cycl T)
  change ((T^2+1-T:ℕ) : ZMod (cycl T)) = 0 at h
  have hh := Nat.le_self_pow (by decide : 2≠0) T
  rw [Nat.cast_sub (by omega : T ≤ T^2+1)] at h
  push_cast at h
  linear_combination h

lemma cycl_period (T : ℕ) : ((T:ZMod (cycl T)) ^ 2)^3 = 1 := by
  have h := relation T
  linear_combination ((T:ZMod (cycl T))^4 + T^3 - T - 1) * h

def twist (T r : ℕ) : ℤ :=
  if r = 0 then 1 else if r = 1 then (T : ℤ) - 1 else -(T:ℤ)

lemma reduce_twist (T h i : ℕ) :
    ((T:ZMod (cycl T)) ^ 2)^(h*i) = (twist T ((h*i)%3) : ZMod (cycl T)) := by
  rw [pow_eq_pow_mod (h*i) (cycl_period T)]
  have ht := relation T
  rcases (by omega : h*i%3=0 ∨ h*i%3=1 ∨ h*i%3=2) with e|e|e
  · simp [e,twist]
  · simp [e,twist,ht]
  · rw [e, ht]
    simp [twist]
    linear_combination ht

lemma period_three {m r h T : ℕ} (hm : m = r*2*h) (ht : T = 2^r) :
    (2 : ZMod (cycl T))^(m*3) = 1 := by
  have hx : (2: ZMod (cycl T))^r = T := by rw [ht]; push_cast; rfl
  rw [hm, show r*2*h*3 = r*2*3*h by ring, pow_mul, pow_mul, pow_mul, hx, cycl_period, one_pow]

lemma reindex {m r h T : ℕ} {B : ℤ} (hm : m = r*2*h) (ht : T = 2^r)
    (hm' : 0< m) (hb : -16≤B) (i : ℕ) :
    (2 : ZMod (cycl T))^16 * 2^(rep (B + m*i) (m*3)) =
      2^(16+B).toNat * (twist T (h*i%3) : ZMod (cycl T)) := by
  have hx : (2: ZMod (cycl T))^r = T := by rw [ht]; push_cast; rfl
  have he : 16 + rep (B + m*i) (m*3) ≡ (16+B).toNat + m*i [MOD m*3] := by
    apply Int.natCast_modEq_iff.mp
    push_cast
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ 16+B), add_assoc]
    exact (rep_mod _ (by omega : 0< m*3)).add_left _
  rw [← pow_add,pow_eq_pow_of_modEq he (period_three hm ht),pow_add,
    show m*i = r*(2*(h*i)) by rw [hm]; ring,pow_mul,hx,pow_mul,reduce_twist]

def numerator (a i j h T : ℕ) (B C : ℤ) : ℤ :=
  2^16 + 2^(16+a) + 2^(16+B).toNat * twist T (h*i%3) +
    2^(16+C).toNat * twist T (h*j%3)

theorem ternary_transfer {a m r h i j : ℕ} {B C : ℤ} (hm : m = r*2*h)
    (hm' : 0< m) (hb : -16≤B) (hc : -16≤C)
    (hj : jacobiSym (numerator a i j h (2^r) B C) (cycl (2^r)) = -1) :
    Excluded a (m*3) (B+m*i) (C+m*j) := by
  let T := 2^r
  have hr : r ≠ 0 := by rintro rfl; simp at hm; omega
  have heven : T%2=0 := by
    unfold T
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    rw [pow_succ]; omega
  have hunit : jacobiSym (2^16) (cycl T) = 1 := by
    rw [show (2:ℤ)^16=4^8 by decide, jacobiSym.pow_left,
      jacobiSym.at_four (cycl_odd heven),one_pow]
  refine ⟨cycl T, period_three hm rfl,?_⟩
  rw [← one_mul (jacobiSym _ _),← hunit,← jacobiSym.mul_left, hunit]
  refine Eq.trans (jacobiSym.mod_left' ?_) hj
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  change _ = ((numerator a i j h T B C : ℤ) : ZMod (cycl T))
  unfold numerator
  push_cast
  rw [show (65536 : ZMod (cycl T)) = 2^16 by ring,mul_add,mul_add,reindex hm (show T = 2^r from rfl) hm' hb,
    reindex hm (show T = 2^r from rfl) hm' hc,pow_add]
  ring

lemma linear_reciprocity {A B g : ℤ} {T n w v : ℕ}
    (hF : cycl T % 8 = 1) (hg : jacobiSym g (cycl T) = 1)
    (hw : w % 2 = 1) (hc : B.gcd w = 1) (hn : n % 2 = 1)
    (hnorm : (n : ℤ) = A^2 + A*B + B^2)
    (hval : A+B*T = (2:ℤ)^v*w)
    (hsign : jacobiSym 2 n ^ v = if n%4=3 ∧ w%4=3 then -1 else 1) :
    jacobiSym (g*(A+B*T)) (cycl T) = jacobiSym (A+B*T) n := by
  have h2 : jacobiSym 2 (cycl T) = 1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hF, show cycl T % 2 ≠ 0 by omega]
  have hcon : jacobiSym (cycl T) w = jacobiSym n w := by
    calc
      jacobiSym (cycl T) w = jacobiSym (B^2 * cycl T) w := by
        rw [jacobiSym.mul_left,jacobiSym.sq_one' hc,one_mul]
      _ = jacobiSym n w := by
        apply jacobiSym.mod_left'
        apply Int.modEq_iff_dvd.mpr
        refine ⟨2^v*(A+B-B*T),?_⟩
        unfold cycl
        have := Nat.le_self_pow (by decide : 2≠0) T
        rw [Nat.cast_sub (by omega), hnorm]
        push_cast
        linear_combination (A+B-B*T)*hval
  rw [jacobiSym.mul_left,hg,one_mul,hval,jacobiSym.mul_left,jacobiSym.pow_left,
    h2,one_pow,one_mul,jacobiSym.quadratic_reciprocity_one_mod_four'
    (Nat.odd_iff.mpr hw) (by omega),hcon,← jacobiSym.quadratic_reciprocity_if hn hw,
    jacobiSym.mul_left,jacobiSym.pow_left,hsign]
  split <;> simp

/-! ## Reduction to a fixed modulus -/

/-- Arithmetic conditions that give an affine numerator and permit
quadratic reciprocity with the fixed modulus `n = A² + AD + D²`. -/
def Prepared (a i j h n : ℕ) (B C A D : ℤ) : Prop :=
  ∃ (g u : ℤ) (v : ℕ),
    numerator a i j h 0 B C = g*A ∧
    numerator a i j h 1 B C = g*(A+D) ∧
    4*g.natAbs ∣ 2^32*9 ∧ A = 2^v*u ∧ v ≤ 30 ∧
    -(2^32) < A ∧ 0 < D ∧ u % 2 = 1 ∧ D.gcd A = 1 ∧
    n % 2 = 1 ∧ (n : ℤ) = A^2 + A*D + D^2 ∧
    jacobiSym 2 n ^ v = if n%4=3 ∧ u%4=3 then -1 else 1

lemma affine (a i j h T : ℕ) (B C : ℤ) :
    numerator a i j h T B C =
      numerator a i j h 0 B C +
      (numerator a i j h 1 B C - numerator a i j h 0 B C) * T := by
  have tr (r : ℕ) : twist T r = twist 0 r + (twist 1 r - twist 0 r) * T := by
    unfold twist
    split_ifs <;> push_cast <;> ring
  unfold numerator
  rw [tr (h*i%3), tr (h*j%3)]
  ring

private lemma cycl_cong {r : ℕ} (hr : 32 ≤ r) (he : 6 ∣ r) :
    cycl (2^r) ≡ 1 [MOD 2^32*9] := by
  have h9 : 2^r ≡ 1 [MOD 9] := by
    obtain ⟨s,rfl⟩ := he
    have h : 2^6 ≡ 1 [MOD 9] := by decide
    rw [pow_mul]
    simpa using h.pow s
  have h2 : 2^32 ∣ 2^r := pow_dvd_pow 2 hr
  have h1 : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
  have d := Nat.mul_dvd_mul h2 ((Nat.modEq_iff_dvd' h1).mp h9.symm)
  have h : cycl (2^r) = 1+2^r*(2^r-1) := by
    unfold cycl
    rw [Nat.mul_sub, mul_one, ← sq]
    have := Nat.le_self_pow (by decide : 2≠0) (2^r)
    omega
  rw [h]
  exact ((Nat.modEq_iff_dvd' (by omega)).mpr (by simpa using d)).symm

theorem linear_reduction {a i j h n r : ℕ} {B C A D : ℤ}
    (prep : Prepared a i j h n B C A D) (hr : 32 ≤ r) (he : 6 ∣ r) :
    jacobiSym (numerator a i j h (2^r) B C) (cycl (2^r)) =
      jacobiSym (A + D * 2^r) n := by
  obtain ⟨g,u,v,h0,h1,hg,hA,hv,ha,hd,hu,hcop,hn,hnorm,hsign⟩ := prep
  have hf := cycl_cong hr he
  have hf8 : cycl (2^r)%8=1 := hf.of_dvd (by decide : 8 ∣ 2^32*9)
  have hgo : jacobiSym g (cycl (2^r)) = 1 := by
    have ho : Odd (cycl (2^r)) := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.mod_right g ho, (hf.of_dvd hg),
      ← jacobiSym.mod_right g (by decide : Odd 1), jacobiSym.one_right]
  obtain ⟨t,ht⟩ : ∃ t : ℤ, (2:ℤ)^r = 2^v*(t*4) := by
    have hx : (2:ℤ)^(v+2) ∣ 2^r := pow_dvd_pow 2 (by omega)
    obtain ⟨t,ht⟩ := hx
    exact ⟨t,by rw [ht,pow_add]; ring⟩
  have hpos : 0 < A + D*(2:ℤ)^r := by
    have hx := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hr
    have hy := mul_le_mul_of_nonneg_right (by omega : (1:ℤ) ≤ D)
      (by positivity : (0:ℤ) ≤ 2^r)
    linarith
  let w := (u+D*t*4).toNat
  have hv' : A+D*2^r = (2:ℤ)^v*(u+D*t*4) := by rw [hA,ht]; ring
  have hw0 : (w:ℤ) = u+D*t*4 := by
    apply Int.toNat_of_nonneg
    rw [hv'] at hpos
    exact (pos_of_mul_pos_right hpos (by positivity)).le
  have hw : w%2=1 := by omega
  have hw' : w%4=3 ↔ u%4=3 := by omega
  have hval : A + D*((2^r:ℕ):ℤ) = (2:ℤ)^v*w := by push_cast; rw [hw0,hv']
  have hc : D.gcd w = 1 := by
    apply Int.isCoprime_iff_gcd_eq_one.mp
    apply IsCoprime.of_mul_right_right (y := (2:ℤ)^v)
    rw [← hval, mul_comm D]
    exact (Int.isCoprime_iff_gcd_eq_one.mpr hcop).add_mul_right_right _
  have hs : jacobiSym 2 n ^ v = if n%4=3 ∧ w%4=3 then -1 else 1 := by
    simp only [hw',hsign]
  have hnum : numerator a i j h (2^r) B C = g*(A+D*((2^r:ℕ):ℤ)) := by
    rw [affine,h0,h1]; ring
  rw [hnum, linear_reciprocity hf8 hgo hw hc hn hnorm hval hs]
  push_cast
  rfl

end BBM.Squares.Lifting
