import Mathlib

/-!
# Modular powers and Jacobi symbols

The residue sieve and both lifting arguments evaluate the same quadratic
characters. We compute powers in blocks of six exponent bits and use Euler's
criterion at each odd prime. The factorization may include repeated primes.
For other moduli we evaluate the sign by quadratic reciprocity.
-/

namespace BBM.Squares.QuadraticCharacters

/-- Modular exponentiation with at most k recursive divisions of e by 64. -/
def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, e => Nat.mod (Nat.pow a e) p
  | k+1, e => Nat.mod (Nat.mul (Nat.pow (power p a k (Nat.div e 64)) 64)
        (Nat.pow a (Nat.mod e 64))) p

theorem power_eq (p a k e : ℕ) : power p a k e = a^e%p := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [power]
    change ((power p a k (e/64))^64*a^(e%64))%p = _
    rw [ih, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add,
      Nat.mul_comm (e/64), Nat.div_add_mod]

/-- Choose the recursion depth used for the exponent ⌊p / 2⌋. -/
def depth (p : ℕ) : ℕ :=
  if p < 512 then 0 else if p < 32768 then 1 else if p < 2097152 then 2
  else if p < 134217728 then 3 else if p < 8589934592 then 4 else 7

/-- Read the sign from an Euler criterion residue known to be 0, 1, or −1. -/
def toSign (r : Nat) : Int := if r == 0 then 0 else if r == 1 then 1 else -1

def atom (p a : ℕ) : ℤ :=
  toSign (power p a (depth p) (Nat.div p 2))

def evalAt (a : ℕ) : List ℕ → ℤ
  | [] => 1
  | p::ps => atom p a * evalAt a ps

/-- A factorization of n into odd primes, with multiplicities. -/
def Valid (n : ℕ) (ps : List ℕ) := ps.prod = n ∧ ∀ p ∈ ps, Nat.Prime p ∧ 2 < p

theorem atom_eq {p : ℕ} (a : ℕ) (hp : p.Prime) (ht : 2 < p) :
    atom p a = jacobiSym a p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he : (jacobiSym a p : ZMod p).val = a^(p/2)%p := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_pow,Int.cast_natCast,
      ← Nat.cast_pow,ZMod.val_natCast]
  unfold atom toSign
  change (if power p a (depth p) (p/2) == 0 then (0:ℤ)
    else if power p a (depth p) (p/2) == 1 then 1 else -1) = _
  rw [power_eq, ← he]
  rcases jacobiSym.trichotomy a p with h|h|h
  · simp [h]
  · simp [h,ZMod.val_one]
  · rw [h,Int.cast_neg,Int.cast_one]
    have hneg : (-1:ZMod p).val = p - 1 := by
      cases p with
      | zero => omega
      | succ k => exact ZMod.val_neg_one k
    rw [hneg]
    simp [show p-1 ≠ 0 by omega, show p-1 ≠ 1 by omega]

/-- The product computed from the factorization is the Jacobi symbol. -/
theorem calc_eq {n : ℕ} {ps : List ℕ} (hv : Valid n ps) (a : ℕ) :
    evalAt a ps = jacobiSym a n := by
  obtain ⟨rfl,hp⟩ := hv
  induction ps with
  | nil => simp [evalAt]
  | cons p ps ih =>
    simp only [List.forall_mem_cons] at hp
    have hn : ps.prod ≠ 0 := List.prod_ne_zero (fun h => (hp.2 0 h).1.ne_zero rfl)
    rw [evalAt,List.prod_cons,jacobiSym.mul_right' _ hp.1.1.ne_zero hn,atom_eq a hp.1.1 hp.1.2, ih hp.2]

/-! ## Determining a sign by quadratic reciprocity -/

/-- Verify a negative sign by default, or a positive sign when `flip` is true.
Exhausting the recursion budget certifies neither sign. -/
def checkSign : ℕ → ℕ → ℕ → Bool → Bool
  | 0, _, _, _ => false
  | k+1, a, b, flip =>
    if a = 0 then false
    else if a = 1 then flip
    else if a%2=0 then checkSign k (a/2) b (xor (b%8=3 ∨ b%8=5) flip)
    else checkSign k (b%a) a (xor (a%4=3 ∧ b%4=3) flip)

theorem sign_ok {k a b : ℕ} {flip : Bool} (hb : b%2=1)
    (h : checkSign k a b flip = true) :
    jacobiSym (a:ℤ) b = if flip then 1 else -1 := by
  induction k generalizing a b flip with
  | zero => simp [checkSign] at h
  | succ k ih =>
    rw [checkSign] at h
    split at h
    · contradiction
    split at h
    · rename_i h1
      subst a
      simp [h]
    split at h
    · rename_i ha
      have hx := ih hb h
      rw [Int.natCast_ediv,Nat.cast_ofNat] at hx
      rw [← jacobiSym.even_odd (by exact_mod_cast ha) hb, hx]
      by_cases ht : b%8=3 ∨ b%8=5 <;> cases flip <;> simp [ht]
    · have ha' : a%2=1 := by omega
      have hx := ih ha' h
      rw [Int.natCast_emod, ← jacobiSym.mod_left] at hx
      rw [← jacobiSym.quadratic_reciprocity_if ha' hb, hx]
      by_cases ht : a%4=3 ∧ b%4=3 <;> cases flip <;> simp [ht]

/-- Inverting both terms preserves the character when the first is a cube root
of unity and the second is a square. -/
theorem inverse_eq {p : ℕ} {a b t u : ℤ}
    (ha : Int.ModEq p (a^3) 1) (hab : Int.ModEq p (a*b) 1)
    (h : Int.ModEq p (t*u) 1) (hs : IsSquare t) :
    jacobiSym (a+t) p = jacobiSym (b+u) p := by
  have he : Int.ModEq p (a*t*(b+u)) (a+t) := by
    rw [show a*t*(b+u)=a*(t*u)+(a*b)*t by ring]
    simpa only [mul_one,one_mul] using (h.mul_left a).add (hab.mul_right t)
  have ja : jacobiSym a p = 1 := by
    have hj := jacobiSym.mod_left' (b:=p) ha.eq
    rw [jacobiSym.pow_left,jacobiSym.one_left] at hj
    rcases jacobiSym.trichotomy a p with hz|hz|hz
    · rw [hz] at hj
      norm_num at hj
    · exact hz
    · rw [hz] at hj
      norm_num at hj
  have jt : jacobiSym t p = 1 := by
    have hj := jacobiSym.mod_left' (b:=p) h.eq
    rw [jacobiSym.mul_left,jacobiSym.one_left] at hj
    have hn : 0 ≤ jacobiSym t p := by
      obtain ⟨s,hs⟩ := hs
      rw [hs,jacobiSym.mul_left]
      exact mul_self_nonneg _
    rcases jacobiSym.trichotomy t p with hz|hz|hz
    · rw [hz,zero_mul] at hj
      contradiction
    · exact hz
    · omega
  have hj := jacobiSym.mod_left' (b:=p) he.eq
  rw [jacobiSym.mul_left,jacobiSym.mul_left,ja,jt,one_mul,one_mul] at hj
  exact hj.symm

/-! ## Cancellation of two powers with exponents congruent modulo four

Use the Euclidean algorithm on the indices of `4^a + 1` and `4^b + 1`.
Opposite parity and coprimality force the Jacobi symbol to be negative.
-/

private def P (a : ℕ) : ℕ := 4 ^ a + 1

private theorem mod_four {a : ℕ} (h : 0 < a) : P a % 4 = 1 := by
  cases a with
  | zero => omega
  | succ a =>
    unfold P
    rw [pow_succ]
    omega

private theorem odd_P {a : ℕ} (h : 0 < a) : Odd (P a) :=
  Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one (mod_four h))

private theorem neg_one (b : ℕ) : (4 : ZMod (P b)) ^ b = -1 := by
  have h := ZMod.natCast_self (P b)
  change ((4 ^ b + 1 : ℕ) : ZMod (P b)) = 0 at h
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

private theorem period (b : ℕ) : (4 : ZMod (P b)) ^ (2*b) = 1 := by
  rw [mul_comm 2 b, pow_mul, neg_one, neg_one_sq]

private theorem shift {a b r : ℕ} (h : a = 2*b + r) :
    jacobiSym (P a) (P b) = jacobiSym (P r) (P b) := by
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  change (((4^a + 1 : ℕ) : ℤ) : ZMod (P b)) = (((4^r + 1 : ℕ) : ℤ) : ZMod (P b))
  push_cast
  rw [h, pow_add, period, one_mul]

private theorem reflect {a b r : ℕ} (hb : 0 < b) (h : a + r = 2*b) :
    jacobiSym (P a) (P b) = jacobiSym (P r) (P b) := by
  calc
    jacobiSym (P a) (P b) = jacobiSym ((P a : ℤ) * 4 ^ r) (P b) := by
      rw [jacobiSym.mul_left, jacobiSym.pow_left, jacobiSym.at_four (odd_P hb),
        one_pow, mul_one]
    _ = jacobiSym (P r) (P b) := by
      apply jacobiSym.mod_left'
      apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
      change ((((4^a + 1 : ℕ) : ℤ) * 4 ^ r : ℤ) : ZMod (P b)) =
        (((4^r + 1 : ℕ) : ℤ) : ZMod (P b))
      push_cast
      rw [add_mul, ← pow_add, h, period, one_mul, add_comm]

private theorem decrease {a b : ℕ} (hb : 0 < b) (h : b < a) (hc : a.Coprime b) :
    ∃ r : ℕ, r < a ∧ r % 2 = a % 2 ∧ r.Coprime b ∧
      jacobiSym (P a) (P b) = jacobiSym (P r) (P b) := by
  by_cases h' : 2*b ≤ a
  · refine ⟨a-2*b, by omega, by omega, ?_, shift (by omega)⟩
    apply Nat.coprime_of_dvd
    intro p hp hd he
    have ha := (Nat.dvd_sub_iff_left h' (dvd_mul_of_dvd_right he 2)).mp hd
    exact hp.ne_one ((hc.of_dvd_left ha).eq_one_of_dvd he)
  · refine ⟨2*b-a, by omega, by omega, ?_, reflect hb (by omega)⟩
    apply Nat.coprime_of_dvd
    intro p hp hd he
    have ha := (Nat.dvd_sub_iff_right (by omega : a ≤ 2*b)
      (dvd_mul_of_dvd_right he 2)).mp hd
    exact hp.ne_one ((hc.of_dvd_left ha).eq_one_of_dvd he)

theorem jacobi_four {a b : ℕ} (hb : 0 < b) (hc : a.Coprime b)
    (hp : a % 2 ≠ b % 2) : jacobiSym ((4 ^ a + 1 : ℕ) : ℤ) (4 ^ b + 1) = -1 := by
  change jacobiSym (P a) (P b) = -1
  generalize hn : a+b = n
  induction n using Nat.strongRecOn generalizing a b with
  | ind n ih =>
    by_cases ha : a = 0
    · subst a
      have := (Nat.coprime_zero_left b).mp hc
      subst b
      change jacobiSym 2 5 = -1
      rw [jacobiSym.at_two (by decide), ZMod.χ₈_nat_eq_if_mod_eight]
      decide
    by_cases h : b < a
    · obtain ⟨r, hr, he, hg, hj⟩ := decrease hb h hc
      rw [hj]
      exact ih (r+b) (by omega) hb hg (by omega) rfl
    · have ha' : 0 < a := by omega
      rw [jacobiSym.quadratic_reciprocity_one_mod_four (mod_four ha') (odd_P hb)]
      obtain ⟨r, hr, he, hg, hj⟩ := decrease ha' (by omega : a < b) hc.symm
      rw [hj]
      exact ih (r+a) (by omega) ha' hg (by omega) rfl

theorem cancellation (x e f g : ℕ) (hef : e < f) (hmod : e % 4 = f % 4)
    (hsq : x ^ 2 = 1 + 2 ^ e + 2 ^ f + 2 ^ g) : g % 4 ≠ 2 := by
  intro hg
  obtain ⟨k, m, hm, hkm⟩ :=
    Nat.exists_eq_two_pow_mul_odd (by omega : (f - e) / 4 ≠ 0)
  let u := g / 2
  let v := 2 ^ (k + 1)
  have hu : Odd u := Nat.odd_iff.mpr (by unfold u; omega)
  have hv : 0 < v := pow_pos (by decide) _
  have hve : v % 2 = 0 := by unfold v; rw [pow_succ]; omega
  have hcop : u.Coprime v := (Nat.coprime_two_right.mpr hu).pow_right _
  have hj := jacobi_four hv hcop (by rw [Nat.odd_iff.mp hu, hve]; decide)
  have hf : f = e + 2*v*m := by
    have h : f = e + 4*((f-e)/4) := by omega
    rw [hkm] at h
    unfold v
    rw [pow_succ]
    convert h using 1
    ring
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  refine ⟨(x : ZMod (P v)), ?_⟩
  change (((4^u + 1 : ℕ) : ℤ) : ZMod (P v)) = (x : ZMod (P v)) * x
  rw [← sq, ← Nat.cast_pow, hsq, hf, show g = 2*u by unfold u; omega]
  push_cast
  rw [pow_add, pow_mul (2 : ZMod (P v)) (2*v), pow_mul (2 : ZMod (P v)) 2 v,
    pow_mul (2 : ZMod (P v)) 2 u, show (2 : ZMod (P v)) ^ 2 = 4 by ring,
    neg_one, hm.neg_one_pow]
  ring

end BBM.Squares.QuadraticCharacters
