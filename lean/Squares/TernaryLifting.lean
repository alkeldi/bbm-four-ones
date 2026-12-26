import Squares.Reductions
import Squares.QuadraticCharacters

/-!
# Ternary lifting

Use Jacobi symbols to exclude a first departure in base three.
A finite cycle of residues covers all possible positions of that digit.
-/

namespace TernaryLifting

open FourOnes.Lifting
open QuadraticCharacters (toSign)

namespace TernarySign
open QuadraticCharacters (power power_eq)

theorem big : Nat.Prime 158300693984053 := by
  have eq (e : ℕ) : ((5:ZMod 158300693984053)^e).val = power 158300693984053 5 7 e := by
    rw [power_eq,← ZMod.val_natCast,Nat.cast_pow,Nat.cast_ofNat]
  have : Fact (1 < (158300693984053:ℕ)) := ⟨by decide⟩
  apply lucas_primality _ 5
  · apply ZMod.val_injective
    rw [eq,ZMod.val_one]
    decide +kernel
  intro q hq hd
  rw [show 158300693984053-1 = 2*2*3*3*3*71*71*113*2573143 from by decide] at hd
  have ha : Nat.Prime 2573143 := by norm_num
  simp only [hq.dvd_mul,
    Nat.dvd_prime Nat.prime_two,
    Nat.dvd_prime (by decide : Nat.Prime 3), Nat.dvd_prime (by decide : Nat.Prime 71),
    Nat.dvd_prime (by decide : Nat.Prime 113),Nat.dvd_prime ha,hq.ne_one,false_or] at hd
  rcases hd with (((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl <;> intro h <;>
    have e := congrArg ZMod.val h <;> rw [eq, ZMod.val_one] at e <;>
    exact absurd e (by decide +kernel)

set_option maxHeartbeats 20000000

private theorem mod288265563744960513 : QuadraticCharacters.Valid 288265563744960513 [3, 607, 158300693984053] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> constructor <;> first | exact TernarySign.big | norm_num
def s288265563744960513 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 1) 3)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 4) 607) 64) (Nat.pow a 47)) 607)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 17) 158300693984053) 64) (Nat.pow a 63)) 158300693984053) 64) (Nat.pow a 50)) 158300693984053) 64) (Nat.pow a 32)) 158300693984053) 64) (Nat.pow a 20)) 158300693984053) 64) (Nat.pow a 15)) 158300693984053) 64) (Nat.pow a 38)) 158300693984053) 64) (Nat.pow a 26)) 158300693984053)) (1)))
theorem s288265563744960513_eq (a : ℕ) : s288265563744960513 a = jacobiSym a 288265563744960513 := by
  rw [← QuadraticCharacters.calc_eq mod288265563744960513]; rfl
private theorem mod69257133057 : QuadraticCharacters.Valid 69257133057 [3, 7, 61, 193, 280129] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> constructor <;> norm_num
def s69257133057 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 1) 3)) (Int.mul (toSign (Nat.mod (Nat.pow a 3) 7)) (Int.mul (toSign (Nat.mod (Nat.pow a 30) 61)) (Int.mul (toSign (Nat.mod (Nat.pow a 96) 193)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 34) 280129) 64) (Nat.pow a 12)) 280129) 64) (Nat.pow a 32)) 280129)) (1)))))
theorem s69257133057_eq (a : ℕ) : s69257133057 a = jacobiSym a 69257133057 := by
  rw [← QuadraticCharacters.calc_eq mod69257133057]; rfl
private theorem mod264339201 : QuadraticCharacters.Valid 264339201 [3, 7, 31, 463, 877] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> constructor <;> norm_num
def s264339201 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 1) 3)) (Int.mul (toSign (Nat.mod (Nat.pow a 3) 7)) (Int.mul (toSign (Nat.mod (Nat.pow a 15) 31)) (Int.mul (toSign (Nat.mod (Nat.pow a 231) 463)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 6) 877) 64) (Nat.pow a 54)) 877)) (1)))))
theorem s264339201_eq (a : ℕ) : s264339201 a = jacobiSym a 264339201 := by
  rw [← QuadraticCharacters.calc_eq mod264339201]; rfl
private theorem mod264290817 : QuadraticCharacters.Valid 264290817 [3, 7, 19, 157, 4219] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> constructor <;> norm_num
def s264290817 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 1) 3)) (Int.mul (toSign (Nat.mod (Nat.pow a 3) 7)) (Int.mul (toSign (Nat.mod (Nat.pow a 9) 19)) (Int.mul (toSign (Nat.mod (Nat.pow a 78) 157)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 32) 4219) 64) (Nat.pow a 61)) 4219)) (1)))))
theorem s264290817_eq (a : ℕ) : s264290817 a = jacobiSym a 264290817 := by
  rw [← QuadraticCharacters.calc_eq mod264290817]; rfl
private theorem mod69280257 : QuadraticCharacters.Valid 69280257 [3, 31, 744949] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> constructor <;> norm_num
def s69280257 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 1) 3)) (Int.mul (toSign (Nat.mod (Nat.pow a 15) 31)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 90) 744949) 64) (Nat.pow a 59)) 744949) 64) (Nat.pow a 58)) 744949)) (1)))
theorem s69280257_eq (a : ℕ) : s69280257 a = jacobiSym a 69280257 := by
  rw [← QuadraticCharacters.calc_eq mod69280257]; rfl
private theorem mod62988033 : QuadraticCharacters.Valid 62988033 [3, 20996011] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s62988033 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 1) 3)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 40) 20996011) 64) (Nat.pow a 2)) 20996011) 64) (Nat.pow a 63)) 20996011) 64) (Nat.pow a 21)) 20996011)) (1))
theorem s62988033_eq (a : ℕ) : s62988033 a = jacobiSym a 62988033 := by
  rw [← QuadraticCharacters.calc_eq mod62988033]; rfl
private theorem mod7697721 : QuadraticCharacters.Valid 7697721 [3, 2565907] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s7697721 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 1) 3)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 4) 2565907) 64) (Nat.pow a 57)) 2565907) 64) (Nat.pow a 14)) 2565907) 64) (Nat.pow a 9)) 2565907)) (1))
theorem s7697721_eq (a : ℕ) : s7697721 a = jacobiSym a 7697721 := by
  rw [← QuadraticCharacters.calc_eq mod7697721]; rfl

def fast (n a : ℕ) : ℤ :=
  if n == 288265563744960513 then s288265563744960513 a else
  if n == 69257133057 then s69257133057 a else
  if n == 264339201 then s264339201 a else
  if n == 264290817 then s264290817 a else
  if n == 69280257 then s69280257 a else
  if n == 62988033 then s62988033 a else
  if n == 7697721 then s7697721 a else
  jacobiSym a n

set_option maxHeartbeats 2000000 in
theorem fast_eq (n a : ℕ) : fast n a = jacobiSym a n := by
  unfold fast
  by_cases h288265563744960513 : (n == 288265563744960513) = true
  · rw [if_pos h288265563744960513]; rw [beq_iff_eq] at h288265563744960513; subst n; exact s288265563744960513_eq a
  rw [if_neg h288265563744960513]
  by_cases h69257133057 : (n == 69257133057) = true
  · rw [if_pos h69257133057]; rw [beq_iff_eq] at h69257133057; subst n; exact s69257133057_eq a
  rw [if_neg h69257133057]
  by_cases h264339201 : (n == 264339201) = true
  · rw [if_pos h264339201]; rw [beq_iff_eq] at h264339201; subst n; exact s264339201_eq a
  rw [if_neg h264339201]
  by_cases h264290817 : (n == 264290817) = true
  · rw [if_pos h264290817]; rw [beq_iff_eq] at h264290817; subst n; exact s264290817_eq a
  rw [if_neg h264290817]
  by_cases h69280257 : (n == 69280257) = true
  · rw [if_pos h69280257]; rw [beq_iff_eq] at h69280257; subst n; exact s69280257_eq a
  rw [if_neg h69280257]
  by_cases h62988033 : (n == 62988033) = true
  · rw [if_pos h62988033]; rw [beq_iff_eq] at h62988033; subst n; exact s62988033_eq a
  rw [if_neg h62988033]
  by_cases h7697721 : (n == 7697721) = true
  · rw [if_pos h7697721]; rw [beq_iff_eq] at h7697721; subst n; exact s7697721_eq a
  rw [if_neg h7697721]
end TernarySign

/-! ## Periodicity after reduction modulo prime divisors -/

namespace TernaryOrbit

def state (n d t : ℕ) : ZMod n := 2^(81*d*3^t)

theorem state_shift (n d t s : ℕ) :
    state n d (t+s) = state n d t ^ (3^s) := by
  unfold state
  rw [pow_add, ← mul_assoc, pow_mul]

theorem state_step (n d t : ℕ) : state n d (t+1) = state n d t ^ 3 := by
  simpa using state_shift n d t 1

private theorem projected_state {n d l p : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (hclose : (state n d l - state n d 0)^64 = 0) (k : ℕ) :
    ZMod.castHom hd (ZMod p) (state n d k) =
      ZMod.castHom hd (ZMod p) (state n d (k%l)) := by
  have : Fact p.Prime := ⟨hp⟩
  let π := ZMod.castHom hd (ZMod p)
  have hz := congrArg π hclose
  rw [map_pow, map_sub, map_zero] at hz
  have hreturn := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have cycle : Function.Periodic (fun t => π (state n d t)) l := by
    intro t
    change π (state n d (t+l)) = π (state n d t)
    rw [add_comm, state_shift, map_pow, hreturn, ← map_pow, ← state_shift, zero_add]
  have step := cycle.nat_mul (k/l) (k%l)
  rw [Nat.cast_id, mul_comm (k/l), Nat.mod_add_div] at step
  exact step

theorem linear_state {n d l : ℕ} (hn : 0 < n)
    (hclose : (state n d l - state n d 0)^64 = 0)
    (A B : ℤ) (v k : ℕ) :
    jacobiSym (A+B*2^(81*d*3^k*v)) n =
      jacobiSym (A+B*((state n d (k%l)^v).val : ℤ)) n := by
  have : NeZero n := ⟨hn.ne'⟩
  apply jacobi_of_prime_casts hn
  intro p hp hd
  let π := ZMod.castHom hd (ZMod p)
  have val (z : ZMod n) : (z.val : ZMod p) = π z := by
    rw [← map_natCast π, ZMod.natCast_zmod_val]
  have hz : π (state n d k) = π (state n d (k%l)) :=
    projected_state hp hd hclose k
  push_cast
  rw [val, map_pow, ← hz]
  unfold state
  rw [map_pow, map_ofNat, pow_mul _ (81*d*3^k)]

theorem walk {n d l : ℕ} {S : List (ℤ × ℤ × ℕ)}
    (hn : 0<n) (hl : 0<l) (hclose : (state n d l - state n d 0)^64 = 0)
    (pass : ∀ t<l, ∃ r ∈ S,
      jacobiSym (r.1 + r.2.1 * ((state n d t ^ r.2.2).val:ℤ)) n = -1)
    (k : ℕ) :
    ∃ r ∈ S, jacobiSym (r.1 + r.2.1 * 2^(81*d*3^k*r.2.2)) n = -1 := by
  obtain ⟨r,hr,h⟩ := pass (k%l) (Nat.mod_lt k hl)
  exact ⟨r,hr,(linear_state hn hclose r.1 r.2.1 r.2.2 k).trans h⟩

end TernaryOrbit

/-! ## Transferring the modular tests to the exponents -/

namespace WalkFast
open TernaryOrbit

abbrev Trial := Nat × Nat × Nat
abbrev Signed := ℤ × ℤ × ℕ

def normalize (n : ℕ) (t : Signed) : Trial := ((t.1%n).toNat,(t.2.1%n).toNat,t.2.2)

theorem norm_cast {n : ℕ} (hn : 0<n) (a : ℤ) :
    ((a%(n:ℤ)).toNat : ZMod n) = a := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),ZMod.intCast_mod]

def OK (n d : ℕ) (ts : List Signed) (t : ℕ) : Prop :=
  ∃ r ∈ ts, jacobiSym (r.1 + r.2.1 * ((state n d t ^ r.2.2).val:ℤ)) n = -1

abbrev Pieces := List (ℕ × ℕ)
def extent (xs : Pieces) := (xs.map Prod.fst).sum

structure Entry where
  A : ℤ
  D : ℤ
  v : ℕ
  g : ℤ
  u : ℤ
  e : ℕ
  h : ℕ

def Entry.asSigned (r : Entry) : Signed := (r.A,r.D,r.v)

abbrev Ready (a i j n : ℕ) (B C : ℤ) (r : Entry) : Prop :=
  let h := r.h
  let v := r.e
  let A := r.A
  let D := r.D
  let g := r.g
  let u := r.u
  numerator a i j h 0 B C = g*A ∧
    numerator a i j h 1 B C = g*(A+D) ∧
    4*g.natAbs ∣ 2^32*9 ∧ A = 2^v*u ∧ v ≤ 30 ∧
    -(2^32) < A ∧ 0 < D ∧ u % 2 = 1 ∧ D.gcd A = 1 ∧
    n % 2 = 1 ∧ (n : ℤ) = A^2 + A*D + D^2 ∧
    jacobiSym 2 n ^ v = if n%4=3 ∧ u%4=3 then -1 else 1

abbrev Params (a i j n d z stop : ℕ) (B C : ℤ)
    (entries : List Entry) (ts : List Trial) (xs : Pieces) : Prop :=
  0<n ∧ n<2^64 ∧ n%2=1 ∧ 0<extent xs ∧ (z : ZMod n) = 2^(81*d) ∧
    ((stop : ZMod n) - z)^64=0 ∧
    (entries.map Entry.asSigned).map (normalize n) = ts ∧
    ∀ r ∈ entries, (period a B C).toNat * 9 = 81*d*r.v*2*r.h ∧
      32 ≤ 81*d*r.v ∧ 6 ∣ 81*d*r.v ∧ Ready a i j n B C r

def Pass (a : ℕ) (B C : ℤ) (i j : ℕ) : Prop :=
    ∃ (n d l : ℕ) (S : List (ℤ × ℤ × ℕ)),
      0 < n ∧ 0 < l ∧
      (∀ r ∈ S, ∃ h, (period a B C).toNat * 9 = 81*d*r.2.2*2*h ∧
         32 ≤ 81*d*r.2.2 ∧ 6 ∣ 81*d*r.2.2 ∧ Prepared a i j h n B C r.1 r.2.1) ∧
      (state n d l - state n d 0)^64 = 0 ∧
      ∀ t<l, ∃ r ∈ S, jacobiSym (r.1 + r.2.1 * ((state n d t ^ r.2.2).val:ℤ)) n = -1

theorem swapped {a : ℕ} {B : ℤ} {i j : ℕ} (h : Pass a B B i j) : Pass a B B j i := by
  obtain ⟨n,d,l,S,h0,hl,hrows,hc,hp⟩ := h
  refine ⟨n,d,l,S,h0,hl,?_,hc,hp⟩
  intro t ht
  obtain ⟨h,h1,h2,h3,g,u,v,h4,h5,h6⟩ := hrows t ht
  refine ⟨h,h1,h2,h3,g,u,v,?_,?_,h6⟩
  · rw [←h4]; unfold numerator; ring
  · rw [←h5]; unfold numerator; ring

end WalkFast

/-! ## Parameters for the ternary digit pairs -/

namespace WalkFast

def ts20 : List Trial := [(288265563208024066, 536870911, 1), (65536, 536870911, 5), (288265563208024066, 536870911, 7), (65536, 536870911, 11), (288265563208024066, 536870911, 13), (65536, 536870911, 17), (288265563208024066, 536870911, 19), (65536, 536870911, 23), (65536, 536870911, 35), (288265563208024066, 536870911, 43), (288265563208024066, 536870911, 55), (65536, 536870911, 65), (65536, 536870911, 77), (288265563208024066, 536870911, 85), (288265563208024066, 536870911, 91), (65536, 536870911, 95)]
def ts21 : List Trial := [(65536, 536870911, 1), (288265563208024066, 536870911, 5), (65536, 536870911, 7), (288265563208024066, 536870911, 11), (65536, 536870911, 13), (288265563208024066, 536870911, 17), (65536, 536870911, 19), (288265563208024066, 536870911, 23), (288265563208024066, 536870911, 35), (65536, 536870911, 43), (65536, 536870911, 55), (288265563208024066, 536870911, 65), (288265563208024066, 536870911, 77), (65536, 536870911, 85), (65536, 536870911, 91), (288265563208024066, 536870911, 95)]
def ts28 : List Trial := [(62980096, 7936, 1), (1, 7936, 2), (1, 7936, 5), (62980096, 7936, 7), (62980096, 7936, 10), (1, 7936, 11), (62980096, 7936, 13), (1, 7936, 14), (1, 7936, 17), (62980096, 7936, 19), (62980096, 7936, 22), (1, 7936, 23), (1, 7936, 26), (62980096, 7936, 34), (1, 7936, 35), (1, 7936, 38), (62980096, 7936, 43)]
def ts29 : List Trial := [(1, 7936, 1), (62980096, 7936, 2), (62980096, 7936, 5), (1, 7936, 7), (1, 7936, 10), (62980096, 7936, 11), (1, 7936, 13), (62980096, 7936, 14), (62980096, 7936, 17), (1, 7936, 19), (1, 7936, 22), (62980096, 7936, 23), (62980096, 7936, 26), (1, 7936, 34), (62980096, 7936, 35)]
def ts32 : List Trial := [(7694990, 2816, 1), (7697636, 2816, 2), (7697636, 2816, 5), (7694990, 2816, 7), (7694990, 2816, 10), (7697636, 2816, 11), (7694990, 2816, 13), (7697636, 2816, 14), (7697636, 2816, 17), (7694990, 2816, 19), (7694990, 2816, 22), (7697636, 2816, 23), (7697636, 2816, 26), (7694990, 2816, 34), (7697636, 2816, 35), (7697636, 2816, 38)]
def ts33 : List Trial := [(7697636, 2816, 1), (7694990, 2816, 2), (7694990, 2816, 5), (7697636, 2816, 7), (7697636, 2816, 10), (7694990, 2816, 11), (7697636, 2816, 13), (7694990, 2816, 14), (7694990, 2816, 17), (7697636, 2816, 19), (7697636, 2816, 22), (7694990, 2816, 23), (7694990, 2816, 26), (7697636, 2816, 34), (7694990, 2816, 35), (7694990, 2816, 38)]
def ts34 : List Trial := [(69271808, 8192, 1), (257, 8192, 2), (257, 8192, 5), (69271808, 8192, 7), (69271808, 8192, 10), (257, 8192, 11), (69271808, 8192, 13), (257, 8192, 14), (257, 8192, 17), (69271808, 8192, 19), (69271808, 8192, 22), (257, 8192, 23), (257, 8192, 26)]
def ts35 : List Trial := [(257, 8192, 1), (69271808, 8192, 2), (69271808, 8192, 5), (257, 8192, 7), (257, 8192, 10), (69271808, 8192, 11), (257, 8192, 13), (69271808, 8192, 14), (69271808, 8192, 17), (257, 8192, 19), (257, 8192, 22), (69271808, 8192, 23), (69271808, 8192, 26)]
def ts36 : List Trial := ts34
def ts37 : List Trial := ts35
def ts38 : List Trial := [(69256869889, 1, 1), (263167, 1, 2), (263167, 1, 5), (69256869889, 1, 7), (69256869889, 1, 10), (263167, 1, 11), (69256869889, 1, 13), (263167, 1, 14), (263167, 1, 17), (69256869889, 1, 19)]
def ts39 : List Trial := [(263167, 1, 1), (69256869889, 1, 2), (69256869889, 1, 5), (263167, 1, 7), (263167, 1, 10), (69256869889, 1, 11), (263167, 1, 13), (69256869889, 1, 14), (69256869889, 1, 17), (263167, 1, 19), (263167, 1, 22), (69256869889, 1, 23), (69256869889, 1, 26)]
def ts42 : List Trial := [(264322816, 256, 1), (16129, 256, 2), (16129, 256, 5), (264322816, 256, 7), (264322816, 256, 10), (16129, 256, 11)]
def ts43 : List Trial := [(16129, 256, 1), (264322816, 256, 2), (264322816, 256, 5), (16129, 256, 7), (16129, 256, 10), (264322816, 256, 11), (16129, 256, 13), (264322816, 256, 14)]
def ts46 : List Trial := [(264290560, 16384, 1), (264274690, 16384, 2), (264274690, 16384, 5), (264290560, 16384, 7)]
def ts47 : List Trial := [(264274690, 16384, 1), (264290560, 16384, 2), (264290560, 16384, 5), (264274690, 16384, 7), (264274690, 16384, 10), (264290560, 16384, 11), (264274690, 16384, 13), (264290560, 16384, 14), (264290560, 16384, 17)]

set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

def entries20 : List Entry := [
  ⟨-536936447,536870911,1,-1,-536936447,0,19696014302965⟩,
  ⟨65536,536870911,5,1,1,16,3939202860593⟩,
  ⟨-536936447,536870911,7,-1,-536936447,0,2813716328995⟩,
  ⟨65536,536870911,11,1,1,16,1790546754815⟩,
  ⟨-536936447,536870911,13,-1,-536936447,0,1515078023305⟩,
  ⟨65536,536870911,17,1,1,16,1158589076645⟩,
  ⟨-536936447,536870911,19,-1,-536936447,0,1036632331735⟩,
  ⟨65536,536870911,23,1,1,16,856348447955⟩,
  ⟨65536,536870911,35,1,1,16,562743265799⟩,
  ⟨-536936447,536870911,43,-1,-536936447,0,458046844255⟩,
  ⟨-536936447,536870911,55,-1,-536936447,0,358109350963⟩,
  ⟨65536,536870911,65,1,1,16,303015604661⟩,
  ⟨65536,536870911,77,1,1,16,255792393545⟩,
  ⟨-536936447,536870911,85,-1,-536936447,0,231717815329⟩,
  ⟨-536936447,536870911,91,-1,-536936447,0,216439717615⟩,
  ⟨65536,536870911,95,1,1,16,207326466347⟩]
def pieces20 : Pieces := [(197934, 69973467196838434)]
private theorem start20 :
    (2 : ZMod 288265563744960513) ^ (81 * 230131732 : ℕ) = (69973467196838434 : ℕ) := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ← Nat.cast_ofNat (R:=ZMod 288265563744960513) (n:=2),
    ← Nat.cast_pow, ZMod.val_natCast, ← QuadraticCharacters.power_eq _ _ 6]
  decide +kernel

theorem params20 : Params 13 2 1 288265563744960513 230131732 69973467196838434 69973467196838434 13 (-16) entries20 ts20 pieces20 := by
  unfold Params Ready
  simp only [start20,jacobiSym.at_two (by decide : Odd 288265563744960513), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries21 : List Entry := [
  ⟨65536,536870911,1,1,1,16,19696014302965⟩,
  ⟨-536936447,536870911,5,-1,-536936447,0,3939202860593⟩,
  ⟨65536,536870911,7,1,1,16,2813716328995⟩,
  ⟨-536936447,536870911,11,-1,-536936447,0,1790546754815⟩,
  ⟨65536,536870911,13,1,1,16,1515078023305⟩,
  ⟨-536936447,536870911,17,-1,-536936447,0,1158589076645⟩,
  ⟨65536,536870911,19,1,1,16,1036632331735⟩,
  ⟨-536936447,536870911,23,-1,-536936447,0,856348447955⟩,
  ⟨-536936447,536870911,35,-1,-536936447,0,562743265799⟩,
  ⟨65536,536870911,43,1,1,16,458046844255⟩,
  ⟨65536,536870911,55,1,1,16,358109350963⟩,
  ⟨-536936447,536870911,65,-1,-536936447,0,303015604661⟩,
  ⟨-536936447,536870911,77,-1,-536936447,0,255792393545⟩,
  ⟨65536,536870911,85,1,1,16,231717815329⟩,
  ⟨65536,536870911,91,1,1,16,216439717615⟩,
  ⟨-536936447,536870911,95,-1,-536936447,0,207326466347⟩]
def pieces21 : Pieces := pieces20
theorem params21 : Params 13 1 2 288265563744960513 230131732 69973467196838434 69973467196838434 13 (-16) entries21 ts21 pieces21 := by
  unfold Params Ready
  simp only [start20,jacobiSym.at_two (by decide : Odd 288265563744960513), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries28 : List Entry := [
  ⟨-7937,7936,1,-65536,-7937,0,31920266796043015390⟩,
  ⟨1,7936,2,65536,1,0,15960133398021507695⟩,
  ⟨1,7936,5,65536,1,0,6384053359208603078⟩,
  ⟨-7937,7936,7,-65536,-7937,0,4560038113720430770⟩,
  ⟨-7937,7936,10,-65536,-7937,0,3192026679604301539⟩,
  ⟨1,7936,11,65536,1,0,2901842436003910490⟩,
  ⟨-7937,7936,13,-65536,-7937,0,2455405138157155030⟩,
  ⟨1,7936,14,65536,1,0,2280019056860215385⟩,
  ⟨1,7936,17,65536,1,0,1877662752708412670⟩,
  ⟨-7937,7936,19,-65536,-7937,0,1680014041897000810⟩,
  ⟨-7937,7936,22,-65536,-7937,0,1450921218001955245⟩,
  ⟨1,7936,23,65536,1,0,1387837686784478930⟩,
  ⟨1,7936,26,65536,1,0,1227702569078577515⟩,
  ⟨-7937,7936,34,-65536,-7937,0,938831376354206335⟩,
  ⟨1,7936,35,65536,1,0,912007622744086154⟩,
  ⟨1,7936,38,65536,1,0,840007020948500405⟩,
  ⟨-7937,7936,43,-65536,-7937,0,742331785954488730⟩]
def pieces28 : Pieces := [(21252, 19860013)]
theorem params28 : Params 13 2 1 62988033 2 19860013 19860013 13 8 entries28 ts28 pieces28 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 62988033), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries29 : List Entry := [
  ⟨1,7936,1,65536,1,0,31920266796043015390⟩,
  ⟨-7937,7936,2,-65536,-7937,0,15960133398021507695⟩,
  ⟨-7937,7936,5,-65536,-7937,0,6384053359208603078⟩,
  ⟨1,7936,7,65536,1,0,4560038113720430770⟩,
  ⟨1,7936,10,65536,1,0,3192026679604301539⟩,
  ⟨-7937,7936,11,-65536,-7937,0,2901842436003910490⟩,
  ⟨1,7936,13,65536,1,0,2455405138157155030⟩,
  ⟨-7937,7936,14,-65536,-7937,0,2280019056860215385⟩,
  ⟨-7937,7936,17,-65536,-7937,0,1877662752708412670⟩,
  ⟨1,7936,19,65536,1,0,1680014041897000810⟩,
  ⟨1,7936,22,65536,1,0,1450921218001955245⟩,
  ⟨-7937,7936,23,-65536,-7937,0,1387837686784478930⟩,
  ⟨-7937,7936,26,-65536,-7937,0,1227702569078577515⟩,
  ⟨1,7936,34,65536,1,0,938831376354206335⟩,
  ⟨-7937,7936,35,-65536,-7937,0,912007622744086154⟩]
def pieces29 : Pieces := pieces28
theorem params29 : Params 13 1 2 62988033 2 19860013 19860013 13 8 entries29 ts29 pieces29 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 62988033), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries32 : List Entry := [
  ⟨-2731,2816,1,-196608,-2731,0,31920266796043015390⟩,
  ⟨-85,2816,2,196608,-85,0,15960133398021507695⟩,
  ⟨-85,2816,5,196608,-85,0,6384053359208603078⟩,
  ⟨-2731,2816,7,-196608,-2731,0,4560038113720430770⟩,
  ⟨-2731,2816,10,-196608,-2731,0,3192026679604301539⟩,
  ⟨-85,2816,11,196608,-85,0,2901842436003910490⟩,
  ⟨-2731,2816,13,-196608,-2731,0,2455405138157155030⟩,
  ⟨-85,2816,14,196608,-85,0,2280019056860215385⟩,
  ⟨-85,2816,17,196608,-85,0,1877662752708412670⟩,
  ⟨-2731,2816,19,-196608,-2731,0,1680014041897000810⟩,
  ⟨-2731,2816,22,-196608,-2731,0,1450921218001955245⟩,
  ⟨-85,2816,23,196608,-85,0,1387837686784478930⟩,
  ⟨-85,2816,26,196608,-85,0,1227702569078577515⟩,
  ⟨-2731,2816,34,-196608,-2731,0,938831376354206335⟩,
  ⟨-85,2816,35,196608,-85,0,912007622744086154⟩,
  ⟨-85,2816,38,196608,-85,0,840007020948500405⟩]
def pieces32 : Pieces := [(3366, 1572271)]
theorem params32 : Params 13 2 2 7697721 2 1572271 1572271 13 8 entries32 ts32 pieces32 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 7697721), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries33 : List Entry := [
  ⟨-85,2816,1,196608,-85,0,31920266796043015390⟩,
  ⟨-2731,2816,2,-196608,-2731,0,15960133398021507695⟩,
  ⟨-2731,2816,5,-196608,-2731,0,6384053359208603078⟩,
  ⟨-85,2816,7,196608,-85,0,4560038113720430770⟩,
  ⟨-85,2816,10,196608,-85,0,3192026679604301539⟩,
  ⟨-2731,2816,11,-196608,-2731,0,2901842436003910490⟩,
  ⟨-85,2816,13,196608,-85,0,2455405138157155030⟩,
  ⟨-2731,2816,14,-196608,-2731,0,2280019056860215385⟩,
  ⟨-2731,2816,17,-196608,-2731,0,1877662752708412670⟩,
  ⟨-85,2816,19,196608,-85,0,1680014041897000810⟩,
  ⟨-85,2816,22,196608,-85,0,1450921218001955245⟩,
  ⟨-2731,2816,23,-196608,-2731,0,1387837686784478930⟩,
  ⟨-2731,2816,26,-196608,-2731,0,1227702569078577515⟩,
  ⟨-85,2816,34,196608,-85,0,938831376354206335⟩,
  ⟨-2731,2816,35,-196608,-2731,0,912007622744086154⟩,
  ⟨-2731,2816,38,-196608,-2731,0,840007020948500405⟩]
def pieces33 : Pieces := pieces32
theorem params33 : Params 13 1 1 7697721 2 1572271 1572271 13 8 entries33 ts33 pieces33 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 7697721), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries34 : List Entry := [
  ⟨-8449,8192,1,-65536,-8449,0,31920266796043015390⟩,
  ⟨257,8192,2,65536,257,0,15960133398021507695⟩,
  ⟨257,8192,5,65536,257,0,6384053359208603078⟩,
  ⟨-8449,8192,7,-65536,-8449,0,4560038113720430770⟩,
  ⟨-8449,8192,10,-65536,-8449,0,3192026679604301539⟩,
  ⟨257,8192,11,65536,257,0,2901842436003910490⟩,
  ⟨-8449,8192,13,-65536,-8449,0,2455405138157155030⟩,
  ⟨257,8192,14,65536,257,0,2280019056860215385⟩,
  ⟨257,8192,17,65536,257,0,1877662752708412670⟩,
  ⟨-8449,8192,19,-65536,-8449,0,1680014041897000810⟩,
  ⟨-8449,8192,22,-65536,-8449,0,1450921218001955245⟩,
  ⟨257,8192,23,65536,257,0,1387837686784478930⟩,
  ⟨257,8192,26,65536,257,0,1227702569078577515⟩]
def pieces34 : Pieces := [(2956, 32979850)]
theorem params34 : Params 13 2 0 69280257 2 32979850 32979850 13 8 entries34 ts34 pieces34 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 69280257), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries35 : List Entry := [
  ⟨257,8192,1,65536,257,0,31920266796043015390⟩,
  ⟨-8449,8192,2,-65536,-8449,0,15960133398021507695⟩,
  ⟨-8449,8192,5,-65536,-8449,0,6384053359208603078⟩,
  ⟨257,8192,7,65536,257,0,4560038113720430770⟩,
  ⟨257,8192,10,65536,257,0,3192026679604301539⟩,
  ⟨-8449,8192,11,-65536,-8449,0,2901842436003910490⟩,
  ⟨257,8192,13,65536,257,0,2455405138157155030⟩,
  ⟨-8449,8192,14,-65536,-8449,0,2280019056860215385⟩,
  ⟨-8449,8192,17,-65536,-8449,0,1877662752708412670⟩,
  ⟨257,8192,19,65536,257,0,1680014041897000810⟩,
  ⟨257,8192,22,65536,257,0,1450921218001955245⟩,
  ⟨-8449,8192,23,-65536,-8449,0,1387837686784478930⟩,
  ⟨-8449,8192,26,-65536,-8449,0,1227702569078577515⟩]
def pieces35 : Pieces := pieces34
theorem params35 : Params 13 1 0 69280257 2 32979850 32979850 13 8 entries35 ts35 pieces35 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 69280257), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries36 : List Entry := entries34
def pieces36 : Pieces := pieces34
theorem params36 : Params 8 0 2 69280257 2 32979850 32979850 13 13 entries36 ts36 pieces36 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 69280257), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries37 : List Entry := entries35
def pieces37 : Pieces := pieces34
theorem params37 : Params 8 0 1 69280257 2 32979850 32979850 13 13 entries37 ts37 pieces37 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 69280257), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries38 : List Entry := [
  ⟨-263168,1,1,-64,-257,10,31920266796043015390⟩,
  ⟨263167,1,2,64,263167,0,15960133398021507695⟩,
  ⟨263167,1,5,64,263167,0,6384053359208603078⟩,
  ⟨-263168,1,7,-64,-257,10,4560038113720430770⟩,
  ⟨-263168,1,10,-64,-257,10,3192026679604301539⟩,
  ⟨263167,1,11,64,263167,0,2901842436003910490⟩,
  ⟨-263168,1,13,-64,-257,10,2455405138157155030⟩,
  ⟨263167,1,14,64,263167,0,2280019056860215385⟩,
  ⟨263167,1,17,64,263167,0,1877662752708412670⟩,
  ⟨-263168,1,19,-64,-257,10,1680014041897000810⟩]
def pieces38 : Pieces := [(2916, 46487597290)]
theorem params38 : Params 8 2 2 69257133057 2 46487597290 46487597290 (-11) (-11) entries38 ts38 pieces38 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 69257133057), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries39 : List Entry := [
  ⟨263167,1,1,64,263167,0,31920266796043015390⟩,
  ⟨-263168,1,2,-64,-257,10,15960133398021507695⟩,
  ⟨-263168,1,5,-64,-257,10,6384053359208603078⟩,
  ⟨263167,1,7,64,263167,0,4560038113720430770⟩,
  ⟨263167,1,10,64,263167,0,3192026679604301539⟩,
  ⟨-263168,1,11,-64,-257,10,2901842436003910490⟩,
  ⟨263167,1,13,64,263167,0,2455405138157155030⟩,
  ⟨-263168,1,14,-64,-257,10,2280019056860215385⟩,
  ⟨-263168,1,17,-64,-257,10,1877662752708412670⟩,
  ⟨263167,1,19,64,263167,0,1680014041897000810⟩,
  ⟨263167,1,22,64,263167,0,1450921218001955245⟩,
  ⟨-263168,1,23,-64,-257,10,1387837686784478930⟩,
  ⟨-263168,1,26,-64,-257,10,1227702569078577515⟩]
def pieces39 : Pieces := pieces38
theorem params39 : Params 8 1 1 69257133057 2 46487597290 46487597290 (-11) (-11) entries39 ts39 pieces39 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 69257133057), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries42 : List Entry := [
  ⟨-16385,256,1,-65536,-16385,0,31920266796043015390⟩,
  ⟨16129,256,2,65536,16129,0,15960133398021507695⟩,
  ⟨16129,256,5,65536,16129,0,6384053359208603078⟩,
  ⟨-16385,256,7,-65536,-16385,0,4560038113720430770⟩,
  ⟨-16385,256,10,-65536,-16385,0,3192026679604301539⟩,
  ⟨16129,256,11,65536,16129,0,2901842436003910490⟩]
def pieces42 : Pieces := [(60, 34921132)]
theorem params42 : Params 13 0 2 264339201 2 34921132 34921132 13 8 entries42 ts42 pieces42 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 264339201), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries43 : List Entry := [
  ⟨16129,256,1,65536,16129,0,31920266796043015390⟩,
  ⟨-16385,256,2,-65536,-16385,0,15960133398021507695⟩,
  ⟨-16385,256,5,-65536,-16385,0,6384053359208603078⟩,
  ⟨16129,256,7,65536,16129,0,4560038113720430770⟩,
  ⟨16129,256,10,65536,16129,0,3192026679604301539⟩,
  ⟨-16385,256,11,-65536,-16385,0,2901842436003910490⟩,
  ⟨16129,256,13,65536,16129,0,2455405138157155030⟩,
  ⟨-16385,256,14,-65536,-16385,0,2280019056860215385⟩]
def pieces43 : Pieces := pieces42
theorem params43 : Params 13 0 1 264339201 2 34921132 34921132 13 8 entries43 ts43 pieces43 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 264339201), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries46 : List Entry := [
  ⟨-257,16384,1,-65536,-257,0,31920266796043015390⟩,
  ⟨-16127,16384,2,65536,-16127,0,15960133398021507695⟩,
  ⟨-16127,16384,5,65536,-16127,0,6384053359208603078⟩,
  ⟨-257,16384,7,-65536,-257,0,4560038113720430770⟩]
def pieces46 : Pieces := [(18, 104574310)]
theorem params46 : Params 8 2 2 264290817 2 104574310 104574310 13 13 entries46 ts46 pieces46 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 264290817), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
def entries47 : List Entry := [
  ⟨-16127,16384,1,65536,-16127,0,31920266796043015390⟩,
  ⟨-257,16384,2,-65536,-257,0,15960133398021507695⟩,
  ⟨-257,16384,5,-65536,-257,0,6384053359208603078⟩,
  ⟨-16127,16384,7,65536,-16127,0,4560038113720430770⟩,
  ⟨-16127,16384,10,65536,-16127,0,3192026679604301539⟩,
  ⟨-257,16384,11,-65536,-257,0,2901842436003910490⟩,
  ⟨-16127,16384,13,65536,-16127,0,2455405138157155030⟩,
  ⟨-257,16384,14,-65536,-257,0,2280019056860215385⟩,
  ⟨-257,16384,17,-65536,-257,0,1877662752708412670⟩]
def pieces47 : Pieces := pieces46
theorem params47 : Params 8 1 1 264290817 2 104574310 104574310 13 13 entries47 ts47 pieces47 := by
  unfold Params Ready
  simp only [jacobiSym.at_two (by decide : Odd 264290817), ZMod.χ₈_nat_eq_if_mod_eight]
  decide +kernel
end WalkFast

/-! ## Checking consecutive segments of an orbit -/

namespace WalkFast
open TernaryOrbit

namespace Kernel

def edge (n : ℕ) (ts : List Trial) (z : ℕ) : Bool :=
  ts.any fun r => TernarySign.fast n ((r.1+r.2.1*z^r.2.2)%n) == -1

def segment (n : ℕ) (ts : List Trial) (b : ℕ) : ℕ → ℕ → Bool
  | 0, z => z == b
  | k+1, z => edge n ts z && segment n ts b k (z^3%n)

def Path (n : ℕ) (ts : List Trial) (a b k : ℕ) : Prop :=
  ∀ (d base : ℕ) (ss : List Signed), ss.map (normalize n) = ts →
    (a:ZMod n) = state n d base →
    (b:ZMod n) = state n d (base+k) ∧ ∀ i < k, OK n d ss (base+i)

theorem Path.join {n a b c k l : ℕ} {ts : List Trial}
    (h : Path n ts a b k) (g : Path n ts b c l) : Path n ts a c (k+l) := by
  intro d base ss hs ha
  obtain ⟨hb,h₁⟩ := h _ _ _ hs ha
  obtain ⟨hc,h₂⟩ := g _ _ _ hs hb
  rw [← Nat.add_assoc]
  refine ⟨hc,?_⟩
  intro i hi
  by_cases lt : i < k
  · exact h₁ i lt
  · rw [show base+i=base+k+(i-k) by omega]
    exact h₂ (i-k) (by omega)

theorem edge_ok {n d base z : ℕ} {ss : List Signed} (hn : 0 < n)
    (hz : (z:ZMod n) = state n d base)
    (h : edge n (ss.map (normalize n)) z) : OK n d ss base := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr,he⟩ := List.any_eq_true.mp h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
  refine ⟨w,hw,?_⟩
  rw [beq_iff_eq,TernarySign.fast_eq] at he
  refine Eq.trans (jacobiSym.mod_left' (b:=n) ?_) he
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  simp only [normalize,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_mod,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,norm_cast hn,hz,ZMod.natCast_zmod_val]

theorem segment_ok {n z b k : ℕ} {ts : List Trial} (hn : 0 < n)
    (h : segment n ts b k z) : Path n ts z b k := by
  induction k generalizing z with
  | zero =>
    rw [segment,beq_iff_eq] at h
    subst b
    exact fun _ _ _ _ hz => ⟨hz, fun _ hi => False.elim (by omega)⟩
  | succ k ih =>
    rw [segment,Bool.and_eq_true] at h
    intro d base ss hs hz
    have hstep : (↑(z^3%n:ℕ) : ZMod n) = state n d (base+1) := by
      rw [state_step,←hz,ZMod.natCast_mod,Nat.cast_pow]
    obtain ⟨hend,passes⟩ := ih h.2 _ _ _ hs hstep
    refine ⟨by rwa [show base+k.succ=base+1+k by omega],?_⟩
    rintro (_|i) hi
    · exact edge_ok hn hz (by rw [hs]; exact h.1)
    · rw [show base+i.succ=base+1+i by omega]
      exact passes _ (by omega)

theorem certify_path {a i j n d z stop : ℕ} {B C : ℤ} {entries : List Entry}
    {ts : List Trial} {xs : Pieces}
    (h : Params a i j n d z stop B C entries ts xs)
    (verified : Path n ts z stop (extent xs)) : Pass a B C i j := by
  obtain ⟨hn,_,_,hpos,hz,hs,ht,hrows⟩ := h
  have start : (z : ZMod n) = state n d 0 := by
    rw [state,pow_zero,mul_one]
    exact hz
  obtain ⟨hstop,hall⟩ := verified _ _ _ ht start
  simp only [zero_add] at hstop hall
  refine ⟨n,d,extent xs,entries.map Entry.asSigned,hn,hpos,?_,?_,hall⟩
  · intro t ht'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h1,h2,h3,h4⟩ := hrows r hr
    exact ⟨r.h,h1,h2,h3,r.g,r.u,r.e,h4⟩
  · rwa [← hstop,← start]

end Kernel
end WalkFast

/-! ## Orbit for the digit pair (2, 1) at (13, 13, −16) -/

namespace WalkFast
open Kernel

set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private def block20_0 : PLift (Path 288265563744960513 ts20 69973467196838434 103163985663926047 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_3 : PLift (Path 288265563744960513 ts20 103163985663926047 260353830857087263 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_6 : PLift (Path 288265563744960513 ts20 260353830857087263 101379949390215697 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_9 : PLift (Path 288265563744960513 ts20 101379949390215697 54316917921040507 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_12 : PLift (Path 288265563744960513 ts20 54316917921040507 119752594741202641 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_15 : PLift (Path 288265563744960513 ts20 119752594741202641 239232318662721442 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_18 : PLift (Path 288265563744960513 ts20 239232318662721442 223014775140194833 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_21 : PLift (Path 288265563744960513 ts20 223014775140194833 242199865809564337 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_24 : PLift (Path 288265563744960513 ts20 242199865809564337 68866615386362818 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_27 : PLift (Path 288265563744960513 ts20 68866615386362818 219729465700473136 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_30 : PLift (Path 288265563744960513 ts20 219729465700473136 130669381338522157 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_33 : PLift (Path 288265563744960513 ts20 130669381338522157 68656696781208322 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_36 : PLift (Path 288265563744960513 ts20 68656696781208322 16365285631492594 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_39 : PLift (Path 288265563744960513 ts20 16365285631492594 268081478395887814 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_42 : PLift (Path 288265563744960513 ts20 268081478395887814 32496715216020223 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_45 : PLift (Path 288265563744960513 ts20 32496715216020223 74171340562257691 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_48 : PLift (Path 288265563744960513 ts20 74171340562257691 248380255524783289 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_51 : PLift (Path 288265563744960513 ts20 248380255524783289 198522585441482878 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_54 : PLift (Path 288265563744960513 ts20 198522585441482878 42654274761698887 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_57 : PLift (Path 288265563744960513 ts20 42654274761698887 21535065788970769 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_60 : PLift (Path 288265563744960513 ts20 21535065788970769 247631772063033421 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_63 : PLift (Path 288265563744960513 ts20 247631772063033421 263145251243920006 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_66 : PLift (Path 288265563744960513 ts20 263145251243920006 205363196336152462 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_69 : PLift (Path 288265563744960513 ts20 205363196336152462 272305497669715864 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_72 : PLift (Path 288265563744960513 ts20 272305497669715864 85302495539195356 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_75 : PLift (Path 288265563744960513 ts20 85302495539195356 127032334784235322 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_78 : PLift (Path 288265563744960513 ts20 127032334784235322 113930833419103549 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_81 : PLift (Path 288265563744960513 ts20 113930833419103549 39445934010316657 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_84 : PLift (Path 288265563744960513 ts20 39445934010316657 210537309730773718 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_87 : PLift (Path 288265563744960513 ts20 210537309730773718 133716641668775707 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_90 : PLift (Path 288265563744960513 ts20 133716641668775707 168563133697794016 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_93 : PLift (Path 288265563744960513 ts20 168563133697794016 97837419984714364 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_96 : PLift (Path 288265563744960513 ts20 97837419984714364 19667787573963397 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_99 : PLift (Path 288265563744960513 ts20 19667787573963397 133355709164297575 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_102 : PLift (Path 288265563744960513 ts20 133355709164297575 4485636170317555 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_105 : PLift (Path 288265563744960513 ts20 4485636170317555 175118029265116783 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_108 : PLift (Path 288265563744960513 ts20 175118029265116783 244467690234729004 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_111 : PLift (Path 288265563744960513 ts20 244467690234729004 97668016075224958 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_114 : PLift (Path 288265563744960513 ts20 97668016075224958 54171069251673043 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_117 : PLift (Path 288265563744960513 ts20 54171069251673043 185034937784370175 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_120 : PLift (Path 288265563744960513 ts20 185034937784370175 269626827802925281 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_123 : PLift (Path 288265563744960513 ts20 269626827802925281 172967464767200179 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_126 : PLift (Path 288265563744960513 ts20 172967464767200179 58087501912180006 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_129 : PLift (Path 288265563744960513 ts20 58087501912180006 261452802312938281 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_132 : PLift (Path 288265563744960513 ts20 261452802312938281 28122404714570689 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block20_135 : PLift (Path 288265563744960513 ts20 28122404714570689 69973467196838434 3534) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
theorem path20 : Path 288265563744960513 ts20 69973467196838434 69973467196838434 197934 := by
  have v := block20_0.down
    |>.join block20_3.down
    |>.join block20_6.down
    |>.join block20_9.down
    |>.join block20_12.down
    |>.join block20_15.down
    |>.join block20_18.down
    |>.join block20_21.down
    |>.join block20_24.down
    |>.join block20_27.down
    |>.join block20_30.down
    |>.join block20_33.down
    |>.join block20_36.down
    |>.join block20_39.down
    |>.join block20_42.down
    |>.join block20_45.down
    |>.join block20_48.down
    |>.join block20_51.down
    |>.join block20_54.down
    |>.join block20_57.down
    |>.join block20_60.down
    |>.join block20_63.down
    |>.join block20_66.down
    |>.join block20_69.down
    |>.join block20_72.down
    |>.join block20_75.down
    |>.join block20_78.down
    |>.join block20_81.down
    |>.join block20_84.down
    |>.join block20_87.down
    |>.join block20_90.down
    |>.join block20_93.down
    |>.join block20_96.down
    |>.join block20_99.down
    |>.join block20_102.down
    |>.join block20_105.down
    |>.join block20_108.down
    |>.join block20_111.down
    |>.join block20_114.down
    |>.join block20_117.down
    |>.join block20_120.down
    |>.join block20_123.down
    |>.join block20_126.down
    |>.join block20_129.down
    |>.join block20_132.down
    |>.join block20_135.down
  exact v

theorem pass20 {a i j d : ℕ} {B C : ℤ} {entries : List Entry}
    (h : Params a i j 288265563744960513 d 69973467196838434 69973467196838434 B C entries ts20 [(197934,69973467196838434)]) :
    Pass a B C i j := by
  exact certify_path h path20

end WalkFast

/-! ## Reversing the orbit -/

namespace WalkFast
open TernaryOrbit

namespace Mirror

abbrev N : ℕ := 288265563744960513
def d : ℕ := 230131732
def z : ℕ := 69973467196838434

theorem start : (z:ZMod N) = state N d 0 := by
  unfold state N d z
  rw [pow_zero,mul_one]
  reduce_mod_char

theorem half (t : ℕ) : state N d (t+98967) * state N d t = 1 := by
  have h : (z:ZMod N)^2573143 = 1 := by
    unfold z N
    reduce_mod_char
  have hp : state N d t ^ 2573143 = 1 := by
    rw [← zero_add t,state_shift,pow_right_comm,← start,h,one_pow]
  have hm : 2573143 ∣ (3:ℕ)^98967+1 := by decide +kernel
  rw [state_shift,←pow_succ]
  obtain ⟨q,hq⟩ := hm
  rw [hq,pow_mul,hp,one_pow]

def conjugate (r : Signed) : Signed := (-r.1-r.2.1,r.2.1,r.2.2)

theorem paired : (entries20.map Entry.asSigned).map conjugate =
    entries21.map Entry.asSigned := by decide +kernel

theorem shape : ∀ r ∈ entries20.map Entry.asSigned,
    r.2.1=536870911 ∧ (r.1=65536 ∨ r.1= -536936447) := by decide +kernel

theorem normalized {A a : ℤ} (ha : Int.ModEq N A (536870911*a)) (x : ℤ) :
    jacobiSym (A+536870911*x) N =
    jacobiSym 536870911 N * jacobiSym (a+x) N := by
  rw [← jacobiSym.mul_left,mul_add]
  exact jacobiSym.mod_left' (ha.add_right _).eq

theorem invert (A x y : ℤ) (hA : A=65536 ∨ A= -536936447)
    (hxy : Int.ModEq N (x*y) 1) (hx : IsSquare x) :
    jacobiSym (A+536870911*x) N =
    jacobiSym (-A-536870911+536870911*y) N := by
  have aux : ∃ a b : ℤ, Int.ModEq N A (536870911*a) ∧
      Int.ModEq N (-A-536870911) (536870911*b) ∧
      Int.ModEq N (a^3) 1 ∧ Int.ModEq N (a*b) 1 := by
    rcases hA with rfl|rfl
    · exact ⟨288261165161521153,4398583439359,by decide⟩
    · exact ⟨4398583439359,288261165161521153,by decide⟩
  obtain ⟨a,b,ha,hb,h₃,hab⟩ := aux
  rw [normalized ha,normalized hb,QuadraticCharacters.inverse_eq h₃ hab hxy hx]

theorem match_trial (t : ℕ) (r : Signed) (hr : r ∈ entries20.map Entry.asSigned) :
    jacobiSym (r.1 + r.2.1 * 2^(81*d*3^(t+98967)*r.2.2)) N =
    jacobiSym ((conjugate r).1 + (conjugate r).2.1 *
      ((state N d t ^ (conjugate r).2.2).val:ℤ)) N := by
  obtain ⟨hd,hA⟩ := shape r hr
  simp only [conjugate,hd]
  apply invert _ _ _ hA
  · apply (ZMod.intCast_eq_intCast_iff' _ _ N).mp
    push_cast
    rw [ZMod.natCast_zmod_val,pow_mul _ (81*d*3^(t+98967))]
    change state N d (t+98967)^r.2.2 * state N d t^r.2.2 = 1
    rw [←mul_pow,half,one_pow]
  · refine ⟨2^(81*115065866*3^(t+98967)*r.2.2),?_⟩
    rw [← pow_add]
    congr 1
    generalize (3:ℕ)^(t+98967) = q
    unfold d
    ring

end Mirror

theorem mirror21 : Pass 13 13 (-16) 1 2 := by
  obtain ⟨hn,h64,ho,_,_,_,ht,_⟩ := params20
  obtain ⟨he,hall⟩ := path20 _ _ _ ht Mirror.start
  simp only [zero_add] at he hall
  change (Mirror.z : ZMod Mirror.N) = state Mirror.N Mirror.d 197934 at he
  have hclose : (state Mirror.N Mirror.d 197934 - state Mirror.N Mirror.d 0)^64 = 0 := by
    rw [← he,Mirror.start,sub_self,zero_pow (by decide : (64:ℕ) ≠ 0)]
  refine ⟨Mirror.N,Mirror.d,197934,entries21.map Entry.asSigned,hn,by decide,?_,hclose,?_⟩
  · obtain ⟨_,_,_,_,_,_,_,hrows⟩ := params21
    intro t ht'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht'
    obtain ⟨h1,h2,h3,h4⟩ := hrows r hr
    exact ⟨r.h,h1,h2,h3,r.g,r.u,r.e,h4⟩
  · intro t _
    obtain ⟨r,hr,hs⟩ := walk hn (by decide : 0<197934) hclose hall (t+98967)
    refine ⟨Mirror.conjugate r,?_,(Mirror.match_trial t r hr).symm.trans hs⟩
    rw [← Mirror.paired]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩

end WalkFast

/-! ## Orbits at (13, 13, 8) -/

namespace WalkFast
open Kernel

set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

private def block28_0 : PLift (Path 62988033 ts28 19860013 56781040 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_1 : PLift (Path 62988033 ts28 56781040 55537723 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_2 : PLift (Path 62988033 ts28 55537723 25199596 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_3 : PLift (Path 62988033 ts28 25199596 14142214 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_4 : PLift (Path 62988033 ts28 14142214 47921560 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_5 : PLift (Path 62988033 ts28 47921560 46441492 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_6 : PLift (Path 62988033 ts28 46441492 14051251 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_7 : PLift (Path 62988033 ts28 14051251 28711591 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_8 : PLift (Path 62988033 ts28 28711591 45722698 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_9 : PLift (Path 62988033 ts28 45722698 16748362 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_10 : PLift (Path 62988033 ts28 16748362 37371697 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_11 : PLift (Path 62988033 ts28 37371697 26346871 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_12 : PLift (Path 62988033 ts28 26346871 4602712 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_13 : PLift (Path 62988033 ts28 4602712 46136650 1440) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
private def block28_14 : PLift (Path 62988033 ts28 46136650 19860013 1092) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩

theorem path28 : Path 62988033 ts28 19860013 19860013 21252 := by
  have v := block28_0.down
    |>.join block28_1.down
    |>.join block28_2.down
    |>.join block28_3.down
    |>.join block28_4.down
    |>.join block28_5.down
    |>.join block28_6.down
    |>.join block28_7.down
    |>.join block28_8.down
    |>.join block28_9.down
    |>.join block28_10.down
    |>.join block28_11.down
    |>.join block28_12.down
    |>.join block28_13.down
    |>.join block28_14.down
  exact v

theorem pass28 {a i j d : ℕ} {B C : ℤ} {entries : List Entry}
    (h : Params a i j 62988033 d 19860013 19860013 B C entries ts28 [(21252,19860013)]) :
    Pass a B C i j := by
  exact certify_path h path28

private def block29_0 : PLift (Path 62988033 ts29 19860013 25199596 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def block29_3 : PLift (Path 62988033 ts29 25199596 46441492 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def block29_6 : PLift (Path 62988033 ts29 46441492 45722698 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def block29_9 : PLift (Path 62988033 ts29 45722698 26346871 4320) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def block29_12 : PLift (Path 62988033 ts29 26346871 19860013 3972) :=
  ⟨segment_ok (by decide) (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
theorem path29 : Path 62988033 ts29 19860013 19860013 21252 := by
  have v := block29_0.down
    |>.join block29_3.down
    |>.join block29_6.down
    |>.join block29_9.down
    |>.join block29_12.down
  exact v

theorem pass29 {a i j d : ℕ} {B C : ℤ} {entries : List Entry}
    (h : Params a i j 62988033 d 19860013 19860013 B C entries ts29 [(21252,19860013)]) :
    Pass a B C i j := by
  exact certify_path h path29

private def proofData1 : PLift (Kernel.Path 7697721 ts32 1572271 1572271 3366) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk32c0 : Kernel.Path 7697721 ts32 1572271 1572271 3366 := proofData1.down
private def proofData2 : PLift (Kernel.Path 69280257 ts36 32979850 32979850 2956) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk36c0 : Kernel.Path 69280257 ts36 32979850 32979850 2956 := proofData2.down
private def proofData3 : PLift (Kernel.Path 264339201 ts42 34921132 34921132 60) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk42c0 : Kernel.Path 264339201 ts42 34921132 34921132 60 := proofData3.down
theorem walk34c0 : Kernel.Path 69280257 ts34 32979850 32979850 2956 := walk36c0
private def proofData4 : PLift (Kernel.Path 7697721 ts33 1572271 1572271 3366) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk33c0 : Kernel.Path 7697721 ts33 1572271 1572271 3366 := proofData4.down
private def proofData5 : PLift (Kernel.Path 69280257 ts37 32979850 32979850 2956) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk37c0 : Kernel.Path 69280257 ts37 32979850 32979850 2956 := proofData5.down
private def proofData6 : PLift (Kernel.Path 264339201 ts43 34921132 34921132 60) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk43c0 : Kernel.Path 264339201 ts43 34921132 34921132 60 := proofData6.down
theorem walk35c0 : Kernel.Path 69280257 ts35 32979850 32979850 2956 := walk37c0
private def proofData7 : PLift (Kernel.Path 69257133057 ts38 46487597290 46487597290 2916) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk38c0 : Kernel.Path 69257133057 ts38 46487597290 46487597290 2916 := proofData7.down
private def proofData8 : PLift (Kernel.Path 264290817 ts46 104574310 104574310 18) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk46c0 : Kernel.Path 264290817 ts46 104574310 104574310 18 := proofData8.down
private def proofData9 : PLift (Kernel.Path 69257133057 ts39 46487597290 46487597290 2916) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk39c0 : Kernel.Path 69257133057 ts39 46487597290 46487597290 2916 := proofData9.down
private def proofData10 : PLift (Kernel.Path 264290817 ts47 104574310 104574310 18) := ⟨Kernel.segment_ok (by decide) (by decide +kernel)⟩
theorem walk47c0 : Kernel.Path 264290817 ts47 104574310 104574310 18 := proofData10.down
end WalkFast

open WalkFast TernaryOrbit

/-! ## All remaining digit pairs -/

namespace DigitPairs

theorem ok20 : Pass 13 13 (-16) 2 1 := by
  exact pass20 params20
theorem ok21 : Pass 13 13 (-16) 1 2 := by
  exact mirror21
theorem ok28 : Pass 13 13 8 2 1 := by
  exact pass28 params28
theorem ok29 : Pass 13 13 8 1 2 := by
  exact pass29 params29
theorem ok32 : Pass 13 13 8 2 2 := by
  exact Kernel.certify_path params32 walk32c0
theorem ok33 : Pass 13 13 8 1 1 := by
  exact Kernel.certify_path params33 walk33c0
theorem ok34 : Pass 13 13 8 2 0 := by
  exact Kernel.certify_path params34 walk34c0
theorem ok35 : Pass 13 13 8 1 0 := by
  exact Kernel.certify_path params35 walk35c0
theorem ok36 : Pass 8 13 13 0 2 := by
  exact Kernel.certify_path params36 walk36c0
theorem ok37 : Pass 8 13 13 0 1 := by
  exact Kernel.certify_path params37 walk37c0
theorem ok38 : Pass 8 (-11) (-11) 2 2 := by
  exact Kernel.certify_path params38 walk38c0
theorem ok39 : Pass 8 (-11) (-11) 1 1 := by
  exact Kernel.certify_path params39 walk39c0
theorem ok42 : Pass 13 13 8 0 2 := by
  exact Kernel.certify_path params42 walk42c0
theorem ok43 : Pass 13 13 8 0 1 := by
  exact Kernel.certify_path params43 walk43c0
theorem ok46 : Pass 8 13 13 2 2 := by
  exact Kernel.certify_path params46 walk46c0
theorem ok47 : Pass 8 13 13 1 1 := by
  exact Kernel.certify_path params47 walk47c0
theorem dir2 (i j : ℕ) (hi : i<3) (hj : j<3) (hne : i≠0 ∨ j≠0)
    (ha : ¬(i=0 ∨ j=0))
    (hd : i≠j) (hc : ¬((13:ℤ)=(-16) ∧ i+j=3)) : Pass 13 13 (-16) i j := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ok21
  · omega
  · exact ok20
  · omega
theorem dir3 (i j : ℕ) (hi : i<3) (hj : j<3) (hne : i≠0 ∨ j≠0)
    (ha : ¬(i=0 ∨ j=0))
    (hc : ¬((-11:ℤ)=(-11) ∧ i+j=3)) : Pass 8 (-11) (-11) i j := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · omega
  · omega
  · omega
  · omega
  · exact ok39
  · omega
  · omega
  · omega
  · exact ok38
theorem dir6 (i j : ℕ) (hi : i<3) (hj : j<3) (hne : i≠0 ∨ j≠0)
    (hc : ¬((13:ℤ)=8 ∧ i+j=3)) : Pass 13 13 8 i j := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · omega
  · exact ok43
  · exact ok42
  · exact ok35
  · exact ok33
  · exact ok29
  · exact ok34
  · exact ok28
  · exact ok32
theorem dir7 (i j : ℕ) (hi : i<3) (hj : j<3) (hne : i≠0 ∨ j≠0)
    (hc : ¬((13:ℤ)=13 ∧ i+j=3)) : Pass 8 13 13 i j := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
  · omega
  · exact ok37
  · exact ok36
  · exact swapped ok37
  · exact ok47
  · omega
  · exact swapped ok36
  · omega
  · exact ok46

private lemma result {a i j k : ℕ} {B C : ℤ} (hk : 4≤k)
    (hb : -16 ≤ B) (hc : -16 ≤ C) (test : Pass a B C i j) :
    let t := (period a B C).toNat * 3^k
    Excluded a (t*3) (B+t*i) (C+t*j) := by
  dsimp only
  obtain ⟨n,d,l,S,hpos,hl,hdata,hclose,pass⟩ := test
  obtain ⟨q,rfl⟩ : ∃ q, k=q+2 := ⟨k-2,by omega⟩
  obtain ⟨r,hr,hneg⟩ := walk hpos hl hclose pass q
  obtain ⟨h,hm,hs,he,prep⟩ := hdata r hr
  have hfactor : 81*d*3^q*r.2.2 = 81*d*r.2.2*3^q := by ring
  have hs' : 32 ≤ 81*d*3^q*r.2.2 := by
    rw [hfactor]
    exact hs.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he' : 6 ∣ 81*d*3^q*r.2.2 := by
    rw [hfactor]
    exact dvd_mul_of_dvd_left he _
  have hm' : (period a B C).toNat * 3^(q+2) = 81*d*3^q*r.2.2*2*h := by
    rw [pow_add,show 3^2 = 9 by decide,mul_comm (3^q), ← mul_assoc, hm]
    ring
  have hp := show 0 < period a B C by unfold period H; split <;> decide
  have hp' : 0 < (period a B C).toNat := by omega
  apply ternaryTransfer hm' (by positivity) hb hc
  exact (linearReduction prep hs' he').trans hneg

end DigitPairs

open DigitPairs

theorem result : _root_.FourOnes.Reduction.TernaryTests := by
  intro a B C i j k hk hi hj hij h
  refine DigitPairs.result (a:=a) (B:=B) (C:=C) (i:=i) (j:=j) hk (by omega) (by omega) ?_

  rcases h with ⟨rfl,rfl,hc,h⟩|⟨rfl,rfl,h⟩
  · rcases h with rfl|⟨rfl,hi',hj'⟩
    · exact dir7 i j hi hj hij (by omega)
    · exact dir3 i j hi hj hij (by omega) (by omega)
  · rcases h with rfl|⟨rfl,h1,h2,h3⟩
    · exact dir6 i j hi hj hij (by omega)
    · exact dir2 i j hi hj hij (by omega) h3 (by omega)

end TernaryLifting
