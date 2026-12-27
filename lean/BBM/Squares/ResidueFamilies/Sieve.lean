import BBM.Squares.Reduction

/-!
# Residue sieve modulo 5040
-/

namespace BBM.Squares

open Reduction (Families Large)

namespace ResidueFamilies

/-! ## The three families modulo 5040 -/

section
namespace Sieve

abbrev M : Nat := 5040
abbrev Triple := Nat × Nat × Nat
abbrev Test := Nat → Nat → Nat → Bool
def free55440 : List Triple := [(1, 55428, 55433), (1, 55433, 55428), (1, 55434, 55439), (1, 55435, 55435), (1, 55439, 55434), (3, 3, 5), (3, 3, 9), (3, 5, 3), (3, 5, 7), (3, 7, 5), (3, 9, 3), (5, 3, 3), (5, 3, 7), (5, 6, 7), (5, 7, 3), (5, 7, 6), (5, 7, 11), (5, 11, 7), (5, 12, 13), (5, 13, 12), (5, 55435, 55435), (6, 5, 7), (6, 7, 5), (7, 3, 5), (7, 5, 3), (7, 5, 6), (7, 5, 11), (7, 6, 5), (7, 11, 5), (9, 3, 3), (11, 5, 7), (11, 7, 5), (12, 5, 13), (12, 13, 5), (13, 5, 12), (13, 12, 5), (55428, 1, 55433), (55428, 55433, 1), (55433, 1, 55428), (55433, 55428, 1), (55434, 1, 55439), (55434, 55439, 1), (55435, 1, 55435), (55435, 5, 55435), (55435, 55435, 1), (55435, 55435, 5), (55439, 1, 55434), (55439, 55434, 1)]
def free720720 : List Triple := [(0, 1, 5), (0, 5, 1), (1, 0, 5), (1, 5, 0), (5, 0, 1), (5, 1, 0)]
def low : List Triple := [(4, 5, 5), (4, 27713, 27713), (5, 4, 5), (5, 5, 4), (5, 5, 10), (5, 5, 27712), (5, 7, 7), (5, 10, 5), (5, 27712, 5), (6, 3, 3), (6, 9, 9), (6, 27711, 27711), (7, 5, 7), (7, 7, 5), (7, 7, 14), (7, 7, 27710), (7, 11, 11), (7, 14, 7), (7, 27710, 7), (10, 5, 5), (10, 17, 17), (10, 27707, 27707), (11, 7, 11), (11, 11, 7), (11, 11, 22), (11, 11, 27706), (11, 19, 19), (11, 22, 11), (11, 27706, 11)]

def norm (m a b c : Nat) : Triple := (a%m,b%m,c%m)

def reject : Test := fun _ _ _ => false

def fam (a b c : Nat) : Bool :=
  a == b && ((2*a)%M == c || (a+3)%M == (2*c)%M || ((a+c+3)%M == 0 && c%2 == 0))

def small (a : Nat) : Bool := [4,5,6,7,10,11].contains a

end Sieve
end

section
namespace Sieve.Plain
open Sieve

set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

def tests : ℕ → List ℕ
  | 12 => [3, 5, 7, 13]
  | 84 => [29, 43, 113, 127, 337, 1429, 5419, 14449]
  | 420 => [11, 31, 41, 61, 71, 151, 211, 281, 331, 421, 1321, 29191]
  | 1260 => [19, 37, 73, 109, 181, 631, 2521]
  | 2520 => [17, 241, 433, 1009, 3361, 21169]
  | 5040 => [97, 257, 577, 673, 2017, 4481, 5153, 13441, 34273]
  | 10080 => [193, 449, 1153, 2689, 6337, 20161, 23041, 37441]
  | 30240 => [271, 379, 541, 757, 811, 2161, 7561, 8641, 12097, 15121, 21601, 30241, 49681]
  | 25200 => [101, 251, 401, 601, 701, 1051, 1201, 1601, 1801, 2801, 4051, 4201, 4801, 6301, 7351, 8101, 12601, 14401, 25601, 39551, 55201, 63901, 79201, 100801, 110251, 115201]
  | 35280 => [197, 491, 883, 1471, 3137, 3529, 5881, 7057, 7841, 8821, 22051, 35281, 41161, 50177, 78401, 84673, 101921, 126127, 141121]
  | 55440 => [23, 67, 89, 199, 353, 397, 463, 617, 661, 683, 881, 991, 2113, 2311, 2971, 3169, 3191, 3301, 3697, 4621, 5281, 5347, 7393, 8317, 8581, 9241, 13553, 14323, 18481, 20857, 29569, 30493, 42373, 47521, 55441, 78233, 109121, 110881, 148721]
  | 110880 => [193, 449, 1153, 2689, 6337, 20161, 23041, 37441]
  | 221760 => [641, 1409, 3457, 9857, 21121, 26881]
  | 720720 => [53, 79, 131, 157, 313, 521, 547, 859, 911, 937, 1093, 1171, 1249, 1613, 1873, 2003, 2081, 2341, 2731, 2861, 3121, 3433, 4733, 4993, 6007, 6553, 7489, 7723, 8009, 8191, 8737, 11467, 11701, 13729, 14561, 16381, 20021, 20593, 21061, 21841]
  | _ => []

def euler (y p : ℕ) : ℕ :=
  let k := (p-1)/2
  if k < 256 then y^k % p else
    (y^(k%128) * (y^128 % p)^(k/128)) % p

def passes (s : ℕ) : List ℕ → Bool
  | [] => true
  | p::ps =>
    let y := s%p
    (y == 0 || euler y p == 1) && passes s ps

def step (m q : ℕ) (next : Test) (a b c : ℕ) : Bool :=
  let ps := tests (m*q)
  (List.range q).all fun i => (List.range q).all fun j => (List.range q).all fun k =>
    let A := a+m*i
    let B := b+m*j
    let C := c+m*k
    !passes (1+2^A+2^B+2^C) ps || next A B C

def last (a b c : ℕ) : Bool :=
  free55440.contains (a,b,c) ||
    step 55440 2 (step 110880 2 reject) a b c ||
    step 55440 13 (fun i j k => free720720.contains (i,j,k)) a b c

def atBase (a b c : ℕ) : Bool :=
  if fam a b c || fam a c b || fam b c a then
    !small a || step M 11 (fun i j k => i != a || low.contains (norm 27720 i j k)) a b c
  else
    step M 2 (step 10080 3 reject) a b c ||
    step M 5 reject a b c || step M 7 reject a b c ||
    step M 11 last a b c

def check (a b c : ℕ) : Bool :=
  !passes (1+2^a+2^b+2^c) (tests 12) ||
    step 12 7 (step 84 5 (step 420 3 (step 1260 2 (step 2520 2 atBase)))) a b c

def row (a c : ℕ) : Bool := (List.range 12).all fun b => check a b c
def slice (a b c i : ℕ) : Bool :=
  (List.range 7).all fun j => (List.range 7).all fun k =>
    let A := a+12*i
    let B := b+12*j
    let C := c+12*k
    !passes (1+2^A+2^B+2^C) (tests 84) ||
      step 84 5 (step 420 3 (step 1260 2 (step 2520 2 atBase))) A B C

def thin (i j : ℕ) : Bool :=
  (List.range 7).all fun k =>
    let A := 3+12*i
    let B := 3+12*j
    let C := 3+12*k
    !passes (1+2^A+2^B+2^C) (tests 84) ||
      step 84 5 (step 420 3 (step 1260 2 (step 2520 2 atBase))) A B C

theorem together {i : ℕ}
    (h0 : thin i 0 = true)
    (h1 : thin i 1 = true)
    (h2 : thin i 2 = true)
    (h3 : thin i 3 = true)
    (h4 : thin i 4 = true)
    (h5 : thin i 5 = true)
    (h6 : thin i 6 = true) : slice 3 3 3 i = true := by
  change (List.range 7).all (thin i) = true
  apply List.all_eq_true.mpr
  intro j hj
  have : j < 7 := List.mem_range.mp hj
  interval_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem pieces {a b c : ℕ}
    (h0 : slice a b c 0 = true) (h1 : slice a b c 1 = true) (h2 : slice a b c 2 = true)
    (h3 : slice a b c 3 = true) (h4 : slice a b c 4 = true) (h5 : slice a b c 5 = true)
    (h6 : slice a b c 6 = true) : check a b c = true := by
  rw [check, Bool.or_eq_true]
  right
  change (List.range 7).all (slice a b c) = true
  apply List.all_eq_true.mpr
  intro i hi
  have : i < 7 := List.mem_range.mp hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem whole {a c : ℕ}
    (h0 : check a 0 c = true) (h1 : check a 1 c = true) (h2 : check a 2 c = true)
    (h3 : check a 3 c = true) (h4 : check a 4 c = true) (h5 : check a 5 c = true)
    (h6 : check a 6 c = true) (h7 : check a 7 c = true) (h8 : check a 8 c = true)
    (h9 : check a 9 c = true) (h10 : check a 10 c = true) (h11 : check a 11 c = true) : row a c = true := by
  apply List.all_eq_true.mpr
  intro n hn
  have : n < 12 := List.mem_range.mp hn
  interval_cases n
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11

end Sieve.Plain
end

section
namespace Sieve.Plain
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

def periods : List ℕ := [12,84,420,1260,2520,5040,10080,30240,25200,35280,55440,110880,221760,720720]

private def ValidPeriod (m : ℕ) : Prop := ∀ p ∈ tests m,
    2 ≤ p ∧ p < 400^2 ∧ p%2=1 ∧ 2^m%p=1 ∧
    ∀ d ∈ List.range 400, 2 ≤ d → d < p → p%d ≠ 0

private def v12 : PLift (ValidPeriod 12) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v84 : PLift (ValidPeriod 84) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v420 : PLift (ValidPeriod 420) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v1260 : PLift (ValidPeriod 1260) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v2520 : PLift (ValidPeriod 2520) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v5040 : PLift (ValidPeriod 5040) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v10080 : PLift (ValidPeriod 10080) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v30240 : PLift (ValidPeriod 30240) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v25200 : PLift (ValidPeriod 25200) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v35280 : PLift (ValidPeriod 35280) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v55440 : PLift (ValidPeriod 55440) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v110880 : PLift (ValidPeriod 110880) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v221760 : PLift (ValidPeriod 221760) := ⟨by unfold ValidPeriod; decide +kernel⟩
private def v720720 : PLift (ValidPeriod 720720) := ⟨by unfold ValidPeriod; decide +kernel⟩

private theorem cert : ∀ m ∈ periods, ValidPeriod m := by
  intro m hm
  simp only [periods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact v12.down
  · exact v84.down
  · exact v420.down
  · exact v1260.down
  · exact v2520.down
  · exact v5040.down
  · exact v10080.down
  · exact v30240.down
  · exact v25200.down
  · exact v35280.down
  · exact v55440.down
  · exact v110880.down
  · exact v221760.down
  · exact v720720.down

theorem valid : ∀ m ∈ periods, ∀ p ∈ tests m, p.Prime ∧ p%2=1 ∧ 2^m%p=1 := by
  intro m hm p hp
  obtain ⟨hl,hu,ho,he,h⟩ := cert m hm p hp
  refine ⟨Nat.prime_def_le_sqrt.mpr ⟨hl,?_⟩,ho,he⟩
  intro d hd hd' hdiv
  have hs : Nat.sqrt p < 400 := Nat.sqrt_lt.mpr hu
  exact h d (List.mem_range.mpr (hd'.trans_lt hs)) hd (hd'.trans_lt (Nat.sqrt_lt_self hl)) (Nat.mod_eq_zero_of_dvd hdiv)

end Sieve.Plain
end

/-! ## Checks for the six odd residues modulo 12 -/

section
namespace Sieve.Plain
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

private def s9b5 : PLift (check 0 5 1 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData9 : PLift (row 0 1 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s9b5.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r1_0 : row 0 1 = true := proofData9.down
private def s10b2 : PLift (check 1 2 1 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s10b8 : PLift (check 1 8 1 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData10 : PLift (row 1 1 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  s10b2.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s10b8.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r1_1 : row 1 1 = true := proofData10.down
private def s11b1 : PLift (check 2 1 1 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData11 : PLift (row 2 1 = true) := ⟨whole
  (by decide +kernel)
  s11b1.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r1_2 : row 2 1 = true := proofData11.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData12 : PLift (row 3 1 = true) := ⟨by decide +kernel⟩
private theorem r1_3 : row 3 1 = true := proofData12.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData13 : PLift (row 4 1 = true) := ⟨by decide +kernel⟩
private theorem r1_4 : row 4 1 = true := proofData13.down
private def s14b0 : PLift (check 5 0 1 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData14 : PLift (row 5 1 = true) := ⟨whole
  s14b0.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r1_5 : row 5 1 = true := proofData14.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData15 : PLift (row 6 1 = true) := ⟨by decide +kernel⟩
private theorem r1_6 : row 6 1 = true := proofData15.down
private def s16b7 : PLift (check 7 7 1 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData16 : PLift (row 7 1 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s16b7.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r1_7 : row 7 1 = true := proofData16.down
private def s17b1 : PLift (check 8 1 1 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData17 : PLift (row 8 1 = true) := ⟨whole
  (by decide +kernel)
  s17b1.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r1_8 : row 8 1 = true := proofData17.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData18 : PLift (row 9 1 = true) := ⟨by decide +kernel⟩
private theorem r1_9 : row 9 1 = true := proofData18.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData19 : PLift (row 10 1 = true) := ⟨by decide +kernel⟩
private theorem r1_10 : row 10 1 = true := proofData19.down
private def s20b11 : PLift (check 11 11 1 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData20 : PLift (row 11 1 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s20b11.down⟩
private theorem r1_11 : row 11 1 = true := proofData20.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
theorem sec1 : ∀ a ∈ List.range 12, row a 1 = true := by
  intro a ha
  have : a < 12 := List.mem_range.mp ha
  interval_cases a
  · exact r1_0
  · exact r1_1
  · exact r1_2
  · exact r1_3
  · exact r1_4
  · exact r1_5
  · exact r1_6
  · exact r1_7
  · exact r1_8
  · exact r1_9
  · exact r1_10
  · exact r1_11

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData21 : PLift (row 0 3 = true) := ⟨by decide +kernel⟩
private theorem r3_0 : row 0 3 = true := proofData21.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData22 : PLift (row 1 3 = true) := ⟨by decide +kernel⟩
private theorem r3_1 : row 1 3 = true := proofData22.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData23 : PLift (row 2 3 = true) := ⟨by decide +kernel⟩
private theorem r3_2 : row 2 3 = true := proofData23.down
private def s24b3i0 : PLift (slice 3 3 3 0 = true) := ⟨by apply together <;> decide +kernel⟩
private def s24b3i1 : PLift (slice 3 3 3 1 = true) := ⟨by apply together <;> decide +kernel⟩
private def s24b3i2 : PLift (slice 3 3 3 2 = true) := ⟨by apply together <;> decide +kernel⟩
private def s24b3i3 : PLift (slice 3 3 3 3 = true) := ⟨by apply together <;> decide +kernel⟩
private def s24b3i4 : PLift (slice 3 3 3 4 = true) := ⟨by apply together <;> decide +kernel⟩
private def s24b3i5 : PLift (slice 3 3 3 5 = true) := ⟨by apply together <;> decide +kernel⟩
private def s24b3i6 : PLift (slice 3 3 3 6 = true) := ⟨by apply together <;> decide +kernel⟩
private def s24b5 : PLift (check 3 5 3 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s24b6 : PLift (check 3 6 3 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s24b9 : PLift (check 3 9 3 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData24 : PLift (row 3 3 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (pieces s24b3i0.down s24b3i1.down s24b3i2.down s24b3i3.down s24b3i4.down s24b3i5.down s24b3i6.down)
  (by decide +kernel)
  s24b5.down
  s24b6.down
  (by decide +kernel)
  (by decide +kernel)
  s24b9.down
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r3_3 : row 3 3 = true := proofData24.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData25 : PLift (row 4 3 = true) := ⟨by decide +kernel⟩
private theorem r3_4 : row 4 3 = true := proofData25.down
private def s26b3 : PLift (check 5 3 3 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData26 : PLift (row 5 3 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s26b3.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r3_5 : row 5 3 = true := proofData26.down
private def s27b3 : PLift (check 6 3 3 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData27 : PLift (row 6 3 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s27b3.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r3_6 : row 6 3 = true := proofData27.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData28 : PLift (row 7 3 = true) := ⟨by decide +kernel⟩
private theorem r3_7 : row 7 3 = true := proofData28.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData29 : PLift (row 8 3 = true) := ⟨by decide +kernel⟩
private theorem r3_8 : row 8 3 = true := proofData29.down
private def s30b3 : PLift (check 9 3 3 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData30 : PLift (row 9 3 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s30b3.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r3_9 : row 9 3 = true := proofData30.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData31 : PLift (row 10 3 = true) := ⟨by decide +kernel⟩
private theorem r3_10 : row 10 3 = true := proofData31.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData32 : PLift (row 11 3 = true) := ⟨by decide +kernel⟩
private theorem r3_11 : row 11 3 = true := proofData32.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
theorem sec3 : ∀ a ∈ List.range 12, row a 3 = true := by
  intro a ha
  have : a < 12 := List.mem_range.mp ha
  interval_cases a
  · exact r3_0
  · exact r3_1
  · exact r3_2
  · exact r3_3
  · exact r3_4
  · exact r3_5
  · exact r3_6
  · exact r3_7
  · exact r3_8
  · exact r3_9
  · exact r3_10
  · exact r3_11

private def s33b1 : PLift (check 0 1 5 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData33 : PLift (row 0 5 = true) := ⟨whole
  (by decide +kernel)
  s33b1.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r5_0 : row 0 5 = true := proofData33.down
private def s34b0 : PLift (check 1 0 5 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData34 : PLift (row 1 5 = true) := ⟨whole
  s34b0.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r5_1 : row 1 5 = true := proofData34.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData35 : PLift (row 2 5 = true) := ⟨by decide +kernel⟩
private theorem r5_2 : row 2 5 = true := proofData35.down
private def s36b3 : PLift (check 3 3 5 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData36 : PLift (row 3 5 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s36b3.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r5_3 : row 3 5 = true := proofData36.down
private def s37b5 : PLift (check 4 5 5 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData37 : PLift (row 4 5 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s37b5.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r5_4 : row 4 5 = true := proofData37.down
private def s38b4 : PLift (check 5 4 5 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s38b10 : PLift (check 5 10 5 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData38 : PLift (row 5 5 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s38b4.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s38b10.down
  (by decide +kernel)⟩
private theorem r5_5 : row 5 5 = true := proofData38.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData39 : PLift (row 6 5 = true) := ⟨by decide +kernel⟩
private theorem r5_6 : row 6 5 = true := proofData39.down
private def s40b7 : PLift (check 7 7 5 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData40 : PLift (row 7 5 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s40b7.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r5_7 : row 7 5 = true := proofData40.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData41 : PLift (row 8 5 = true) := ⟨by decide +kernel⟩
private theorem r5_8 : row 8 5 = true := proofData41.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData42 : PLift (row 9 5 = true) := ⟨by decide +kernel⟩
private theorem r5_9 : row 9 5 = true := proofData42.down
private def s43b5 : PLift (check 10 5 5 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData43 : PLift (row 10 5 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s43b5.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r5_10 : row 10 5 = true := proofData43.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData44 : PLift (row 11 5 = true) := ⟨by decide +kernel⟩
private theorem r5_11 : row 11 5 = true := proofData44.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
theorem sec5 : ∀ a ∈ List.range 12, row a 5 = true := by
  intro a ha
  have : a < 12 := List.mem_range.mp ha
  interval_cases a
  · exact r5_0
  · exact r5_1
  · exact r5_2
  · exact r5_3
  · exact r5_4
  · exact r5_5
  · exact r5_6
  · exact r5_7
  · exact r5_8
  · exact r5_9
  · exact r5_10
  · exact r5_11

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData45 : PLift (row 0 7 = true) := ⟨by decide +kernel⟩
private theorem r7_0 : row 0 7 = true := proofData45.down
private def s46b7 : PLift (check 1 7 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData46 : PLift (row 1 7 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s46b7.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r7_1 : row 1 7 = true := proofData46.down
private def s47b7 : PLift (check 2 7 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData47 : PLift (row 2 7 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s47b7.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r7_2 : row 2 7 = true := proofData47.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData48 : PLift (row 3 7 = true) := ⟨by decide +kernel⟩
private theorem r7_3 : row 3 7 = true := proofData48.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData49 : PLift (row 4 7 = true) := ⟨by decide +kernel⟩
private theorem r7_4 : row 4 7 = true := proofData49.down
private def s50b7 : PLift (check 5 7 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData50 : PLift (row 5 7 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s50b7.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r7_5 : row 5 7 = true := proofData50.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData51 : PLift (row 6 7 = true) := ⟨by decide +kernel⟩
private theorem r7_6 : row 6 7 = true := proofData51.down
private def s52b1 : PLift (check 7 1 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s52b2 : PLift (check 7 2 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s52b5 : PLift (check 7 5 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s52b11 : PLift (check 7 11 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData52 : PLift (row 7 7 = true) := ⟨whole
  (by decide +kernel)
  s52b1.down
  s52b2.down
  (by decide +kernel)
  (by decide +kernel)
  s52b5.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s52b11.down⟩
private theorem r7_7 : row 7 7 = true := proofData52.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData53 : PLift (row 8 7 = true) := ⟨by decide +kernel⟩
private theorem r7_8 : row 8 7 = true := proofData53.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData54 : PLift (row 9 7 = true) := ⟨by decide +kernel⟩
private theorem r7_9 : row 9 7 = true := proofData54.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData55 : PLift (row 10 7 = true) := ⟨by decide +kernel⟩
private theorem r7_10 : row 10 7 = true := proofData55.down
private def s56b7 : PLift (check 11 7 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s56b11 : PLift (check 11 11 7 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData56 : PLift (row 11 7 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s56b7.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s56b11.down⟩
private theorem r7_11 : row 11 7 = true := proofData56.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
theorem sec7 : ∀ a ∈ List.range 12, row a 7 = true := by
  intro a ha
  have : a < 12 := List.mem_range.mp ha
  interval_cases a
  · exact r7_0
  · exact r7_1
  · exact r7_2
  · exact r7_3
  · exact r7_4
  · exact r7_5
  · exact r7_6
  · exact r7_7
  · exact r7_8
  · exact r7_9
  · exact r7_10
  · exact r7_11

private def s57b9 : PLift (check 0 9 9 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData57 : PLift (row 0 9 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s57b9.down
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r9_0 : row 0 9 = true := proofData57.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData58 : PLift (row 1 9 = true) := ⟨by decide +kernel⟩
private theorem r9_1 : row 1 9 = true := proofData58.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData59 : PLift (row 2 9 = true) := ⟨by decide +kernel⟩
private theorem r9_2 : row 2 9 = true := proofData59.down
private def s60b3 : PLift (check 3 3 9 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData60 : PLift (row 3 9 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s60b3.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r9_3 : row 3 9 = true := proofData60.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData61 : PLift (row 4 9 = true) := ⟨by decide +kernel⟩
private theorem r9_4 : row 4 9 = true := proofData61.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData62 : PLift (row 5 9 = true) := ⟨by decide +kernel⟩
private theorem r9_5 : row 5 9 = true := proofData62.down
private def s63b9 : PLift (check 6 9 9 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData63 : PLift (row 6 9 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s63b9.down
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r9_6 : row 6 9 = true := proofData63.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData64 : PLift (row 7 9 = true) := ⟨by decide +kernel⟩
private theorem r9_7 : row 7 9 = true := proofData64.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData65 : PLift (row 8 9 = true) := ⟨by decide +kernel⟩
private theorem r9_8 : row 8 9 = true := proofData65.down
private def s66b0 : PLift (check 9 0 9 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s66b6 : PLift (check 9 6 9 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData66 : PLift (row 9 9 = true) := ⟨whole
  s66b0.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s66b6.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)⟩
private theorem r9_9 : row 9 9 = true := proofData66.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData67 : PLift (row 10 9 = true) := ⟨by decide +kernel⟩
private theorem r9_10 : row 10 9 = true := proofData67.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData68 : PLift (row 11 9 = true) := ⟨by decide +kernel⟩
private theorem r9_11 : row 11 9 = true := proofData68.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
theorem sec9 : ∀ a ∈ List.range 12, row a 9 = true := by
  intro a ha
  have : a < 12 := List.mem_range.mp ha
  interval_cases a
  · exact r9_0
  · exact r9_1
  · exact r9_2
  · exact r9_3
  · exact r9_4
  · exact r9_5
  · exact r9_6
  · exact r9_7
  · exact r9_8
  · exact r9_9
  · exact r9_10
  · exact r9_11

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData69 : PLift (row 0 11 = true) := ⟨by decide +kernel⟩
private theorem r11_0 : row 0 11 = true := proofData69.down
private def s70b11 : PLift (check 1 11 11 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData70 : PLift (row 1 11 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s70b11.down⟩
private theorem r11_1 : row 1 11 = true := proofData70.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData71 : PLift (row 2 11 = true) := ⟨by decide +kernel⟩
private theorem r11_2 : row 2 11 = true := proofData71.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData72 : PLift (row 3 11 = true) := ⟨by decide +kernel⟩
private theorem r11_3 : row 3 11 = true := proofData72.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData73 : PLift (row 4 11 = true) := ⟨by decide +kernel⟩
private theorem r11_4 : row 4 11 = true := proofData73.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData74 : PLift (row 5 11 = true) := ⟨by decide +kernel⟩
private theorem r11_5 : row 5 11 = true := proofData74.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData75 : PLift (row 6 11 = true) := ⟨by decide +kernel⟩
private theorem r11_6 : row 6 11 = true := proofData75.down
private def s76b7 : PLift (check 7 7 11 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s76b11 : PLift (check 7 11 11 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData76 : PLift (row 7 11 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s76b7.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s76b11.down⟩
private theorem r11_7 : row 7 11 = true := proofData76.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData77 : PLift (row 8 11 = true) := ⟨by decide +kernel⟩
private theorem r11_8 : row 8 11 = true := proofData77.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
private def proofData78 : PLift (row 9 11 = true) := ⟨by decide +kernel⟩
private theorem r11_9 : row 9 11 = true := proofData78.down
private def s79b11 : PLift (check 10 11 11 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData79 : PLift (row 10 11 = true) := ⟨whole
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s79b11.down⟩
private theorem r11_10 : row 10 11 = true := proofData79.down
private def s80b1 : PLift (check 11 1 11 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s80b7 : PLift (check 11 7 11 = true) := ⟨by apply pieces <;> decide +kernel⟩
private def s80b10 : PLift (check 11 10 11 = true) := ⟨by apply pieces <;> decide +kernel⟩
set_option maxHeartbeats 40000000 in
private def proofData80 : PLift (row 11 11 = true) := ⟨whole
  (by decide +kernel)
  s80b1.down
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  (by decide +kernel)
  s80b7.down
  (by decide +kernel)
  (by decide +kernel)
  s80b10.down
  (by decide +kernel)⟩
private theorem r11_11 : row 11 11 = true := proofData80.down
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
theorem sec11 : ∀ a ∈ List.range 12, row a 11 = true := by
  intro a ha
  have : a < 12 := List.mem_range.mp ha
  interval_cases a
  · exact r11_0
  · exact r11_1
  · exact r11_2
  · exact r11_3
  · exact r11_4
  · exact r11_5
  · exact r11_6
  · exact r11_7
  · exact r11_8
  · exact r11_9
  · exact r11_10
  · exact r11_11
end Sieve.Plain
end

section
namespace Sieve
open Plain

theorem checked (a : ℕ) (ha : a < 12) (c : ℕ) (hc : c < 12) (ho : c%2=1) :
    row a c = true := by
  have h : c=1 ∨ c=3 ∨ c=5 ∨ c=7 ∨ c=9 ∨ c=11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact sec1 a (List.mem_range.mpr ha)
  · exact sec3 a (List.mem_range.mpr ha)
  · exact sec5 a (List.mem_range.mpr ha)
  · exact sec7 a (List.mem_range.mpr ha)
  · exact sec9 a (List.mem_range.mpr ha)
  · exact sec11 a (List.mem_range.mpr ha)

end Sieve
end

section
def FamilyInput : Prop := ∀ x a b c, Large x a b c → c%2 = 1 → a≠3 →
  8≤a ∧ a≠10 ∧ a≠11 ∧ Families a b c

end

end ResidueFamilies

end BBM.Squares
