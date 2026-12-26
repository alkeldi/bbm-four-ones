import Squares.Reductions
import Squares.QuadraticCharacters

/-!
# Binary lifting and exceptional triples

Exclude binary departures from the reference pairs and settle the special
cases with smallest positive exponent 9, 12 or 15.
-/

namespace BinaryLifting

open FourOnes.Lifting (H Levels rep Excluded)
open QuadraticCharacters (checkSign sign_ok toSign)

namespace OrbitSign
set_option maxHeartbeats 20000000

private theorem mod16769023 : QuadraticCharacters.Valid 16769023 [16769023] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s16769023 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 31) 16769023) 64) (Nat.pow a 62)) 16769023) 64) (Nat.pow a 63)) 16769023) 64) (Nat.pow a 63)) 16769023)) (1)
theorem s16769023_eq (a : ℕ) : s16769023 a = jacobiSym a 16769023 := by
  rw [← QuadraticCharacters.calc_eq mod16769023]; rfl
private theorem mod68501 : QuadraticCharacters.Valid 68501 [68501] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s68501 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 8) 68501) 64) (Nat.pow a 23)) 68501) 64) (Nat.pow a 10)) 68501)) (1)
theorem s68501_eq (a : ℕ) : s68501 a = jacobiSym a 68501 := by
  rw [← QuadraticCharacters.calc_eq mod68501]; rfl
private theorem mod3001 : QuadraticCharacters.Valid 3001 [3001] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s3001 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 23) 3001) 64) (Nat.pow a 28)) 3001)) (1)
theorem s3001_eq (a : ℕ) : s3001 a = jacobiSym a 3001 := by
  rw [← QuadraticCharacters.calc_eq mod3001]; rfl
private theorem mod1945 : QuadraticCharacters.Valid 1945 [5, 389] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s1945 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 2) 5)) (Int.mul (toSign (Nat.mod (Nat.pow a 194) 389)) (1))
theorem s1945_eq (a : ℕ) : s1945 a = jacobiSym a 1945 := by
  rw [← QuadraticCharacters.calc_eq mod1945]; rfl
private theorem mod65 : QuadraticCharacters.Valid 65 [5, 13] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s65 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 2) 5)) (Int.mul (toSign (Nat.mod (Nat.pow a 6) 13)) (1))
theorem s65_eq (a : ℕ) : s65 a = jacobiSym a 65 := by
  rw [← QuadraticCharacters.calc_eq mod65]; rfl
private theorem mod53 : QuadraticCharacters.Valid 53 [53] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s53 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 26) 53)) (1)
theorem s53_eq (a : ℕ) : s53 a = jacobiSym a 53 := by
  rw [← QuadraticCharacters.calc_eq mod53]; rfl

def fast (n a : ℕ) : ℤ :=
  if n == 16769023 then s16769023 a else
  if n == 68501 then s68501 a else
  if n == 3001 then s3001 a else
  if n == 1945 then s1945 a else
  if n == 65 then s65 a else
  if n == 53 then s53 a else
  jacobiSym a n

set_option maxHeartbeats 2000000 in
theorem fast_eq (n a : ℕ) : fast n a = jacobiSym a n := by
  unfold fast
  by_cases h16769023 : (n == 16769023) = true
  · rw [if_pos h16769023]; rw [beq_iff_eq] at h16769023; subst n; exact s16769023_eq a
  rw [if_neg h16769023]
  by_cases h68501 : (n == 68501) = true
  · rw [if_pos h68501]; rw [beq_iff_eq] at h68501; subst n; exact s68501_eq a
  rw [if_neg h68501]
  by_cases h3001 : (n == 3001) = true
  · rw [if_pos h3001]; rw [beq_iff_eq] at h3001; subst n; exact s3001_eq a
  rw [if_neg h3001]
  by_cases h1945 : (n == 1945) = true
  · rw [if_pos h1945]; rw [beq_iff_eq] at h1945; subst n; exact s1945_eq a
  rw [if_neg h1945]
  by_cases h65 : (n == 65) = true
  · rw [if_pos h65]; rw [beq_iff_eq] at h65; subst n; exact s65_eq a
  rw [if_neg h65]
  by_cases h53 : (n == 53) = true
  · rw [if_pos h53]; rw [beq_iff_eq] at h53; subst n; exact s53_eq a
  rw [if_neg h53]
end OrbitSign

theorem OrbitSign.rewrite (a : ℤ) (n : ℕ) (hn : 0 < n) :
    jacobiSym a n = OrbitSign.fast n (a%n).toNat := by
  rw [OrbitSign.fast_eq,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),← jacobiSym.mod_left]

/-! ## The two low binary digits at (9, 9, −12) -/

namespace BinaryNine

def modulus (T i : ℕ) : ℕ :=
  if i%2=0 then T+1 else T^2+1

def residue (T h i j : ℕ) : ℕ :=
  513*4096+2097152*T^((h*i)%4)+T^((h*j)%4)

def Negatives (M : ℕ) : Prop :=
  ∀ k i j : ℕ, 3 ≤ k → i < 4 → j < 4 → (i%2 ≠ 0 ∨ j%2 ≠ 0) →
    ∃ d h : ℕ, M=d*h ∧ 0<d ∧
      let T := 2^(d*2^k)
      jacobiSym (residue T h i j) (modulus T i) = -1

lemma order_four (T i : ℕ) :
    (T:ZMod (modulus T i))^4 = 1 := by
  suffices ∀ n : ℕ, (n=T+1 ∨ n=T^2+1) → (T:ZMod n)^4=1 from
    this _ (by unfold modulus; split <;> simp)
  rintro n (rfl|rfl)
  · have h := ZMod.natCast_self (T+1)
    push_cast at h
    rw [eq_neg_of_add_eq_zero_left h]
    ring
  · have h := ZMod.natCast_self (T^2+1)
    push_cast at h
    rw [show 4=2*2 by rfl,pow_mul,eq_neg_of_add_eq_zero_left h]
    ring

lemma reduce_power (k d h i u : ℕ) (hi : u%4=i) :
    let T := 2^(d*2^k)
    ∀ j : ℕ, (2:ZMod (modulus T j))^(d*h*2^k*u) = (T:ZMod (modulus T j))^((h*i)%4) := by
  intro T j
  have he : d*h*2^k*u=d*2^k*(h*u) := by ring
  have ht : (2:ZMod (modulus T j))^(d*2^k) = T := by unfold T; push_cast; rfl
  rw [he,pow_mul,ht,pow_eq_pow_mod (h*u) (order_four T j)]
  have hr : h*u%4=h*i%4 := Nat.ModEq.mul_left h (by rw [← hi]; exact (Nat.mod_modEq _ _).symm)
  rw [hr]

theorem simultaneous (M x k u v : ℕ) (hk : 3 ≤ k) (test : Negatives M)
    (hs : x^2=513*4096+2097152*2^(M*2^k*u)+2^(M*2^k*v)) :
    2 ∣ u ∧ 2 ∣ v := by
  by_contra hn
  obtain ⟨d,h,rfl,_,ht⟩ := test k (u%4) (v%4) hk (by omega) (by omega) (by omega)
  let T := 2^(d*2^k)
  let q := modulus T (u%4)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one ht
  refine ⟨(x:ZMod q),?_⟩
  rw [← sq,← Nat.cast_pow,hs]
  unfold residue
  push_cast
  rw [reduce_power k d h _ u rfl (u%4),reduce_power k d h _ v rfl (u%4)]
  push_cast
  rfl

theorem limit (M x u v : ℕ) (hv : 0<v) (test : Negatives M)
    (hs : x^2=513*4096+2097152*2^(M*8*u)+2^(M*8*v)) : False := by
  have all (r : ℕ) : ∃ y z, u=2^r*y ∧ v=2^r*z := by
    induction r with
    | zero => exact ⟨u,v,by simp,by simp⟩
    | succ r ih =>
      obtain ⟨y,z,hu,hv'⟩ := ih
      have hs' := hs
      have eq (w : ℕ) : M*8*(2^r*w)=M*2^(r+3)*w := by rw [pow_add]; ring
      rw [hu,hv',eq,eq] at hs'
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := simultaneous _ _ (r+3) _ _ (by omega) test hs'
      exact ⟨a,b,by rw [hu,ha,pow_succ,mul_assoc],by rw [hv',hb,pow_succ,mul_assoc]⟩
  obtain ⟨_,z,_,he⟩ := all v
  exact (Nat.not_le_of_lt (Nat.lt_two_pow_self (n:=v))) (Nat.le_of_dvd hv ⟨z,he⟩)

end BinaryNine

/-! ## Initial prime tests at (9, 9, −12) -/

namespace BinaryNine

def D : ℕ := 63504882107403065097860886795

open FourOnes.Lifting.PrimeSieve (valid period_test combine)

private def rhs (u i j : ℕ) := 513*4096 + 2^21*u^i + u^j
private abbrev run := FourOnes.Lifting.PrimeSieve.check rhs (fun q _ => q)

private theorem lift {x a b q : ℕ} {ps : List ℕ} (hq : 0 < q)
    (hv : valid q ps) (hr : run q ps) (hs : x^2 = rhs (2^5040) a b) : q ∣ a ∧ q ∣ b := by
  refine FourOnes.Lifting.PrimeSieve.lift hq hv hr hs (Nat.mod_lt b hq) ?_
  intro p pow
  exact (((pow a).mul_left (2^21)).add_left _).add (pow b)

private def primes11 : List ℕ :=
  [23,67,89,199,353,397,463,617,661,683]

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

private theorem valid11 : valid 11 primes11 :=
  period_test (by norm_num [primes11]) (by decide +kernel)

private def tested11 : PLift (run 11 primes11 = true) := ⟨by decide +kernel⟩

private def primes13 : List ℕ :=
  [53,79,131,157,313,521,547,911,937]

private theorem valid13 : valid 13 primes13 :=
  period_test (by norm_num [primes13]) (by decide +kernel)

private def tested13 : PLift (run 13 primes13 = true) := ⟨by decide +kernel⟩

private def primes17 : List ℕ :=
  [103,137,239,307,409,613,919,953,1021,1361]

private theorem valid17 : valid 17 primes17 :=
  period_test (by norm_num [primes17]) (by decide +kernel)

private def tested17 : PLift (run 17 primes17 = true) := ⟨by decide +kernel⟩

private def primes19 : List ℕ :=
  [191,229,457,571,761,1217,1597,2129,2281,3041,4523]

private theorem valid19 : valid 19 primes19 :=
  period_test (by norm_num [primes19]) (by decide +kernel)

private def tested19 : PLift (run 19 primes19 = true) := ⟨by decide +kernel⟩

private def primes23 : List ℕ :=
  [47,139,277,461,691,829,967,1013,1289]

private theorem valid23 : valid 23 primes23 :=
  period_test (by norm_num [primes23]) (by decide +kernel)

private def tested23 : PLift (run 23 primes23 = true) := ⟨by decide +kernel⟩

private def primes31 : List ℕ :=
  [311,373,1117,1303,1489,1861,2791,3907,5209,5581,8681]

private theorem valid31 : valid 31 primes31 :=
  period_test (by norm_num [primes31]) (by decide +kernel)

private def tested31 : PLift (run 31 primes31 = true) := ⟨by decide +kernel⟩

private def primes37 : List ℕ :=
  [149,223,593,1481,1777,1999,2221,2591,3109,3331]

private theorem valid37 : valid 37 primes37 :=
  period_test (by norm_num [primes37]) (by decide +kernel)

private def tested37 : PLift (run 37 primes37 = true) := ⟨by decide +kernel⟩

private def primes43 : List ℕ :=
  [173,431,1033,1291,1549,1721,3011,3613,4129,4817,7741,9719,10321,10837]

private theorem valid43 : valid 43 primes43 :=
  period_test (by norm_num [primes43]) (by decide +kernel)

private def tested43 : PLift (run 43 primes43 = true) := ⟨by decide +kernel⟩

private def primes47 : List ℕ :=
  [283,659,941,1129,1693,2351,2633,3761,4231,4513,5641]

private theorem valid47 : valid 47 primes47 :=
  period_test (by norm_num [primes47]) (by decide +kernel)

private def tested47 : PLift (run 47 primes47 = true) := ⟨by decide +kernel⟩

private def primes59 : List ℕ :=
  [709,827,1063,1181,1889,2833,3541,4721,4957,11329,12037,12391,13099,13217]

private theorem valid59 : valid 59 primes59 :=
  period_test (by norm_num [primes59]) (by decide +kernel)

private def tested59 : PLift (run 59 primes59 = true) := ⟨by decide +kernel⟩

private def primes71 : List ℕ :=
  [569,853,1279,2131,2273,2557,4261,5113,6959,8521,9941,12781,13633]

private theorem valid71 : valid 71 primes71 :=
  period_test (by norm_num [primes71]) (by decide +kernel)

private def tested71 : PLift (run 71 primes71 = true) := ⟨by decide +kernel⟩

private def primes97 : List ℕ :=
  [389,971,1553,1747,3881,4657,5821,6791,8731,11447,22699,25609,31817]

private theorem valid97 : valid 97 primes97 :=
  period_test (by norm_num [primes97]) (by decide +kernel)

private def tested97 : PLift (run 97 primes97 = true) := ⟨by decide +kernel⟩

private def primes101 : List ℕ :=
  [607,809,1213,3637,4243,5657,8081,9091,9697,18181,21211,25453,32321,33937,48481,77569,98981,106657,127261,145441]

private theorem valid101 : valid 101 primes101 :=
  period_test (by norm_num [primes101]) (by decide +kernel)

private def tested101 : PLift (run 101 primes101 = true) := ⟨by decide +kernel⟩

private def primes113 : List ℕ :=
  [227,1583,2713,3391,3617,6329,6781,9041,16273,19211,20341,23279,28477,48817,54919]

private theorem valid113 : valid 113 primes113 :=
  period_test (by norm_num [primes113]) (by decide +kernel)

private def tested113 : PLift (run 113 primes113 = true) := ⟨by decide +kernel⟩

private def primes127 : List ℕ :=
  [509,2287,3049,3557,5081,7621,15241,18289,18797,22861,26417,37339,56897,60961]

private theorem valid127 : valid 127 primes127 :=
  period_test (by norm_num [primes127]) (by decide +kernel)

private def tested127 : PLift (run 127 primes127 = true) := ⟨by decide +kernel⟩

private def primes139 : List ℕ :=
  [557,1669,2503,5839,6673,10009,11677,12511,15569,38921,62273,66721,83401,120097,173473,175141]

private theorem valid139 : valid 139 primes139 :=
  period_test (by norm_num [primes139]) (by decide +kernel)

private def tested139 : PLift (run 139 primes139 = true) := ⟨by decide +kernel⟩

theorem lifts (x b c : ℕ) (hb : b%5040=9) (hc : c%5040=5028)
    (hs : x^2=1+2^9+2^b+2^c) : ∃ u v : ℕ, b=9+8*D*u ∧ c+12=8*D*v := by
  let B := b/5040
  let C := c/5040+1
  have eb : b = 9+5040*B := by unfold B; omega
  have ec : c+12 = 5040*C := by unfold C; omega
  have he : (64*x)^2 = rhs (2^5040) B C := by
    rw [mul_pow,hs,eb,pow_add,rhs,←pow_mul,←pow_mul,←ec,pow_add]
    ring
  have h11 := lift (by decide) valid11 tested11.down he
  have h13 := combine (by decide : Nat.Coprime 11 13) h11
    (lift (by decide) valid13 tested13.down he)
  have h17 := combine (by decide : Nat.Coprime 143 17) h13
    (lift (by decide) valid17 tested17.down he)
  have h19 := combine (by decide : Nat.Coprime 2431 19) h17
    (lift (by decide) valid19 tested19.down he)
  have h23 := combine (by decide : Nat.Coprime 46189 23) h19
    (lift (by decide) valid23 tested23.down he)
  have h31 := combine (by decide : Nat.Coprime 1062347 31) h23
    (lift (by decide) valid31 tested31.down he)
  have h37 := combine (by decide : Nat.Coprime 32932757 37) h31
    (lift (by decide) valid37 tested37.down he)
  have h43 := combine (by decide : Nat.Coprime 1218512009 43) h37
    (lift (by decide) valid43 tested43.down he)
  have h47 := combine (by decide : Nat.Coprime 52396016387 47) h43
    (lift (by decide) valid47 tested47.down he)
  have h59 := combine (by decide : Nat.Coprime 2462612770189 59) h47
    (lift (by decide) valid59 tested59.down he)
  have h71 := combine (by decide : Nat.Coprime 145294153441151 71) h59
    (lift (by decide) valid71 tested71.down he)
  have h97 := combine (by decide : Nat.Coprime 10315884894321721 97) h71
    (lift (by decide) valid97 tested97.down he)
  have h101 := combine (by decide : Nat.Coprime 1000640834749206937 101) h97
    (lift (by decide) valid101 tested101.down he)
  have h113 := combine (by decide : Nat.Coprime 101064724309669900637 113) h101
    (lift (by decide) valid113 tested113.down he)
  have h127 := combine (by decide : Nat.Coprime 11420313846992698771981 127) h113
    (lift (by decide) valid127 tested127.down he)
  have h139 := combine (by decide : Nat.Coprime 1450379858568072744041587 139) h127
    (lift (by decide) valid139 tested139.down he)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h139
  refine ⟨2*u,2*v,?_,?_⟩
  · rw [eb,hu,D]
    ring
  · rw [ec,hv,D]
    ring

end BinaryNine

/-! ## The even first quotient -/

namespace BinaryNine.EvenNine
set_option maxRecDepth 12000

private def valAt (d k p : ℕ) : ℤ :=
  jacobiSym ((2^(d*2^k)+1 : ℕ) : ℤ) p

private def Good (d : ℕ) := d = 855 ∨ d = 28815 ∨ d = 35805

private lemma bigOrder : (2 : ZMod 1399)^233 = 1 := by
  have h := (ZMod.natCast_eq_natCast_iff' (2^233) 1 1399).mpr (by decide +kernel)
  push_cast at h
  exact h

private lemma common (d k : ℕ) (hd : Good d) :
    valAt d k 1399 = valAt 855 k 1399 := by
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  push_cast
  have h : d%233=855%233 := by rcases hd with rfl|rfl|rfl <;> decide
  rw [pow_mul,pow_mul 2 855,pow_eq_pow_mod d bigOrder,
    pow_eq_pow_mod 855 bigOrder,h]

private lemma bigSign (k : ℕ) :
    valAt 855 k 1399 = 1 ∨ valAt 855 k 1399 = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  rw [Int.gcd, Int.natAbs_natCast, Int.natAbs_natCast]
  apply (ZMod.isUnit_iff_coprime _ _).mp
  have hbad : (1:ZMod 1399) ≠ -1 := by decide
  have : Fact (Nat.Prime 1399) := ⟨by norm_num⟩
  rw [isUnit_iff_ne_zero]
  push_cast
  intro he
  have h := congrArg (fun x : ZMod 1399 => x^233) (eq_neg_of_add_eq_zero_left he)
  rw [← pow_mul,mul_comm _ 233,pow_mul,bigOrder,one_pow,
      (show Odd 233 by decide).neg_one_pow] at h
  exact hbad h

private lemma smallOrder : (2 : ZMod 3001)^1500 = 1 := by
  have h := (ZMod.natCast_eq_natCast_iff' (2^1500) 1 3001).mpr (by decide +kernel)
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

private lemma period (d : ℕ) (hd : Good d) :
    Function.Periodic (fun j : ℕ => valAt d (j+3) 3001) 10 := by
  intro j
  dsimp only
  let z : ℕ := 2^(d*2^(j+3))
  have hz : jacobiSym (z:ℤ) 3001 = 1 := by
    unfold z
    rw [Nat.cast_pow,Nat.cast_ofNat,jacobiSym.pow_left,
        (show jacobiSym 2 3001 = 1 by norm_num),one_pow]
  unfold valAt
  rw [← one_mul (jacobiSym _ _),← hz,← jacobiSym.mul_left]
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  unfold z
  push_cast
  rw [mul_add,mul_one,← pow_add,add_comm _ (1:ZMod 3001)]
  have hmul : 1500 ∣ d*2^3*1025 := by rcases hd with rfl|rfl|rfl <;> decide
  have he : d*2^(j+3)+d*2^(j+10+3)=d*2^3*1025*2^j := by
    rw [show j+10+3=j+13 by omega,pow_add,pow_add]
    ring
  obtain ⟨a,ha⟩ := hmul
  rw [he,ha,mul_assoc 1500,pow_mul,smallOrder,one_pow]

private lemma evalSmall (d j : ℕ) :
    valAt d (j+3) 3001 =
    jacobiSym (((2^((d*2^(j+3))%1500)%3001+1 : ℕ) : ℤ)) 3001 := by
  unfold valAt
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  rw [Int.cast_natCast,Int.cast_natCast,Nat.cast_add,Nat.cast_add,ZMod.natCast_mod]
  push_cast
  rw [pow_eq_pow_mod (d*2^(j+3)) smallOrder]

set_option maxHeartbeats 1600000 in
private lemma table (j : ℕ) (hj : j < 10) :
    ∃ d e, Good d ∧ Good e ∧ valAt d (j+3) 3001 = 1 ∧ valAt e (j+3) 3001 = -1 := by
  refine ⟨([28815,35805,855,855,855,855,855,855,28815,28815] : List ℕ).getD j 1,
    ([855,855,28815,28815,28815,35805,35805,35805,855,855] : List ℕ).getD j 1, ?_, ?_, ?_, ?_⟩
  · interval_cases j <;> unfold Good <;> decide
  · interval_cases j <;> unfold Good <;> decide
  all_goals interval_cases j <;> rw [evalSmall, OrbitSign.rewrite _ _ (by decide)] <;> decide +kernel

private lemma allSigns (k : ℕ) (hk : 3 ≤ k) :
    ∃ d, Good d ∧ valAt d k 4198399 = -1 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3, by omega⟩
  obtain ⟨d,e,hd,he,hp,hn⟩ := table (j%10) (by omega)
  have combine (v : ℕ) (hv : Good v) :
      valAt v (j+3) 4198399 = valAt 855 (j+3) 1399 * valAt v (j%10+3) 3001 := by
    have h := (period v hv).nat_mul (j/10) (j%10)
    dsimp only [Nat.cast_id] at h
    rw [mul_comm (j/10), Nat.mod_add_div] at h
    rw [← h,← common v _ hv]
    unfold valAt
    rw [show 4198399=1399*3001 by decide, jacobiSym.mul_right]
  rcases bigSign (j+3) with h|h
  · exact ⟨e,he,by rw [combine e he,h,hn,one_mul]⟩
  · exact ⟨d,hd,by rw [combine d hd,h,hp,mul_one]⟩

private lemma transfer (T h i j : ℕ) (ht : T%4=0) (hh : h%2=1)
    (hi : i%2=0) (hj : j%2=1) :
    jacobiSym (residue T h i j) (modulus T i) = jacobiSym ((T+1:ℕ):ℤ) 4198399 := by
  have ho : Odd 4198399 := by decide
  have hm : (T+1)%4=1 := by omega
  unfold modulus
  rw [if_pos hi,← jacobiSym.quadratic_reciprocity_one_mod_four' ho hm]
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  have ht' := ZMod.natCast_self (T+1)
  push_cast at ht'
  have ha : (h*i)%4=0 ∨ (h*i)%4=2 := by
    have he : (h*i)%2=0 := by rw [Nat.mul_mod,hi,mul_zero,Nat.zero_mod]
    omega
  have hb : (h*j)%4=1 ∨ (h*j)%4=3 := by
    have he : (h*j)%2=1 := by rw [Nat.mul_mod,hh,hj]
    omega
  unfold residue
  push_cast
  rw [eq_neg_of_add_eq_zero_left ht']
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] <;> ring

theorem even_first (k i j : ℕ) (hk : 3 ≤ k) (hi : i%2 = 0) (hj : j%2 ≠ 0) :
    ∃ d h : ℕ, D=d*h ∧ 0<d ∧
      let T := 2^(d*2^k)
      jacobiSym (residue T h i j) (modulus T i) = -1 := by
  obtain ⟨d,hd,hs⟩ := allSigns k hk
  have h : D=d*(D/d) ∧ 0<d ∧ (D/d)%2=1 := by
    rcases hd with rfl|rfl|rfl <;> unfold D <;> decide
  refine ⟨d,D/d,h.1,h.2.1,?_⟩
  have ht : 2^(d*2^k)%4=0 := by
    have h₁ : 2^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    have h₂ : 2 ≤ d*2^k := le_trans (by omega) (Nat.le_mul_of_pos_left _ h.2.1)
    exact Nat.mod_eq_zero_of_dvd (show 2^2 ∣ 2^(d*2^k) from pow_dvd_pow 2 h₂)
  exact (transfer _ _ _ _ ht h.2.2 hi (by omega : j%2=1)).trans hs

end BinaryNine.EvenNine

/-! ## The odd first quotient and Gaussian norms -/

namespace BinaryNine

theorem oddPartSwap {y : ℤ} {k w m : ℕ} (hw : Odd w)
    (he : y.natAbs = 2^k * w) (hm : m%8=1) :
    jacobiSym y m = jacobiSym m w := by
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have h4 : m%4=1 := by omega
  have h2 : jacobiSym 2 m = 1 := by
    rw [jacobiSym.at_two hodd,ZMod.χ₈_nat_eq_if_mod_eight,
      if_neg (by omega : m%2 ≠ 0),hm]
    rfl
  have hsign : jacobiSym y m = jacobiSym (y.natAbs:ℤ) m := by
    rw [Int.natCast_natAbs]
    rcases le_total 0 y with hp|hn
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hn,jacobiSym.neg _ hodd,ZMod.χ₄_nat_eq_if_mod_four,
        if_neg (by omega : m%2 ≠ 0),h4,if_pos rfl,one_mul]
  rw [hsign,he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    jacobiSym.mul_left,jacobiSym.pow_left,h2,one_pow,one_mul]
  exact jacobiSym.quadratic_reciprocity_one_mod_four' hw h4

theorem gaussian {A B : ℤ} {T n : ℕ} (ht : T%8=0) (hn : n%8=1)
    (hnorm : (n:ℤ)=A^2+B^2) (hcop : A.gcd B=1) (hne : A+B*T≠0) :
    jacobiSym (A+B*T) (T^2+1) = jacobiSym (A+B*T) n := by
  obtain ⟨k,w,hw,he⟩ := Nat.exists_eq_two_pow_mul_odd (mt Int.natAbs_eq_zero.mp hne)
  have hd : (w:ℤ) ∣ A+B*T := by
    rw [← Int.dvd_natAbs,he,Nat.cast_mul]
    exact dvd_mul_left _ _
  have hc : B.gcd (w:ℤ) = 1 := by
    have hb := Int.gcd_dvd_left B (w:ℤ)
    have ha := dvd_sub (dvd_trans (Int.gcd_dvd_right B (w:ℤ)) hd)
      (dvd_mul_of_dvd_left hb (T:ℤ))
    rw [add_sub_cancel_right] at ha
    exact Nat.dvd_one.mp (hcop ▸ Int.dvd_gcd ha hb)
  have hF : (T^2+1)%8=1 := by rw [Nat.add_mod,Nat.pow_mod,ht]
  rw [oddPartSwap hw he hF,oddPartSwap hw he hn]
  have hm : Int.ModEq w (B^2 * ((T^2+1:ℕ):ℤ)) n := by
    rw [Int.modEq_iff_dvd,hnorm,Nat.cast_add,Nat.cast_pow,Nat.cast_one,
      show A^2+B^2-B^2*((T:ℤ)^2+1) = (A+B*T)*(A-B*T) by ring]
    exact dvd_mul_of_dvd_left hd _
  have hj := jacobiSym.mod_left' hm.eq
  rwa [jacobiSym.mul_left,jacobiSym.sq_one' hc,one_mul] at hj

private theorem signed_coprime {A B t : ℤ} {p : ℕ}
    (ho : Odd p) (hn : (p:ℤ) ∣ A^2+B^2) (hc : B.gcd p=1)
    (hr : ∃ r : ℕ, Odd r ∧ Int.ModEq p (t^r) 1) :
    (A+B*t).gcd p = 1 := by
  let d := (A+B*t).gcd p
  have hd : (d:ℤ) ∣ p := Int.gcd_dvd_right _ _
  have ha : (d:ℤ) ∣ A+B*t := Int.gcd_dvd_left _ _
  have hb : IsCoprime (d:ℤ) B :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hc).symm.of_isCoprime_of_dvd_left hd
  have ht : Int.ModEq d (-1) (t^2) := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    apply (hb.pow_right (n:=2)).dvd_of_dvd_mul_left
    rw [show B^2*(t^2+1)=A^2+B^2-(A+B*t)*(A-B*t) by ring]
    exact dvd_sub (hd.trans hn) (dvd_mul_of_dvd_left ha _)
  obtain ⟨r,hr,he⟩ := hr
  have ht' := ht.pow r
  rw [hr.neg_one_pow, ← pow_mul, mul_comm 2 r, pow_mul] at ht'
  have hs := ht'.trans ((he.of_dvd hd).pow 2)
  rw [one_pow] at hs
  have h₂ : (d:ℤ) ∣ 2 := by simpa using hs.dvd
  exact Nat.eq_one_of_dvd_coprimes (Nat.coprime_two_left.mpr ho)
    (by exact_mod_cast h₂ : d ∣ 2) (Int.natCast_dvd_natCast.mp hd)

theorem opposite_pair {A B t u : ℤ} {p m : ℕ} [NeZero p] [NeZero m]
    (ho : Odd p) (hn : (p:ℤ) ∣ A^2+B^2) (hc : B.gcd p=1)
    (he : Int.ModEq p t u) (hr : ∃ r : ℕ, Odd r ∧ Int.ModEq p (t^r) 1)
    (hs : jacobiSym (A+B*t) m * jacobiSym (A+B*u) m = -1) :
    jacobiSym (A+B*t) (p*m) * jacobiSym (A+B*u) (p*m) = -1 := by
  have hj := jacobiSym.mod_left' (b:=p) ((he.mul_left B).add_left A).eq
  rw [jacobiSym.mul_right,jacobiSym.mul_right,mul_mul_mul_comm,← hj,← sq,
    jacobiSym.sq_one (signed_coprime ho hn hc hr),one_mul]
  exact hs

theorem exclude (tests : Negatives D) (x b c : ℕ)
    (hb : b%5040=9) (hc : c%5040=5028) (hs : x^2=1+2^9+2^b+2^c) : False := by
  obtain ⟨u,v,hu,hv⟩ := lifts _ _ _ hb hc hs
  have hv' : 0 < v := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hv; omega)
  apply limit D (64*x) u v hv' tests
  rw [mul_pow,hs,hu,pow_add, mul_comm D 8,← hv,pow_add]
  ring

set_option maxRecDepth 12000

set_option maxHeartbeats 3000000 in
theorem initial_odd (k i j : ℕ) (hk : 3 ≤ k) (he : k<5) (hi : i<4) (hj : j<4)
    (ho : i%2≠0) : ∃ d h : ℕ, D=d*h ∧ 0<d ∧
      let T := 2^(d*2^k)
      jacobiSym (residue T h i j) (modulus T i) = -1 := by
  rcases (show k=3 ∨ k=4 by omega) with rfl|rfl <;>
    rcases (show i=1 ∨ i=3 by omega) with rfl|rfl <;>
    interval_cases j
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨7,D/7,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨9,D/9,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨5,D/5,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨3,D/3,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨3,D/3,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨3,D/3,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨9,D/9,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]
  · refine ⟨1,D/1,by decide,by decide,?_⟩
    norm_num [D,residue,modulus]

def OddTests : Prop :=
  ∀ k i j : ℕ, 5 ≤ k → i < 4 → j < 4 → i%2 ≠ 0 →
    ∃ d h : ℕ, D=d*h ∧ 0<d ∧
      let T := 2^(d*2^k)
      jacobiSym (residue T h i j) (modulus T i) = -1

theorem combine (oddTests : OddTests) : Negatives D := by
  intro k i j hk bi bj hij
  by_cases hi : i%2=0
  · exact EvenNine.even_first k i j hk hi (hij.resolve_left (not_not.mpr hi))
  by_cases he : k<5
  · exact initial_odd k i j hk he bi bj hi
  exact oddTests k i j (by omega) bi bj hi

def rowA (w : ℕ) : ℤ :=
  if w=0 then 2101249 else if w=1 then 233472 else if w=2 then 2101247 else 2101248

def rowB (w : ℕ) : ℤ :=
  if w=1 then 233017 else if w=3 then 2097151 else 2097152

def normN (w : ℕ) : ℕ := (rowA w ^ 2 + rowB w ^ 2).toNat

theorem nine_symbol (T : ℕ) : jacobiSym 9 (T^2+1) = 1 := by
  rw [show (9:ℤ) = 3^2 by decide]
  apply jacobiSym.sq_one'
  change Nat.Coprime 3 (T^2+1)
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  rcases (by omega : T%3=0 ∨ T%3=1 ∨ T%3=2) with h|h|h <;> rw [h] <;> decide

theorem indices (i h j : ℕ) (ho : i%2=1) (hh : h%2=1) :
    ((h*i)%4=1 ∨ (h*i)%4=3) ∧ (h*j)%4 = ((h*i%4)*(i*j%4))%4 := by
  have hsq : (i*i)%4=1 := by
    rw [Nat.mul_mod]
    rcases (by omega : i%4=1 ∨ i%4=3) with hi|hi <;> rw [hi]
  constructor
  · have hp : h*i%2=1 := by rw [Nat.mul_mod,ho,hh]
    omega
  · rw [← Nat.mul_mod, show h*i*(i*j)=h*j*(i*i) by ring]
    conv_rhs => rw [Nat.mul_mod,hsq,mul_one,Nat.mod_mod]

theorem four_rows (v w T : ℕ) (hv : v=1 ∨ v=3) (hw : w<4) :
    jacobiSym (↑(513*4096+2097152*T^v+T^((v*w)%4):ℕ)) (T^2+1) =
    jacobiSym (rowA w + (if v=1 then rowB w else -rowB w)*T) (T^2+1) := by
  have hg : jacobiSym (if w=1 then 9 else 1) (T^2+1) = 1 := by
    split
    · exact nine_symbol _
    · exact jacobiSym.one_left _
  rw [← one_mul (jacobiSym (rowA w + _) _), ← hg, ← jacobiSym.mul_left]
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  have hm := ZMod.natCast_self (T^2+1)
  push_cast at hm
  have h2 := eq_neg_of_add_eq_zero_left hm
  have h3 : (T:ZMod (T^2+1))^3 = -(T:ZMod (T^2+1)) := by
    rw [pow_succ (T:ZMod (T^2+1)) 2,h2,neg_one_mul]
  rcases hv with rfl|rfl <;> interval_cases w <;>
    norm_num [rowA,rowB,h2,h3] <;> ring

theorem transfer (T h i j : ℕ) (ht : T%8=0) (hl : 4194304 ≤ T)
    (ho : i%2=1) (hh : h%2=1) :
    let w := (i*j)%4
    jacobiSym (residue T h i j) (modulus T i) =
    jacobiSym (rowA w + (if (h*i)%4=1 then rowB w else -rowB w)*T) (normN w) := by
  obtain ⟨hv,he⟩ := indices i h j ho hh
  intro w
  have hw : w<4 := Nat.mod_lt _ (by decide)
  rw [residue,modulus,ho,if_neg (by decide : (1:ℕ)≠0),he,four_rows _ _ _ hv hw]
  apply gaussian ht
  · interval_cases w <;> decide
  · split <;> interval_cases w <;> decide
  · split <;> interval_cases w <;> decide
  · split <;> interval_cases w <;> norm_num [rowA,rowB] <;> omega

def Row (k i : ℕ) (a b : ℤ) (n : ℕ) : Prop :=
  ∃ d h : ℕ, D=d*h ∧ 0<d ∧ h%2=1 ∧
    jacobiSym (a+(if h*i%4=1 then b else -b)*(2:ℤ)^(d*2^k)) n = -1

def Fits (d e : ℕ) (vs : List ℕ) : Prop :=
  ∀ v ∈ vs,
    D=d*v*(D/(d*v)) ∧ D=e*v*(D/(e*v)) ∧
    0<d*v ∧ 0<e*v ∧ D/(d*v)%2=1 ∧ D/(e*v)%2=1 ∧
    D/(d*v)%4 = D/(e*v)%4

def Minor (k i d e m : ℕ) (a b : ℤ) (vs : List ℕ) : Prop :=
  ∃ v ∈ vs, let B := if (D/(d*v))*i%4=1 then b else -b
            jacobiSym (a+B*(2:ℤ)^(d*v*2^k)) m *
            jacobiSym (a+B*(2:ℤ)^(e*v*2^k)) m = -1

theorem row_of_pair {k i d e p m n r : ℕ} {a b : ℤ} {vs : List ℕ}
    [NeZero p] [NeZero m] (hk : 5≤k) (ho : Odd p) (hn : n=p*m)
    (hnorm : (p:ℤ) ∣ a^2+b^2) (hc : b.gcd p=1)
    (hr : Odd r)
    (hp : (2:ℤ)^(32*r) ≡ 1 [ZMOD (p:ℤ)])
    (he : (2:ℤ)^(32*d) ≡ 2^(32*e) [ZMOD (p:ℤ)])
    (hf : Fits d e vs) (hs : Minor k i d e m a b vs) :
    Row k i a b n := by
  obtain ⟨v,hv,hs⟩ := hs
  obtain ⟨hd₁,hd₂,hp₁,hp₂,ho₁,ho₂,hsame⟩ := hf v hv
  have ha : D/(d*v)*i%4=D/(e*v)*i%4 := Nat.ModEq.mul_right i hsame
  let B := if (D/(d*v))*i%4=1 then b else -b
  have hb : (p:ℤ) ∣ a^2+B^2 := by unfold B; split <;> simpa using hnorm
  have hc' : B.gcd p=1 := by unfold B; split <;> simpa using hc
  obtain ⟨l,hl⟩ : ∃ l, 2^k=32*l := pow_dvd_pow 2 hk
  have ht : (2:ℤ)^(d*v*2^k) ≡ 2^(e*v*2^k) [ZMOD (p:ℤ)] := by
    rw [hl,show d*v*(32*l)=32*d*(v*l) by ring,show e*v*(32*l)=32*e*(v*l) by ring,
      pow_mul _ (32*d),pow_mul _ (32*e)]
    exact he.pow _
  have ht' : ((2:ℤ)^(d*v*2^k))^r ≡ 1 [ZMOD (p:ℤ)] := by
    rw [← pow_mul,hl,show d*v*(32*l)*r=32*r*(d*v*l) by ring,pow_mul _ (32*r)]
    simpa only [one_pow] using hp.pow (d*v*l)
  have neg := opposite_pair ho hb hc' ht ⟨r,hr,ht'⟩ hs
  rw [← hn] at neg
  rcases jacobiSym.trichotomy (a+B*(2:ℤ)^(d*v*2^k)) n with hz|hz|hz
  · rw [hz,zero_mul] at neg
    contradiction
  · rw [hz,one_mul] at neg
    refine ⟨e*v,D/(e*v),hd₂,hp₂,ho₂,?_⟩
    rw [← ha]
    exact neg
  · exact ⟨d*v,D/(d*v),hd₁,hp₁,ho₁,hz⟩

theorem reduce_to_rows
    (rows : ∀ k i w : ℕ, 5≤k → (i=1 ∨ i=3) → w<4 → Row k i (rowA w) (rowB w) (normN w))
    (k i j : ℕ) (hk : 5≤k) (hi : i<4) (ho : i%2≠0) :
    ∃ d h : ℕ, D=d*h ∧ 0<d ∧
      let T := 2^(d*2^k)
      jacobiSym (residue T h i j) (modulus T i) = -1 := by
  obtain ⟨d,h,hd,hpos,hh,hm⟩ := rows k i (i*j%4) hk (by omega) (by omega)
  refine ⟨d,h,hd,hpos,?_⟩
  have h₁ : 32 ≤ d*2^k :=
    (Nat.pow_le_pow_right (by decide : 0<2) hk).trans (Nat.le_mul_of_pos_left _ hpos)
  have ht : 2^(d*2^k)%8=0 :=
    Nat.mod_eq_zero_of_dvd (show 2^3 ∣ 2^(d*2^k) from pow_dvd_pow 2 (by omega))
  have hl : 4194304 ≤ 2^(d*2^k) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 22≤d*2^k)
  dsimp only
  have eq := transfer _ _ _ j ht hl (show i%2=1 by omega) hh
  dsimp only at eq
  rw [eq]
  push_cast
  exact hm

def mult0 : List ℕ := [1,3,5,15,11,33,165]
def mult2 : List ℕ := [1,3,7,21,37,43,129]
def mult3 : List ℕ := [1]

private theorem minor_power {m r l : ℕ}
    (hm : Nat.ModEq m (2^r) 1) (hl : Nat.ModEq r (2^(l+5)) (2^5))
    (a b : ℤ) (d j : ℕ) :
    jacobiSym (a+b*(2:ℤ)^(d*2^(j+5))) m =
    jacobiSym (a+b*(2:ℤ)^((d*2^(j%l+5))%r)) m := by
  have per : Function.Periodic (fun z : ℕ => 2^(z+5)%r) l := by
    intro z
    dsimp only
    rw [Nat.add_assoc z l 5, pow_add 2 z, pow_add 2 z 5]
    exact hl.mul_left _
  have h := per.nat_mul (j/l) (j%l)
  dsimp only [Nat.cast_id] at h
  rw [mul_comm (j/l), Nat.mod_add_div] at h
  have he : Nat.ModEq r (d*2^(j+5)) ((d*2^(j%l+5))%r) :=
    ((show Nat.ModEq r (2^(j+5)) (2^(j%l+5)) from h).mul_left d).trans
      (Nat.mod_modEq _ _).symm
  have h₂ : (2:ZMod m)^r = 1 := by
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
    push_cast at hh
    exact hh
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  push_cast
  rw [pow_eq_pow_of_modEq he h₂]

private def testPair (a b : ℤ) (d e m r i j v : ℕ) : Prop :=
  let B := if D/(d*v)*i%4=1 then b else -b
  jacobiSym (a+B*(2:ℤ)^((d*v*2^(j+5))%r)) m *
  jacobiSym (a+B*(2:ℤ)^((e*v*2^(j+5))%r)) m = -1

private theorem from_table {a b : ℤ} {d e m r l : ℕ} {vs : List ℕ}
    (hm : Nat.ModEq m (2^r) 1) (hl : Nat.ModEq r (2^(l+5)) (2^5)) (hp : 0 < l)
    {k i : ℕ} (hk : 5 ≤ k) (hi : i=1 ∨ i=3)
    (table : ∀ j : ℕ, j < l → ∀ w : ℕ, w=1 ∨ w=3 → ∃ v ∈ vs, testPair a b d e m r w j v) :
    ∃ v ∈ vs, let B : ℤ := if D/(d*v)*i%4=1 then b else -b
              jacobiSym (a+B*(2:ℤ)^(d*v*2^k)) m *
              jacobiSym (a+B*(2:ℤ)^(e*v*2^k)) m = -1 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+5 := ⟨k-5,by omega⟩
  obtain ⟨v,hv,h⟩ := table (j%l) (Nat.mod_lt _ hp) i hi
  refine ⟨v,hv,?_⟩
  dsimp only
  rw [minor_power hm hl, minor_power hm hl]
  exact h

set_option maxHeartbeats 3000000 in
theorem minor3 (k i : ℕ) (hk : 5≤k) (hi : i=1 ∨ i=3) :
    ∃ v ∈ mult3, let B : ℤ := if (D/(161*v))*i%4=1 then 2097151 else -2097151
                 jacobiSym (2101248+B*(2:ℤ)^(161*v*2^k)) 65 *
                 jacobiSym (2101248+B*(2:ℤ)^(233755448578465*v*2^k)) 65 = -1 := by
  refine from_table (r:=12) (l:=2) (by decide) (by decide) (by decide) hk hi ?_
  intro j hj w hw
  rcases hw with rfl | rfl <;> interval_cases j <;>
    exact ⟨1,by decide,by unfold testPair; dsimp only; rw [OrbitSign.rewrite _ _ (by decide),OrbitSign.rewrite _ _ (by decide)]; decide +kernel⟩

set_option maxHeartbeats 6000000 in
theorem minor2 (k i : ℕ) (hk : 5≤k) (hi : i=1 ∨ i=3) :
    ∃ v ∈ mult2, let B : ℤ := if (D/(100595*v))*i%4=1 then 2097152 else -2097152
                 jacobiSym (2101247+B*(2:ℤ)^(100595*v*2^k)) 53 *
                 jacobiSym (2101247+B*(2:ℤ)^(21562063284855*v*2^k)) 53 = -1 := by
  refine from_table (r:=52) (l:=12) (by decide) (by decide) (by decide) hk hi ?_
  intro j hj w hw
  rcases hw with rfl | rfl
  · refine ⟨([43,1,37,3,7,21,1,129,1,1,3,3] : List ℕ).getD j 1, ?_, ?_⟩
    · interval_cases j <;> decide
    · interval_cases j <;> unfold testPair <;> dsimp only <;>
        rw [OrbitSign.rewrite _ _ (by decide), OrbitSign.rewrite _ _ (by decide)] <;>
        decide +kernel
  · refine ⟨([1,129,1,1,3,3,43,1,37,3,7,21] : List ℕ).getD j 1, ?_, ?_⟩
    · interval_cases j <;> decide
    · interval_cases j <;> unfold testPair <;> dsimp only <;>
        rw [OrbitSign.rewrite _ _ (by decide), OrbitSign.rewrite _ _ (by decide)] <;>
        decide +kernel

set_option maxHeartbeats 6000000 in
theorem minor0 (k i : ℕ) (hk : 5≤k) (hi : i=1 ∨ i=3) :
    ∃ v ∈ mult0, let B : ℤ := if (D/(505321017*v))*i%4=1 then 2097152 else -2097152
                 jacobiSym (2101249+B*(2:ℤ)^(505321017*v*2^k)) 1945 *
                 jacobiSym (2101249+B*(2:ℤ)^(505740419429*v*2^k)) 1945 = -1 := by
  refine from_table (r:=388) (l:=48) (by decide +kernel) (by decide) (by decide) hk hi ?_
  intro j hj w hw
  rcases hw with rfl | rfl
  · refine ⟨([5,5,1,15,15,1,5,1,165,1,1,5,3,1,3,3,5,1,3,1,15,5,3,5,3,33,5,1,1,1,1,5,3,3,3,3,1,33,5,1,1,1,11,15,3,3,3,5] : List ℕ).getD j 1, ?_, ?_⟩
    · interval_cases j <;> decide
    · interval_cases j <;> unfold testPair <;> dsimp only <;>
        rw [OrbitSign.rewrite _ _ (by decide), OrbitSign.rewrite _ _ (by decide)] <;>
        decide +kernel
  · refine ⟨([3,33,5,1,1,1,1,5,3,3,3,3,1,33,5,1,1,1,11,15,3,3,3,5,5,5,1,15,15,1,5,1,165,1,1,5,3,1,3,3,5,1,3,1,15,5,3,5] : List ℕ).getD j 1, ?_, ?_⟩
    · interval_cases j <;> decide
    · interval_cases j <;> unfold testPair <;> dsimp only <;>
        rw [OrbitSign.rewrite _ _ (by decide), OrbitSign.rewrite _ _ (by decide)] <;>
        decide +kernel

set_option maxHeartbeats 2000000 in
theorem paired0 (k i : ℕ) (hk : 5≤k) (hi : i=1 ∨ i=3) :
    Row k i (rowA 0) (rowB 0) (normN 0) := by
  refine row_of_pair (p:=4531256489) (m:=1945) (r:=566407061)
    (d:=505321017) (e:=505740419429) (vs:=mult0) hk (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ (by unfold Fits; decide +kernel) (minor0 k i hk hi)
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 4531256489).mp
    simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_one]
    reduce_mod_char
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 4531256489).mp
    simp only [Int.cast_pow, Int.cast_ofNat]
    reduce_mod_char

set_option maxHeartbeats 2000000 in
theorem paired2 (k i : ℕ) (hk : 5≤k) (hi : i=1 ∨ i=3) :
    Row k i (rowA 2) (rowB 2) (normN 2) := by
  refine row_of_pair (p:=166288405021) (m:=53) (r:=41572101255)
    (d:=100595) (e:=21562063284855) (vs:=mult2) hk (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ (by unfold Fits; decide +kernel) (minor2 k i hk hi)
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 166288405021).mp
    simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_one]
    reduce_mod_char
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 166288405021).mp
    simp only [Int.cast_pow, Int.cast_ofNat]
    reduce_mod_char

set_option maxHeartbeats 2000000 in
theorem paired3 (k i : ℕ) (hk : 5≤k) (hi : i=1 ∨ i=3) :
    Row k i (rowA 3) (rowB 3) (normN 3) := by
  refine row_of_pair (p:=135589007297) (m:=65) (r:=2118578239)
    (d:=161) (e:=233755448578465) (vs:=mult3) hk (by decide) (by decide)
    (by decide) (by decide) (by decide) ?_ ?_ (by unfold Fits; decide +kernel) (minor3 k i hk hi)
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 135589007297).mp
    simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_one]
    reduce_mod_char
  · apply (ZMod.intCast_eq_intCast_iff' _ _ 135589007297).mp
    simp only [Int.cast_pow, Int.cast_ofNat]
    reduce_mod_char

namespace RowOne
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

private def n : ℕ := 108806097073
private def z : ℕ := 97557658336

private theorem reduce {m a q : ℕ} (h : Nat.ModEq m (a^q) 1) (u : ℕ) :
    Nat.ModEq m (a^(u%q)) (a^u) := by
  have r := (Nat.ModEq.refl (a^(u%q)) (n:=m)).mul (h.pow (u/q))
  rw [one_pow,mul_one,← pow_mul a q (u/q),← pow_add,Nat.mod_add_div] at r
  exact r.symm

private def power (s v : ℕ) : ℕ := z^(2^s*v%3543)%n

private theorem power_ok (s v : ℕ) :
    Int.ModEq n (power (s%236) v : ℤ) ((2:ℤ)^(1989*v*2^(s+5))) := by
  have hb : Nat.ModEq n z (2^(1989*32)) := by unfold Nat.ModEq; decide +kernel
  have hz : Nat.ModEq n (z^3543) 1 := by unfold Nat.ModEq; decide +kernel
  have hp : Nat.ModEq 3543 (2^236) 1 := by unfold Nat.ModEq; decide +kernel
  have he : 2^(s%236)*v%3543 = 2^s*v%3543 := (reduce hp s).mul_right v
  have h : Nat.ModEq n (power (s%236) v) (2^(1989*v*2^(s+5))) := by
    rw [power,he]
    refine (Nat.mod_modEq _ _).trans ((reduce hz _).trans ?_)
    rw [show 1989*v*2^(s+5)=1989*32*(2^s*v) by rw [pow_add];ring,
      pow_mul 2 (1989*32)]
    exact hb.pow _
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using Int.natCast_modEq_iff.mpr h

private def factors : List ℕ := [1,35,7,5,19,11,23,71,55,95,43]

private theorem factor_ok : ∀ v ∈ factors,
    D = 1989*v*(D/(1989*v)) ∧ 0 < 1989*v ∧ D/(1989*v)%2 = 1 := by decide +kernel

private def coeff (h i : ℕ) : ℤ := if h*i%4=1 then 233017 else -233017

private def test (s i v : ℕ) : Bool :=
  let a := 233472+coeff (D/(1989*v)) i * power s v
  checkSign 200 (a%n).toNat n false

private theorem sweep :
    (List.range 236).all (fun s =>
      factors.any (test s 1) && factors.any (test s 3)) = true := by decide +kernel

theorem level (s i : ℕ) (hi : i=1 ∨ i=3) :
    ∃ d h : ℕ, D=d*h ∧ 0<d ∧ h%2=1 ∧
      jacobiSym (233472+(if h*i%4=1 then 233017 else -233017)*(2:ℤ)^(d*2^(s+5)))
      108806097073 = -1 := by
  have ht := List.all_eq_true.mp sweep (s%236)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [Bool.and_eq_true] at ht
  have hs : factors.any (test (s%236) i) = true := by
    rcases hi with rfl|rfl
    · exact ht.1
    · exact ht.2
  obtain ⟨v,hv,hw⟩ := List.any_eq_true.mp hs
  obtain ⟨hd,hpos,hodd⟩ := factor_ok v hv
  let h := D/(1989*v)
  refine ⟨1989*v,h,hd,hpos,hodd,?_⟩
  let a : ℤ := 233472+coeff h i * power (s%236) v
  have hj := sign_ok (k:=200) (a:=(a%n).toNat) (flip:=false) (by decide : n%2=1) hw
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide : (n:ℤ) ≠ 0)),
    ← jacobiSym.mod_left] at hj
  have he := ((power_ok s v).mul_left (coeff h i)).add_left 233472
  exact (jacobiSym.mod_left' (b:=n) he.symm.eq).trans hj

end RowOne

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem oneRow (k i : ℕ) (hk : 5≤k) (hi : i=1 ∨ i=3) :
    ∃ d h : ℕ, D=d*h ∧ 0<d ∧ h%2=1 ∧
      jacobiSym (233472+(if h*i%4=1 then 233017 else -233017)*(2:ℤ)^(d*2^k))
      108806097073 = -1 := by
  obtain ⟨s,rfl⟩ : ∃ s, k=s+5 := ⟨k-5,by omega⟩
  exact RowOne.level s i hi

theorem every_row (k i w : ℕ) (hk : 5≤k) (hi : i=1 ∨ i=3) (hw : w<4) :
    Row k i (rowA w) (rowB w) (normN w) := by
  rcases (by omega : w=0 ∨ w=1 ∨ w=2 ∨ w=3) with rfl|rfl|rfl|rfl
  · exact paired0 k i hk hi
  · exact oneRow k i hk hi
  · exact paired2 k i hk hi
  · exact paired3 k i hk hi

theorem odd_tests : OddTests := by
  intro k i j hk hi _ ho
  exact reduce_to_rows every_row k i j hk hi ho

theorem negatives : Negatives D := combine odd_tests

theorem no_center (x b c : ℕ) (hb : b%5040=9) (hc : c%5040=5028) :
    x^2 ≠ 1+2^9+2^b+2^c := exclude negatives x b c hb hc

end BinaryNine

/-! ## Initial prime tests at (12, 21, 21) -/

namespace Center21

def M : ℕ := 137 * BinaryNine.D

open FourOnes.Lifting.PrimeSieve (valid period_test combine)

private def rhs (u i j : ℕ) := 4097 + 2^21*u^i + 2^21*u^j
private abbrev run := FourOnes.Lifting.PrimeSieve.check rhs (fun q _ => q)

private theorem lift {x a b q : ℕ} {ps : List ℕ} (hq : 0 < q)
    (hv : valid q ps) (hr : run q ps) (hs : x^2 = rhs (2^5040) a b) : q ∣ a ∧ q ∣ b := by
  refine FourOnes.Lifting.PrimeSieve.lift hq hv hr hs (Nat.mod_lt b hq) ?_
  intro p pow
  exact (((pow a).mul_left (2^21)).add_left _).add ((pow b).mul_left (2^21))

private def primes11 : List ℕ :=
  [23, 67, 89, 199, 353, 397, 463, 617]

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

private theorem valid11 : valid 11 primes11 :=
  period_test (by norm_num [primes11]) (by decide +kernel)

private def tested11 : PLift (run 11 primes11 = true) := ⟨by decide +kernel⟩

private def primes13 : List ℕ :=
  [53, 79, 131, 157, 313, 521, 547]

private theorem valid13 : valid 13 primes13 :=
  period_test (by norm_num [primes13]) (by decide +kernel)

private def tested13 : PLift (run 13 primes13 = true) := ⟨by decide +kernel⟩

private def primes17 : List ℕ :=
  [103, 137, 239, 307, 409, 613, 919, 953]

private theorem valid17 : valid 17 primes17 :=
  period_test (by norm_num [primes17]) (by decide +kernel)

private def tested17 : PLift (run 17 primes17 = true) := ⟨by decide +kernel⟩

private def primes19 : List ℕ :=
  [191, 229, 457, 571, 761, 1217, 1597, 2129, 2281, 3041]

private theorem valid19 : valid 19 primes19 :=
  period_test (by norm_num [primes19]) (by decide +kernel)

private def tested19 : PLift (run 19 primes19 = true) := ⟨by decide +kernel⟩

private def primes23 : List ℕ :=
  [47, 139, 277, 461, 691, 829, 967, 1013]

private theorem valid23 : valid 23 primes23 :=
  period_test (by norm_num [primes23]) (by decide +kernel)

private def tested23 : PLift (run 23 primes23 = true) := ⟨by decide +kernel⟩

private def primes31 : List ℕ :=
  [311, 373, 1117, 1303, 1489, 1861, 2791, 3907]

private theorem valid31 : valid 31 primes31 :=
  period_test (by norm_num [primes31]) (by decide +kernel)

private def tested31 : PLift (run 31 primes31 = true) := ⟨by decide +kernel⟩

private def primes37 : List ℕ :=
  [149, 223, 593, 1481, 1777, 1999, 2221, 2591, 3109]

private theorem valid37 : valid 37 primes37 :=
  period_test (by norm_num [primes37]) (by decide +kernel)

private def tested37 : PLift (run 37 primes37 = true) := ⟨by decide +kernel⟩

private def primes43 : List ℕ :=
  [173, 431, 1033, 1291, 1549, 1721, 3011, 3613, 4129, 4817, 7741]

private theorem valid43 : valid 43 primes43 :=
  period_test (by norm_num [primes43]) (by decide +kernel)

private def tested43 : PLift (run 43 primes43 = true) := ⟨by decide +kernel⟩

private def primes47 : List ℕ :=
  [283, 659, 941, 1129, 1693, 2351, 2633, 3761, 4231, 4513, 5641, 5923]

private theorem valid47 : valid 47 primes47 :=
  period_test (by norm_num [primes47]) (by decide +kernel)

private def tested47 : PLift (run 47 primes47 = true) := ⟨by decide +kernel⟩

private def primes59 : List ℕ :=
  [709, 827, 1063, 1181, 1889, 2833, 3541, 4721, 4957, 11329, 12037]

private theorem valid59 : valid 59 primes59 :=
  period_test (by norm_num [primes59]) (by decide +kernel)

private def tested59 : PLift (run 59 primes59 = true) := ⟨by decide +kernel⟩

private def primes71 : List ℕ :=
  [569, 853, 1279, 2131, 2273, 2557, 4261, 5113, 6959, 8521, 9941, 12781, 13633, 17041, 17467, 22721, 23857]

private theorem valid71 : valid 71 primes71 :=
  period_test (by norm_num [primes71]) (by decide +kernel)

private def tested71 : PLift (run 71 primes71 = true) := ⟨by decide +kernel⟩

private def primes97 : List ℕ :=
  [389, 971, 1553, 1747, 3881, 4657, 5821, 6791, 8731, 11447, 22699, 25609, 31817, 48889, 59753]

private theorem valid97 : valid 97 primes97 :=
  period_test (by norm_num [primes97]) (by decide +kernel)

private def tested97 : PLift (run 97 primes97 = true) := ⟨by decide +kernel⟩

private def primes101 : List ℕ :=
  [607, 809, 1213, 3637, 4243, 5657, 8081, 9091, 9697, 18181, 21211, 25453, 32321, 33937, 48481]

private theorem valid101 : valid 101 primes101 :=
  period_test (by norm_num [primes101]) (by decide +kernel)

private def tested101 : PLift (run 101 primes101 = true) := ⟨by decide +kernel⟩

private def primes113 : List ℕ :=
  [227, 1583, 2713, 3391, 3617, 6329, 6781, 9041, 16273, 19211, 20341, 23279, 28477, 48817]

private theorem valid113 : valid 113 primes113 :=
  period_test (by norm_num [primes113]) (by decide +kernel)

private def tested113 : PLift (run 113 primes113 = true) := ⟨by decide +kernel⟩

private def primes127 : List ℕ :=
  [509, 2287, 3049, 3557, 5081, 7621, 15241, 18289, 18797, 22861, 26417, 37339, 56897]

private theorem valid127 : valid 127 primes127 :=
  period_test (by norm_num [primes127]) (by decide +kernel)

private def tested127 : PLift (run 127 primes127 = true) := ⟨by decide +kernel⟩

private def primes137 : List ℕ :=
  [823, 1097, 2467, 2741, 4111, 4933, 6577, 7673, 8221, 15619, 19181, 23017, 28771, 30689, 51787]

private theorem valid137 : valid 137 primes137 :=
  period_test (by norm_num [primes137]) (by decide +kernel)

private def tested137 : PLift (run 137 primes137 = true) := ⟨by decide +kernel⟩

private def primes139 : List ℕ :=
  [557, 1669, 2503, 5839, 6673, 10009, 11677, 12511, 15569, 38921, 62273, 66721, 83401]

private theorem valid139 : valid 139 primes139 :=
  period_test (by norm_num [primes139]) (by decide +kernel)

private def tested139 : PLift (run 139 primes139 = true) := ⟨by decide +kernel⟩

theorem lifts (x b c : ℕ) (hb : b%5040=21) (hc : c%5040=21)
    (hs : x^2=1+2^12+2^b+2^c) : ∃ u v : ℕ, b=21+M*16*u ∧ c=21+M*16*v := by
  let B := b/5040
  let C := c/5040
  have eb : b=21+5040*B := by unfold B; omega
  have ec : c=21+5040*C := by unfold C; omega
  have he : x^2 = rhs (2^5040) B C := by
    rw [hs,eb,ec,pow_add,pow_add,rhs,←pow_mul,←pow_mul]
    ring
  have h11 := lift (by decide) valid11 tested11.down he
  have h13 := combine (by decide : Nat.Coprime 11 13) h11
    (lift (by decide) valid13 tested13.down he)
  have h17 := combine (by decide : Nat.Coprime 143 17) h13
    (lift (by decide) valid17 tested17.down he)
  have h19 := combine (by decide : Nat.Coprime 2431 19) h17
    (lift (by decide) valid19 tested19.down he)
  have h23 := combine (by decide : Nat.Coprime 46189 23) h19
    (lift (by decide) valid23 tested23.down he)
  have h31 := combine (by decide : Nat.Coprime 1062347 31) h23
    (lift (by decide) valid31 tested31.down he)
  have h37 := combine (by decide : Nat.Coprime 32932757 37) h31
    (lift (by decide) valid37 tested37.down he)
  have h43 := combine (by decide : Nat.Coprime 1218512009 43) h37
    (lift (by decide) valid43 tested43.down he)
  have h47 := combine (by decide : Nat.Coprime 52396016387 47) h43
    (lift (by decide) valid47 tested47.down he)
  have h59 := combine (by decide : Nat.Coprime 2462612770189 59) h47
    (lift (by decide) valid59 tested59.down he)
  have h71 := combine (by decide : Nat.Coprime 145294153441151 71) h59
    (lift (by decide) valid71 tested71.down he)
  have h97 := combine (by decide : Nat.Coprime 10315884894321721 97) h71
    (lift (by decide) valid97 tested97.down he)
  have h101 := combine (by decide : Nat.Coprime 1000640834749206937 101) h97
    (lift (by decide) valid101 tested101.down he)
  have h113 := combine (by decide : Nat.Coprime 101064724309669900637 113) h101
    (lift (by decide) valid113 tested113.down he)
  have h127 := combine (by decide : Nat.Coprime 11420313846992698771981 127) h113
    (lift (by decide) valid127 tested127.down he)
  have h137 := combine (by decide : Nat.Coprime 1450379858568072744041587 137) h127
    (lift (by decide) valid137 tested137.down he)
  have h139 := combine (by decide : Nat.Coprime 198702040623825965933697419 139) h137
    (lift (by decide) valid139 tested139.down he)

  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h139
  refine ⟨u,v,?_,?_⟩
  · rw [eb,hu,M,BinaryNine.D]
    ring
  · rw [ec,hv,M,BinaryNine.D]
    ring

end Center21

/-! ## Mixed parity at (12, 21, 21) -/

namespace Center21
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def Test (k i : ℕ) (a : ℤ) (n : ℕ) : Prop :=
  ∃ d h : ℕ, 137*BinaryNine.D=d*h ∧ 0<d ∧ h%2=1 ∧
    jacobiSym (a+(if h*i%4=1 then 2097152 else -2097152)*(2:ℤ)^(d*2^k)) n = -1

theorem plus {k i : ℕ} (hk : 5≤k) (hi : i=1 ∨ i=3) :
    Test k i 2101249 8813293871105 := by
  obtain ⟨d,h,hd,hp,hh,hs⟩ := BinaryNine.paired0 k i hk hi
  have hmod : 137*h*i%4=h*i%4 := by rw [mul_assoc,Nat.mul_mod]; omega
  refine ⟨d,137*h,by rw [hd]; ring,hp,by omega,?_⟩
  rw [hmod]
  exact hs

private lemma reduce (j d : ℕ) (s : ℤ) (hd : d=17595751043 ∨ d=38156007) :
    jacobiSym (-2093055+s*2^(d*2^(j+5))) 68501 =
    jacobiSym (-2093055+s*2^((d*2^(j%4+5))%2740)) 68501 := by
  have p : Function.Periodic (fun j : ℕ => (d*2^(j+5))%2740) 4 := by
    intro j
    dsimp only
    rw [show j+4+5=j+9 by omega,pow_add,pow_add 2 j 5,← mul_assoc,← mul_assoc,
      mul_comm d (2^j),mul_assoc,mul_assoc]
    exact (show d*2^9 ≡ d*2^5 [MOD 2740] by rcases hd with rfl|rfl <;> decide).mul_left _
  have h := p.nat_mul (j/4) (j%4)
  dsimp only [Nat.cast_id] at h
  rw [mul_comm (j/4),Nat.mod_add_div] at h
  have hp : (2:ZMod 68501)^2740=1 := by reduce_mod_char
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  push_cast
  rw [pow_eq_pow_mod (d*2^(j+5)) hp,h]

private lemma tiny {k : ℕ} (hk : 5≤k) (s : ℤ) (hs : s=2097152 ∨ s= -2097152) :
    jacobiSym (-2093055+s*2^(17595751043*2^k)) 68501 *
    jacobiSym (-2093055+s*2^(38156007*2^k)) 68501 = -1 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+5 := ⟨k-5,by omega⟩
  rw [reduce j _ _ (.inl rfl),reduce j _ _ (.inr rfl)]
  have h := Nat.mod_lt j (by decide : 0 < 4)
  rcases hs with rfl|rfl <;> interval_cases (j%4) <;>
    rw [OrbitSign.rewrite _ _ (by decide),OrbitSign.rewrite _ _ (by decide)] <;> decide +kernel

private lemma full {k : ℕ} (hk : 5≤k) (s : ℤ) (hs : s=2097152 ∨ s= -2097152) :
    jacobiSym (-2093055+s*2^(17595751043*2^k)) 8778925744129 *
    jacobiSym (-2093055+s*2^(38156007*2^k)) 8778925744129 = -1 := by
  obtain ⟨l,hl⟩ : ∃ l, 2^k=32*l := pow_dvd_pow 2 hk
  have ht : (2:ℤ)^(17595751043*2^k) ≡ 2^(38156007*2^k) [ZMOD 128157629] := by
    rw [hl,← mul_assoc,← mul_assoc,pow_mul _ (17595751043*32),pow_mul _ (38156007*32)]
    apply Int.ModEq.pow
    apply (ZMod.intCast_eq_intCast_iff' _ _ 128157629).mp
    simp only [Int.cast_pow, Int.cast_ofNat]
    reduce_mod_char
  have hu : ((2:ℤ)^(17595751043*2^k))^32039407 ≡ 1 [ZMOD 128157629] := by
    have hv : (2:ℤ)^(32*32039407) ≡ 1 [ZMOD 128157629] := by
      apply (ZMod.intCast_eq_intCast_iff' _ _ 128157629).mp
      simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      reduce_mod_char
    rw [← pow_mul,hl,show 17595751043*(32*l)*32039407=32*32039407*(17595751043*l) by ring,
      pow_mul _ (32*32039407)]
    simpa only [one_pow] using hv.pow (17595751043*l)
  have hnorm : (128157629:ℤ) ∣ (-2093055)^2+s^2 := by rcases hs with rfl|rfl <;> decide
  have hc : s.gcd 128157629=1 := by rcases hs with rfl|rfl <;> decide
  exact BinaryNine.opposite_pair (p:=128157629) (m:=68501) (by decide) hnorm hc ht
    ⟨32039407,by decide,hu⟩ (tiny hk s hs)

theorem minus {k : ℕ} (hk : 5≤k) (i : ℕ) : Test k i (-2093055) 8778925744129 := by
  let s : ℤ := if i%4=1 then 2097152 else -2097152
  have hp := full hk s (by unfold s; split <;> simp)
  rcases jacobiSym.trichotomy (-2093055+s*2^(17595751043*2^k)) 8778925744129 with h|h|h
  · rw [h,zero_mul] at hp
    contradiction
  · rw [h,one_mul] at hp
    refine ⟨38156007,137*BinaryNine.D/38156007,by decide,by decide,by decide,?_⟩
    rw [Nat.mul_mod (137*BinaryNine.D/38156007) i,show 137*BinaryNine.D/38156007%4=1 by decide,
      one_mul,Nat.mod_mod]
    exact hp
  · refine ⟨17595751043,137*BinaryNine.D/17595751043,by decide,by decide,by decide,?_⟩
    rw [Nat.mul_mod (137*BinaryNine.D/17595751043) i,show 137*BinaryNine.D/17595751043%4=1 by decide,
      one_mul,Nat.mod_mod]
    exact h

end Center21

/-! ## Two odd quotients at (12, 21, 21) -/

namespace Center21

private def J (d k p : ℕ) := jacobiSym ((2:ℤ)^(d*2^k)+1) p
private def OK (d : ℕ) := d=6105 ∨ d=14535 ∨ d=31395

private lemma big (k d : ℕ) (hk : 4≤k) (hd : OK d) :
    J d k 59017 = J 6105 k 59017 := by
  obtain ⟨l,hl⟩ : ∃ l, 2^k=16*l := pow_dvd_pow 2 hk
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  push_cast
  rw [hl,← mul_assoc,← mul_assoc,pow_mul _ (d*16),pow_mul _ (6105*16)]
  have he : (2:ZMod 59017)^(d*16)=2^(6105*16) := by
    rcases hd with rfl|rfl|rfl <;> reduce_mod_char
  rw [he]

private lemma nonzero (k : ℕ) (hk : 4≤k) :
    J 6105 k 59017=1 ∨ J 6105 k 59017= -1 := by
  let z : ℤ := 2^(6105*2^k)
  have hz : z^4215 ≡ 1 [ZMOD 59017] := by
    obtain ⟨l,hl⟩ : ∃ l, 2^k=16*l := pow_dvd_pow 2 hk
    have he : (2:ℤ)^(16*4215) ≡ 1 [ZMOD 59017] := by
      apply (ZMod.intCast_eq_intCast_iff' _ _ 59017).mp
      simp only [Int.cast_pow, Int.cast_ofNat, Int.cast_one]
      reduce_mod_char
    unfold z
    rw [← pow_mul,hl,show 6105*(16*l)*4215=16*4215*(6105*l) by ring,pow_mul _ (16*4215)]
    simpa only [one_pow] using he.pow (6105*l)
  apply jacobiSym.eq_one_or_neg_one
  let g := (z+1).gcd 59017
  have hd : (g:ℤ) ∣ 59017 := Int.gcd_dvd_right _ _
  have he : (-1:ℤ) ≡ z [ZMOD g] := by
    rw [Int.modEq_iff_dvd,sub_neg_eq_add]
    exact Int.gcd_dvd_left _ _
  have hf := (he.pow 4215).trans (hz.of_dvd hd)
  rw [(by decide : Odd 4215).neg_one_pow] at hf
  have h2 : (g:ℤ) ∣ 2 := by simpa using hf.dvd
  exact Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 2 59017)
    (by exact_mod_cast h2 : g ∣ 2) (by exact_mod_cast hd)

private lemma small (j d : ℕ) (hd : OK d) :
    J d (j+4) 71=jacobiSym ((2:ℤ)^((d*2^(j%3+4))%35)+1) 71 := by
  have hp : (2:ZMod 71)^35=1 := by reduce_mod_char
  have p : Function.Periodic (fun j : ℕ => (d*2^(j+4))%35) 3 := by
    intro j
    dsimp only
    rw [show j+3+4=j+7 by omega,pow_add,pow_add 2 j 4,← mul_assoc,← mul_assoc,
      mul_comm d (2^j),mul_assoc,mul_assoc]
    exact (show d*2^7 ≡ d*2^4 [MOD 35] by rcases hd with rfl|rfl|rfl <;> decide).mul_left _
  have h := p.nat_mul (j/3) (j%3)
  dsimp only [Nat.cast_id] at h
  rw [mul_comm (j/3),Nat.mod_add_div] at h
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  push_cast
  rw [pow_eq_pow_mod (d*2^(j+4)) hp,h]

theorem both (k : ℕ) (hk : 4≤k) :
    ∃ d h : ℕ, 137*BinaryNine.D=d*h ∧ 0<d ∧ h%2=1 ∧
    jacobiSym ((2:ℤ)^(d*2^k)+1) 4190207 = -1 := by
  obtain ⟨j,rfl⟩ : ∃ j,k=j+4 := ⟨k-4,by omega⟩
  have ht : ∃ d e, OK d ∧ OK e ∧ J d (j+4) 71=1 ∧ J e (j+4) 71= -1 := by
    have h := Nat.mod_lt j (by decide : 0<3)
    refine ⟨31395,if j%3=2 then 14535 else 6105,.inr (.inr rfl),?_,?_,?_⟩
    · unfold OK; split <;> simp
    · rw [small _ _ (.inr (.inr rfl))]
      interval_cases (j%3) <;> norm_num
    · split
      · rw [small _ _ (.inr (.inl rfl))]
        interval_cases (j%3) <;> first | omega | norm_num
      · rw [small _ _ (.inl rfl)]
        interval_cases (j%3) <;> first | omega | norm_num
  obtain ⟨d,e,hd,he,hp,hn⟩ := ht
  have test (a : ℕ) (ha : OK a) :
      J a (j+4) 4190207=J 6105 (j+4) 59017 * J a (j+4) 71 := by
    rw [← big _ a hk ha]
    unfold J
    rw [show 4190207=59017*71 by decide,jacobiSym.mul_right]
  have ex : ∃ a, OK a ∧ J a (j+4) 4190207 = -1 := by
    rcases nonzero _ hk with h|h
    · exact ⟨e,he,by rw [test e he,h,hn,one_mul]⟩
    · exact ⟨d,hd,by rw [test d hd,h,hp,mul_one]⟩
  obtain ⟨a,ha,h⟩ := ex
  refine ⟨a,137*BinaryNine.D/a,?_,?_,?_,h⟩
  all_goals rcases ha with rfl|rfl|rfl <;> decide

private def S (T h i j : ℕ) :=
  4097+2097152*T^((h*i)%4)+2097152*T^((h*j)%4)

private lemma symbol {T h i j : ℕ} (ht : T%8=0) (lt : 2≤T)
    (hh : h%2=1) (hi : i=1 ∨ i=3) (hj : j=0 ∨ j=2) :
    jacobiSym (S T h i j) (T^2+1) =
    jacobiSym ((if j=0 then 2101249 else -2093055)+
      (if h*i%4=1 then 2097152 else -2097152)*(T:ℤ))
      (if j=0 then 8813293871105 else 8778925744129) := by
  have ho : h*i%4=1 ∨ h*i%4=3 := by rcases hi with rfl|rfl <;> omega
  have he : h*j%4=j := by rcases hj with rfl|rfl <;> omega
  have h1 := ZMod.natCast_self (T^2+1)
  push_cast at h1
  have h2 := eq_neg_of_add_eq_zero_left h1
  have h3 : (T:ZMod (T^2+1))^3 = -(T:ZMod (T^2+1)) := by
    rw [pow_succ (T:ZMod (T^2+1)) 2,h2,neg_one_mul]
  rw [← BinaryNine.gaussian ht]
  · apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    unfold S
    rw [he]
    push_cast
    rcases ho with ho|ho <;> rcases hj with rfl|rfl <;>
      norm_num [ho,h2,h3] <;> ring
  all_goals rcases hj with rfl|rfl <;> rcases ho with ho|ho <;>
    simp only [ho,ite_true,ite_false,OfNat.ofNat_ne_zero] <;>
    first | decide | (norm_num; omega)

private lemma mixed {k i j : ℕ} (hk : 4≤k) (hi : i=1 ∨ i=3) (hj : j=0 ∨ j=2) :
    ∃ d h : ℕ, M=d*h ∧ 0<d ∧ jacobiSym (S (2^(d*2^k)) h i j) ( (2^(d*2^k))^2+1) = -1 := by
  by_cases hk' : k=4
  · subst k
    refine ⟨1,M,by simp,by decide,?_⟩
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> norm_num [S,M,BinaryNine.D]
  have ha : Test k i (if j=0 then 2101249 else -2093055)
      (if j=0 then 8813293871105 else 8778925744129) := by
    rcases hj with rfl|rfl
    · exact plus (by omega) hi
    · exact minus (by omega) i
  obtain ⟨d,h,hd,hp,hh,hs⟩ := ha
  refine ⟨d,h,hd,hp,?_⟩
  have he : 3 ≤ d*2^k := by
    have h1 : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hp)
  have ht : 2^(d*2^k)%8=0 :=
    Nat.mod_eq_zero_of_dvd (show 2^3 ∣ 2^(d*2^k) from pow_dvd_pow 2 he)
  rw [symbol ht (le_trans (by decide : 2≤2^3) (Nat.pow_le_pow_right (by decide) he)) hh hi hj]
  push_cast
  exact hs

private lemma sameOdd {k i j : ℕ} (hk : 4≤k) (hi : i=1 ∨ i=3) (hj : j=1 ∨ j=3) :
    ∃ d h : ℕ, M=d*h ∧ 0<d ∧ jacobiSym (S (2^(d*2^k)) h i j) (2^(d*2^k)+1) = -1 := by
  obtain ⟨d,h,hd,hp,hh,hs⟩ := both k hk
  refine ⟨d,h,hd,hp,?_⟩
  let T := 2^(d*2^k)
  have he : 2 ≤ d*2^k := by
    have h1 : 2^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hp)
  have ht : T%4=0 := Nat.mod_eq_zero_of_dvd
    (show 2^2 ∣ 2^(d*2^k) from pow_dvd_pow 2 he)
  have ht' : (T+1)%4=1 := by omega
  have ht'' := ZMod.natCast_self (T+1)
  push_cast at ht''
  have ha : h*i%4=1 ∨ h*i%4=3 := by rcases hi with rfl|rfl <;> omega
  have hb : h*j%4=1 ∨ h*j%4=3 := by rcases hj with rfl|rfl <;> omega
  change jacobiSym (S T h i j) (T+1) = -1
  have eq : jacobiSym (S T h i j) (T+1)=jacobiSym (-(4190207:ℤ)) (T+1) := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    unfold S
    push_cast
    rw [eq_neg_of_add_eq_zero_left ht'']
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> rw [ha,hb] <;> ring
  rw [eq,jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_eq_if_mod_four,
    if_neg (by omega : (T+1)%2 ≠ 0),ht',if_pos rfl,one_mul]
  change jacobiSym ((4190207:ℕ):ℤ) (T+1) = -1
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) ht']
  unfold T
  push_cast
  exact hs

private lemma evenLeft (x k u v : ℕ) (hk : 4 ≤ k)
    (hs : x^2=4097+2097152*2^(M*2^k*u)+2097152*2^(M*2^k*v)) :
    2 ∣ u := by
  by_contra hn
  have hi : u%4=1 ∨ u%4=3 := by omega
  have test : ∃ d h r : ℕ, M=d*h ∧ 0<d ∧
      jacobiSym (S (2^(d*2^k)) h (u%4) (v%4)) (BinaryNine.modulus (2^(d*2^k)) r) = -1 := by
    by_cases hv : v%2=0
    · obtain ⟨d,h,hd,hp,hh⟩ := mixed hk hi (by omega : v%4=0 ∨ v%4=2)
      exact ⟨d,h,1,hd,hp,hh⟩
    · obtain ⟨d,h,hd,hp,hh⟩ := sameOdd hk hi (by omega : v%4=1 ∨ v%4=3)
      exact ⟨d,h,0,hd,hp,hh⟩
  obtain ⟨d,h,r,hd,_,ht⟩ := test
  rw [hd] at hs
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one ht
  refine ⟨(x:ZMod (BinaryNine.modulus (2^(d*2^k)) r)),?_⟩
  rw [← sq,← Nat.cast_pow,hs]
  unfold S
  push_cast
  rw [BinaryNine.reduce_power k d h _ u rfl r,BinaryNine.reduce_power k d h _ v rfl r]
  push_cast
  rfl

theorem at_center (x b c : ℕ) (hb : b%5040=21) (hc : c%5040=21)
    (hs : x^2=1+2^12+2^b+2^c) : b=21 ∧ c=21 := by
  obtain ⟨u,v,hu,hv⟩ := lifts x b c hb hc hs
  have all (r : ℕ) : ∃ y z, u=2^r*y ∧ v=2^r*z := by
    induction r with
    | zero => exact ⟨u,v,by simp,by simp⟩
    | succ r ih =>
      obtain ⟨y,z,hy,hz⟩ := ih
      have he : x^2=4097+2097152*2^(M*2^(r+4)*y)+2097152*2^(M*2^(r+4)*z) := by
        rw [hs,hu,hv,hy,hz,pow_add 2 21,pow_add 2 21,pow_add 2 r 4]
        ring
      obtain ⟨a,ha⟩ := evenLeft x _ _ _ (by omega) he
      rw [add_right_comm 4097] at he
      obtain ⟨b,hb⟩ := evenLeft x _ _ _ (by omega) he
      exact ⟨a,b,by rw [hy,ha,pow_succ,mul_assoc],by rw [hz,hb,pow_succ,mul_assoc]⟩
  have zero (t : ℕ) (h : 2^t ∣ t) : t=0 := by
    by_contra hn
    exact (Nat.not_le_of_lt (Nat.lt_two_pow_self (n:=t))) (Nat.le_of_dvd (by omega) h)
  obtain ⟨a,_,ha,_⟩ := all u
  obtain ⟨_,d,_,hd⟩ := all v
  rw [zero u ⟨a,ha⟩,mul_zero,add_zero] at hu
  rw [zero v ⟨d,hd⟩,mul_zero,add_zero] at hv
  exact ⟨hu,hv⟩

end Center21

/-! ## Binary lifts at the three remaining equal pairs -/

namespace FourOnesDeparture

private def divisors : List ℕ :=
  [1,3,5,7,9,11,15,21,33,35,45,55,63,77,99,105,165,231,315,385,495,693,1155,3465]

private theorem validDiv (d : ℕ) (hd : d ∈ divisors) :
    0 < d ∧ d * (3465/d) = 3465 ∧ Odd (3465/d) := by
  have h : ∀ v ∈ divisors, 0 < v ∧ v * (3465/v) = 3465 ∧ (3465/v)%2 = 1 :=
    by decide +kernel
  exact ⟨(h d hd).1,(h d hd).2.1,Nat.odd_iff.mpr (h d hd).2.2⟩

private def witness {n : ℕ} (z : ZMod n) : Bool :=
  divisors.any (fun d => decide (jacobiSym ((z^d + 1).val : ℤ) n = -1))

private def walk {n : ℕ} : ℕ → ZMod n → Bool
  | 0, z => decide (z = 256)
  | l+1, z => if witness z then walk l (z*z) else false

private def certified (n l : ℕ) : Prop :=
  walk (l+1) (256 : ZMod n) = true

private def state (n k : ℕ) : ZMod n := 2 ^ (8*2^k)

private theorem every {n l : ℕ} (h : certified n l) (k : ℕ) :
    ∃ d ∈ divisors, jacobiSym (((state n k)^d+1).val : ℤ) n = -1 := by
  have inv (i : ℕ) : ∃ j, walk (j+1) (state n i) = true := by
    induction i with
    | zero =>
      refine ⟨l,?_⟩
      rw [show state n 0 = 256 by unfold state; norm_num]
      exact h
    | succ i ih =>
      obtain ⟨j,hj⟩ := ih
      have hs : state n (i+1) = state n i * state n i := by
        unfold state
        rw [pow_succ, ← mul_assoc, pow_mul, sq]
      rw [walk] at hj
      split at hj
      · rw [hs]
        cases j with
        | zero =>
          rw [walk,decide_eq_true_eq] at hj
          rw [hj]
          exact ⟨l,h⟩
        | succ j => exact ⟨j,hj⟩
      · contradiction
  obtain ⟨j,hj⟩ := inv k
  rw [walk] at hj
  split at hj
  · rename_i hw
    simpa only [witness,List.any_eq_true,decide_eq_true_eq] using hw
  · contradiction

private def fastWitness (n z : ℕ) : Bool :=
  divisors.any fun d => checkSign 100 ((z^d+1)%n) n false

private def fastWalk (n : ℕ) : ℕ → ℕ → Bool
  | 0, z => z%n == 256%n
  | k+1, z => fastWitness n z && fastWalk n k (z*z%n)

private theorem fastWitness_ok {n z : ℕ} (hn : n%2=1) (h : fastWitness n z = true) :
    witness (z : ZMod n) = true := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d,hd,hj⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨d,hd,decide_eq_true ?_⟩
  have he := sign_ok (flip:=false) hn hj
  rw [show (z : ZMod n)^d + 1 = ((z^d+1:ℕ) : ZMod n) by push_cast; rfl,
    ZMod.val_natCast]
  exact he

private theorem fastWalk_ok {n l z : ℕ} (hn : n%2=1) (h : fastWalk n l z = true) :
    walk l (z : ZMod n) = true := by
  induction l generalizing z with
  | zero =>
    rw [walk,decide_eq_true_eq]
    rw [fastWalk,beq_iff_eq] at h
    simpa only [Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff' z 256 n).mpr h
  | succ k ih =>
    rw [fastWalk,Bool.and_eq_true] at h
    rw [walk,if_pos (fastWitness_ok hn h.1)]
    have he := ih h.2
    rwa [ZMod.natCast_mod,Nat.cast_mul] at he

private theorem fast_certified {n l : ℕ} (hn : n%2=1)
    (h : fastWalk n (l+1) 256 = true) : certified n l := by
  unfold certified
  simpa only [Nat.cast_ofNat] using fastWalk_ok hn h

set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

private def proofData34 : PLift (certified 513 5) := ⟨fast_certified (by decide) (by decide +kernel)⟩
private theorem small9 : certified 513 5 := proofData34.down
private def proofData35 : PLift (certified 65023 23) := ⟨fast_certified (by decide) (by decide +kernel)⟩
private theorem large9 : certified 65023 23 := proofData35.down
private def proofData36 : PLift (certified 8193 11) := ⟨fast_certified (by decide) (by decide +kernel)⟩
private theorem small13 : certified 8193 11 := proofData36.down

private def checkEdge (n z : ℕ) : Bool :=
  divisors.any fun d => OrbitSign.fast n ((z^d+1)%n) == -1

private def chunk (n b : ℕ) : ℕ → ℕ → Bool
  | 0, z => z == b
  | k+1, z => checkEdge n z && chunk n b k (z*z%n)

private theorem checkEdge_ok {n z : ℕ}
    (h : checkEdge n z = true) : witness (z:ZMod n) = true := by
  obtain ⟨d,hd,he⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨d,hd,decide_eq_true ?_⟩
  rw [beq_iff_eq,OrbitSign.fast_eq] at he
  rw [show (z : ZMod n)^d + 1 = ((z^d+1:ℕ) : ZMod n) by push_cast; rfl,
    ZMod.val_natCast]
  exact he

private def path (n a b k : ℕ) : Prop :=
  ∀ l, walk l (b:ZMod n) = true → walk (l+k) (a:ZMod n) = true

private theorem chunk_ok {n a b k : ℕ} (h : chunk n b k a = true) : path n a b k := by
  induction k generalizing a with
  | zero =>
    rw [chunk,beq_iff_eq] at h
    subst b
    exact fun _ h => h
  | succ k ih =>
    rw [chunk,Bool.and_eq_true] at h
    intro l hl
    have he := ih h.2 l hl
    rw [Nat.add_succ,walk,if_pos (checkEdge_ok h.1)]
    rwa [ZMod.natCast_mod,Nat.cast_mul] at he

private def proofData39 : PLift (path 16769023 256 14008425 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_0 : path 16769023 256 14008425 3600 := proofData39.down
private def proofData40 : PLift (path 16769023 14008425 5937695 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_1 : path 16769023 14008425 5937695 3600 := proofData40.down
private def proofData41 : PLift (path 16769023 5937695 14417823 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_2 : path 16769023 5937695 14417823 3600 := proofData41.down
private def proofData42 : PLift (path 16769023 14417823 3960031 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_3 : path 16769023 14417823 3960031 3600 := proofData42.down
private def proofData43 : PLift (path 16769023 3960031 1011649 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_4 : path 16769023 3960031 1011649 3600 := proofData43.down
private def proofData44 : PLift (path 16769023 1011649 15279536 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_5 : path 16769023 1011649 15279536 3600 := proofData44.down
private def proofData45 : PLift (path 16769023 15279536 11623694 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_6 : path 16769023 15279536 11623694 3600 := proofData45.down
private def proofData46 : PLift (path 16769023 11623694 6484266 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_7 : path 16769023 11623694 6484266 3600 := proofData46.down
private def proofData47 : PLift (path 16769023 6484266 5626012 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_8 : path 16769023 6484266 5626012 3600 := proofData47.down
private def proofData48 : PLift (path 16769023 5626012 5723445 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_9 : path 16769023 5626012 5723445 3600 := proofData48.down
private def proofData49 : PLift (path 16769023 5723445 14274846 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_10 : path 16769023 5723445 14274846 3600 := proofData49.down
private def proofData50 : PLift (path 16769023 14274846 8578214 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_11 : path 16769023 14274846 8578214 3600 := proofData50.down
private def proofData51 : PLift (path 16769023 8578214 15138245 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_12 : path 16769023 8578214 15138245 3600 := proofData51.down
private def proofData52 : PLift (path 16769023 15138245 2013086 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_13 : path 16769023 15138245 2013086 3600 := proofData52.down
private def proofData53 : PLift (path 16769023 2013086 8701403 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_14 : path 16769023 2013086 8701403 3600 := proofData53.down
private def proofData54 : PLift (path 16769023 8701403 3444564 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_15 : path 16769023 8701403 3444564 3600 := proofData54.down
private def proofData55 : PLift (path 16769023 3444564 13952626 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_16 : path 16769023 3444564 13952626 3600 := proofData55.down
private def proofData56 : PLift (path 16769023 13952626 14228658 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_17 : path 16769023 13952626 14228658 3600 := proofData56.down
private def proofData57 : PLift (path 16769023 14228658 13614914 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_18 : path 16769023 14228658 13614914 3600 := proofData57.down
private def proofData58 : PLift (path 16769023 13614914 10777230 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_19 : path 16769023 13614914 10777230 3600 := proofData58.down
private def proofData59 : PLift (path 16769023 10777230 739046 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_20 : path 16769023 10777230 739046 3600 := proofData59.down
private def proofData60 : PLift (path 16769023 739046 9915759 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_21 : path 16769023 739046 9915759 3600 := proofData60.down
private def proofData61 : PLift (path 16769023 9915759 7846198 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_22 : path 16769023 9915759 7846198 3600 := proofData61.down
private def proofData62 : PLift (path 16769023 7846198 11778509 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_23 : path 16769023 7846198 11778509 3600 := proofData62.down
private def proofData63 : PLift (path 16769023 11778509 13208871 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_24 : path 16769023 11778509 13208871 3600 := proofData63.down
private def proofData64 : PLift (path 16769023 13208871 12624057 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_25 : path 16769023 13208871 12624057 3600 := proofData64.down
private def proofData65 : PLift (path 16769023 12624057 5698900 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_26 : path 16769023 12624057 5698900 3600 := proofData65.down
private def proofData66 : PLift (path 16769023 5698900 11989666 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_27 : path 16769023 5698900 11989666 3600 := proofData66.down
private def proofData67 : PLift (path 16769023 11989666 5272815 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_28 : path 16769023 11989666 5272815 3600 := proofData67.down
private def proofData68 : PLift (path 16769023 5272815 13454162 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_29 : path 16769023 5272815 13454162 3600 := proofData68.down
private def proofData69 : PLift (path 16769023 13454162 1372465 3600) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_30 : path 16769023 13454162 1372465 3600 := proofData69.down
private def proofData70 : PLift (path 16769023 1372465 256 2940) := ⟨chunk_ok (by decide +kernel)⟩
private theorem block13_31 : path 16769023 1372465 256 2940 := proofData70.down
private theorem large13 : certified 16769023 114539 := by
  have h : walk 0 ((256:ℕ) : ZMod 16769023) = true := by rw [walk,decide_eq_true_eq]; norm_num
  have h := block13_31 _ h
  have h := block13_30 _ h
  have h := block13_29 _ h
  have h := block13_28 _ h
  have h := block13_27 _ h
  have h := block13_26 _ h
  have h := block13_25 _ h
  have h := block13_24 _ h
  have h := block13_23 _ h
  have h := block13_22 _ h
  have h := block13_21 _ h
  have h := block13_20 _ h
  have h := block13_19 _ h
  have h := block13_18 _ h
  have h := block13_17 _ h
  have h := block13_16 _ h
  have h := block13_15 _ h
  have h := block13_14 _ h
  have h := block13_13 _ h
  have h := block13_12 _ h
  have h := block13_11 _ h
  have h := block13_10 _ h
  have h := block13_9 _ h
  have h := block13_8 _ h
  have h := block13_7 _ h
  have h := block13_6 _ h
  have h := block13_5 _ h
  have h := block13_4 _ h
  have h := block13_3 _ h
  have h := block13_2 _ h
  have h := block13_1 _ h
  have h := block13_0 _ h
  unfold certified
  change walk 114540 ((256:ℕ) : ZMod 16769023) = true
  exact h
private def proofData37 : PLift (certified 32769 3) := ⟨fast_certified (by decide) (by decide +kernel)⟩
private theorem small15 : certified 32769 3 := proofData37.down
private def proofData38 : PLift (certified 268402687 995) := ⟨fast_certified (by decide) (by decide +kernel)⟩
private theorem large15 : certified 268402687 995 := proofData38.down

private def signed (a b i j : ℕ) : ℤ :=
  1 + 2^a + 2^b*(-1)^i + 2^b*(-1)^j

private theorem reciprocal {n k d : ℕ} (hn : Odd n) (hd : 0 < d)
    (h : jacobiSym (((state n k)^d+1).val : ℤ) n = -1) :
    jacobiSym (↑n) (2^(8*2^k*d)+1) = -1 ∧
    jacobiSym (-(↑n : ℤ)) (2^(8*2^k*d)+1) = -1 := by
  let q := 2^(8*2^k*d)+1
  have hq : q%4 = 1 := by
    have h1 := Nat.one_le_pow k 2 (by decide)
    have h2 := Nat.le_mul_of_pos_right (8*2^k) hd
    have hdiv : 4 ∣ 2^(8*2^k*d) := pow_dvd_pow 2 (by omega : 2 ≤ 8*2^k*d)
    unfold q
    omega
  have hqodd : Odd q := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hq)
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hj : jacobiSym (↑n) q = -1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hn hq]
    refine Eq.trans (jacobiSym.mod_left' ?_) h
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    unfold q state
    push_cast
    rw [pow_mul _ (8*2^k),ZMod.natCast_zmod_val]
  refine ⟨hj,?_⟩
  rw [jacobiSym.neg _ hqodd,ZMod.χ₄_nat_one_mod_four hq,hj,one_mul]

private theorem signed_congr {q m : ℕ} (a b i j : ℕ)
    (hp : (2 : ZMod q)^m = -1) :
    let e := rep ((b:ℤ)+m*i) (m*2)
    let f := rep ((b:ℤ)+m*j) (m*2)
    jacobiSym (↑(1+2^a+2^e+2^f : ℕ)) q = jacobiSym (signed a b i j) q := by
  have hpow : (2 : ZMod q)^(m*2) = 1 := by rw [pow_mul,hp,neg_one_sq]
  have hc (t : ℕ) : (2 : ZMod q)^(rep ((b:ℤ)+m*t) (m*2)) =
      2^b*(-1)^t := by
    have hm : rep ((b:ℤ)+m*t) (m*2) ≡ b+m*t [MOD m*2] := by
      rw [show (b:ℤ)+m*t = ↑(b+m*t : ℕ) by push_cast; rfl]
      unfold rep Nat.ModEq
      rw [← Int.natCast_emod,Int.toNat_natCast,Nat.mod_mod]
    rw [pow_eq_pow_of_modEq hm hpow,pow_add,pow_mul,hp]
  dsimp only
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  unfold signed
  push_cast
  rw [hc i,hc j]

private theorem direction {a b i j n l : ℕ} (hn : Odd n)
    (hs : signed a b i j = ↑n ∨ signed a b i j = -(↑n : ℤ))
    (h : certified n l) (k : ℕ) :
    Excluded a ((27720*2^k)*2)
      ((b:ℤ)+↑(27720*2^k : ℕ)*i) ((b:ℤ)+↑(27720*2^k : ℕ)*j) := by
  obtain ⟨d,hd,hj⟩ := every h k
  obtain ⟨hdpos,hdm,hodd⟩ := validDiv d hd
  let q := 2^(8*2^k*d)+1
  have hp : (2 : ZMod q)^(27720*2^k) = -1 := by
    have ht : (2 : ZMod q)^(8*2^k*d) = -1 := by
      have hz := ZMod.natCast_self q
      change (↑(2^(8*2^k*d)+1 : ℕ) : ZMod q) = 0 at hz
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have he : 27720*2^k = (8*2^k*d)*(3465/d) := by
      rw [mul_assoc (8*2^k) d _,hdm]
      ring
    rw [he,pow_mul,ht,hodd.neg_one_pow]
  refine ⟨q,by rw [pow_mul,hp,neg_one_sq],?_⟩
  rw [signed_congr a b i j hp]
  obtain ⟨hpos,hneg⟩ := reciprocal hn hdpos hj
  rcases hs with hs | hs
  · rw [hs]; exact hpos
  · rw [hs]; exact hneg

private theorem row (a b : ℕ) {n₁ n₂ l₁ l₂ : ℕ}
    (h₁ : certified n₁ l₁) (h₂ : certified n₂ l₂)
    (ho₁ : n₁%2 = 1) (ho₂ : n₂%2 = 1)
    (h01 : signed a b 0 1 = ↑n₁)
    (h10 : signed a b 1 0 = ↑n₁)
    (h11 : signed a b 1 1 = -(↑n₂ : ℤ)) :
    Levels a 27720 2 b b := by
  intro k i j hi hj hn
  have cases : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=1) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact direction (Nat.odd_iff.mpr ho₁) (.inl h01) h₁ k
  · exact direction (Nat.odd_iff.mpr ho₁) (.inl h10) h₁ k
  · exact direction (Nat.odd_iff.mpr ho₂) (.inr h11) h₂ k

theorem binary (a : ℕ) (B C : ℤ)
    (ht : (a=9 ∧ B=15 ∧ C=15) ∨ (a=13 ∧ B=23 ∧ C=23) ∨ (a=15 ∧ B=27 ∧ C=27)) :
    Levels a 27720 2 B C := by
  rcases ht with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · apply row 9 15 small9 large9 <;> decide +kernel
  · apply row 13 23 small13 large13 <;> decide +kernel
  · apply row 15 27 small15 large15 <;> decide +kernel

end FourOnesDeparture

/-! ## The center (15, 15, 9)

When the first exponent moves by an odd multiple, T+1 suffices.
Otherwise the second multiple is odd, so use T²+1 and a Gaussian norm. -/
namespace Center15

def D : ℕ := 143641200582193569255

def coeff (h j : ℕ) : ℤ :=
  if j=0 then 1 else if h*j%4=1 then 512 else -512

def J (a : ℤ) (j n d z : ℕ) :=
  jacobiSym (a+coeff (D/d) j*(2:ℤ)^((d*z)%1332)) n

def Fits (d : ℕ) : Prop := D=d*(D/d) ∧ 0<d ∧ D/d%2=1

def pairs : List (ℕ × ℕ) := [(565,254124585),(1105,13209767364385),(6221095,64772235)]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16000 in
theorem small : ∀ t ∈ List.range 6,
    (∀ n ∈ [511,513], ∃ d ∈ [1,5,7], J 1 0 n d (2^(3+t)) = -1) ∧
    (∀ j ∈ [1,3], ∃ d ∈ [1,17], J 1 j 262145 d (2^(3+t)) = -1) := by
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 16000 in
theorem large : ∀ t ∈ List.range 36, ∀ j ∈ [1,3],
    ∃ w ∈ pairs, J 65537 j 593 w.1 (2^(3+t))*J 65537 j 593 w.2 (2^(3+t)) = -1 := by
  decide +kernel

theorem cycle (k l p : ℕ) (hk : 3 ≤ k) (hp : 0<p)
    (hc : 2^(3+p) ≡ 2^3 [MOD l]) :
    ∃ t ∈ List.range p, 2^k ≡ 2^(3+t) [MOD l] := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨0,List.mem_range.mpr hp, Nat.ModEq.refl _⟩
  | succ k _ ih =>
    obtain ⟨t,ht,he⟩ := ih
    have ht' := List.mem_range.mp ht
    have h : 2^(k+1) ≡ 2^(3+(t+1)) [MOD l] := by
      rw [← Nat.add_assoc 3 t, pow_succ, pow_succ _ (3+t)]
      exact he.mul_right _
    by_cases hx : t+1=p
    · rw [hx] at h
      exact ⟨0,List.mem_range.mpr hp,h.trans hc⟩
    · exact ⟨t+1,List.mem_range.mpr (by omega),h⟩

theorem power {n L x y : ℕ} (hn : 2^L%n=1) (h : x ≡ y [MOD L]) :
    (2:ℤ)^x ≡ 2^y [ZMOD (n:ℤ)] := by
  have hz : (2:ZMod n)^L=1 := by
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      using congrArg (fun w : ℕ => (w:ZMod n)) hn
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  push_cast
  rw [pow_eq_pow_mod x hz,pow_eq_pow_mod y hz,h]

theorem changeJ {L k z n : ℕ} (a : ℤ) (j d : ℕ) (hn : 2^L%n=1) (hl : L ∣ 1332)
    (he : 2^k ≡ z [MOD L]) :
    jacobiSym (a+coeff (D/d) j*(2:ℤ)^(d*2^k)) n = J a j n d z := by
  have h := (he.mul_left d).trans (((Nat.mod_modEq _ 1332).of_dvd hl).symm)
  exact jacobiSym.mod_left' (((power hn h).mul_left (coeff (D/d) j)).add_left a).eq

theorem period : 2^603620%7243441=1 := by decide +kernel

def Row (k j : ℕ) (a : ℤ) (n : ℕ) : Prop :=
  ∃ d : ℕ, Fits d ∧ jacobiSym (a+coeff (D/d) j*(2:ℤ)^(d*2^k)) n = -1

theorem direct {k j n : ℕ} (hk : 3≤k)
    (hn : (j=0 ∧ n ∈ [511,513]) ∨ (j ∈ [1,3] ∧ n=262145)) :
    Row k j 1 n := by
  obtain ⟨t,ht,he⟩ := cycle k 36 6 hk (by decide) (by decide)
  obtain ⟨h₁,h₂⟩ := small t ht
  rcases hn with ⟨rfl,hn⟩ | ⟨hj,rfl⟩
  · obtain ⟨d,hd,h⟩ := h₁ n hn
    have fit : ∀ d ∈ [1,5,7], Fits d := by unfold Fits; decide
    have per : ∀ n ∈ [511,513], 2^36%n=1 := by decide
    exact ⟨d,fit d hd,(changeJ 1 0 d (per n hn) (by decide) he).trans h⟩
  · obtain ⟨d,hd,h⟩ := h₂ j hj
    have fit : ∀ d ∈ [1,17], Fits d := by unfold Fits; decide
    exact ⟨d,fit d hd,(changeJ 1 j d (n:=262145) (L:=36) (by decide) (by decide) he).trans h⟩

/- The two exponents coincide modulo the period at 7243441. Their common
symbol is nonzero because their powers of two have odd order there. -/
theorem paired {k j : ℕ} (hk : 3≤k) (hj : j ∈ [1,3]) :
    Row k j 65537 4295360513 := by
  obtain ⟨t,ht,he⟩ := cycle k 148 36 hk (by decide) (by decide)
  obtain ⟨⟨d,e⟩,hw,hs⟩ := large t ht j hj
  have fits : ∀ w ∈ pairs, Fits w.1 ∧ Fits w.2 ∧ D/w.1%4=D/w.2%4 ∧
      w.1 ≡ w.2 [MOD 603620] := by unfold Fits; decide
  obtain ⟨hd,hf,hsame,hde⟩ := fits (d,e) hw
  have hs' := changeJ 65537 j (n:=593) (L:=148) (k:=k) (z:=2^(3+t))
  change d ≡ e [MOD 603620] at hde
  have hcoeff : coeff (D/e) j = coeff (D/d) j := by
    have h : (D/d)*j%4=(D/e)*j%4 := Nat.ModEq.mul_right j hsame
    unfold coeff
    rw [h]
  let B := coeff (D/d) j
  have hB : B=512 ∨ B= -512 := by
    have hj' : j ≠ 0 := by simp at hj; omega
    unfold B coeff
    rw [if_neg hj']
    split <;> simp
  have hnorm : (7243441:ℤ) ∣ 65537^2+B^2 := by rcases hB with h|h <;> rw [h] <;> decide
  have hc : B.gcd (7243441:ℤ) = 1 := by rcases hB with h|h <;> rw [h] <;> decide
  have ht' := power period (Nat.ModEq.mul_right (2^k) hde)
  have hr : ((2:ℤ)^(d*2^k))^150905 ≡ 1 [ZMOD 7243441] := by
    rw [← pow_mul]
    obtain ⟨u,hu⟩ : 4 ∣ 2^k := pow_dvd_pow 2 (by omega : 2≤k)
    have h : d*2^k*150905 ≡ 0 [MOD 603620] := by
      rw [hu,show d*(4*u)*150905=603620*(d*u) by ring]
      exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    simpa only [pow_zero,Nat.cast_ofNat] using power period h
  change J 65537 j 593 d _ * J 65537 j 593 e _ = -1 at hs
  rw [← hs' d (by decide) (by decide) he,← hs' e (by decide) (by decide) he,hcoeff] at hs
  have neg := BinaryNine.opposite_pair (A:=65537) (p:=7243441) (m:=593)
    (by decide) hnorm hc ht' ⟨150905,by decide,hr⟩ hs
  rcases jacobiSym.trichotomy (65537+B*(2:ℤ)^(d*2^k)) (7243441*593) with h|h|h
  · rw [h,zero_mul] at neg
    contradiction
  · rw [h,one_mul] at neg
    refine ⟨e,hf,?_⟩
    rw [hcoeff]
    exact neg
  · exact ⟨d,hd,h⟩

def S (T h i j : ℕ) :=
  32769+32768*T^((h*i)%4)+512*T^((h*j)%4)

private theorem linear {T h i j : ℕ} (ht : T%8=0) (hh : h%2=1) (hi : i%2=1) :
    jacobiSym (S T h i j) (T+1) = jacobiSym (1+(T:ℤ)) (if j%2=0 then 513 else 511) := by
  have h1 := ZMod.natCast_self (T+1)
  push_cast at h1
  have h2 := eq_neg_of_add_eq_zero_left h1
  have hi' : Odd (h*i%4) := by
    have he : h*i%2=1 := by rw [Nat.mul_mod,hh,hi]
    exact Nat.odd_iff.mpr (by omega)
  have he : h*j%2=j%2 := by rw [Nat.mul_mod,hh,one_mul,Nat.mod_mod]
  have hu : (T+1)%8=1 := by omega
  have hm : jacobiSym (S T h i j) (T+1) =
      jacobiSym (if j%2=0 then 513 else -511) (T+1) := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    unfold S
    push_cast
    rw [h2,hi'.neg_one_pow]
    split
    · have hj : Even (h*j%4) := Nat.even_iff.mpr (by omega)
      rw [hj.neg_one_pow]
      norm_num
    · have hj : Odd (h*j%4) := Nat.odd_iff.mpr (by omega)
      rw [hj.neg_one_pow]
      norm_num
  rw [hm,add_comm (1:ℤ),← Nat.cast_one (R:=ℤ),← Nat.cast_add]
  split
  · exact BinaryNine.oddPartSwap (k:=0) (by decide) (by decide) hu
  · exact BinaryNine.oddPartSwap (k:=0) (by decide) (by decide) hu

set_option maxHeartbeats 1000000 in
private theorem quadratic {T h i j : ℕ} (ht : T%8=0) (hl : 256≤T)
    (hh : h%2=1) (hi : i=0 ∨ i=2) (hj : j=1 ∨ j=3) :
    jacobiSym (S T h i j) (T^2+1) =
    jacobiSym ((if i=0 then 65537 else 1)+coeff h j*(T:ℤ))
      (if i=0 then 4295360513 else 262145) := by
  have ho : h*j%4=1 ∨ h*j%4=3 := by rcases hj with rfl|rfl <;> omega
  have he : h*i%4=i := by rcases hi with rfl|rfl <;> omega
  have hn : j≠0 := by omega
  have h1 := ZMod.natCast_self (T^2+1)
  push_cast at h1
  have h2 := eq_neg_of_add_eq_zero_left h1
  have h3 : (T:ZMod (T^2+1))^3 = -(T:ZMod (T^2+1)) := by
    rw [pow_succ (T:ZMod (T^2+1)) 2,h2,neg_one_mul]
  unfold coeff
  rw [if_neg hn,← BinaryNine.gaussian ht]
  · apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    unfold S
    rw [he]
    push_cast
    rcases ho with ho|ho <;> rcases hi with rfl|rfl <;>
      norm_num [ho,h2,h3]
  all_goals rcases hi with rfl|rfl <;> rcases ho with ho|ho <;>
    simp only [ho,ite_true,ite_false,OfNat.ofNat_ne_zero] <;>
    first | decide | (norm_num; omega)

theorem negative (k i j : ℕ) (hk : 3≤k) (hi : i<4) (hj : j<4)
    (hne : i%2≠0 ∨ j%2≠0) :
    ∃ d h : ℕ, D=d*h ∧
      let T := 2^(d*2^k)
      jacobiSym (S T h i j) (BinaryNine.modulus T (i+1)) = -1 := by
  have bounds (d : ℕ) (hd : 0<d) :
      2^(d*2^k)%8=0 ∧ 256≤2^(d*2^k) := by
    have hx : 8 ≤ d*2^k :=
      (Nat.pow_le_pow_right (by decide : 0<2) hk).trans (Nat.le_mul_of_pos_left _ hd)
    exact ⟨Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 3≤d*2^k)),
      Nat.pow_le_pow_right (by decide : 0<2) hx⟩
  by_cases he : i%2=0
  · have hji : j ∈ [1,3] := by simp; omega
    have hr : Row k j (if i=0 then 65537 else 1) (if i=0 then 4295360513 else 262145) := by
      split
      · exact paired hk hji
      · exact direct hk (.inr ⟨hji,rfl⟩)
    obtain ⟨d,⟨hd,hp,hh⟩,hv⟩ := hr
    obtain ⟨ht,hl⟩ := bounds d hp
    refine ⟨d,D/d,hd,?_⟩
    dsimp only
    rw [BinaryNine.modulus,if_neg (by omega : (i+1)%2≠0),quadratic ht hl hh (by omega) (by omega)]
    push_cast
    exact hv
  · have hn : (if j%2=0 then 513 else 511) ∈ ([511,513]:List ℕ) := by split <;> decide
    obtain ⟨d,⟨hd,hp,hh⟩,hv⟩ := direct hk (.inl ⟨rfl,hn⟩)
    refine ⟨d,D/d,hd,?_⟩
    dsimp only
    rw [BinaryNine.modulus,if_pos (by omega : (i+1)%2=0),linear (bounds d hp).1 hh (by omega)]
    push_cast
    simpa only [coeff,ite_true,one_mul] using hv

private theorem step (x k u v : ℕ) (hk : 3≤k)
    (hs : x^2=32769+32768*2^(D*2^k*u)+512*2^(D*2^k*v)) :
    2 ∣ u ∧ 2 ∣ v := by
  by_contra hn
  obtain ⟨d,h,hd,ht⟩ := negative k (u%4) (v%4) hk (by omega) (by omega) (by omega)
  rw [hd] at hs
  let T := 2^(d*2^k)
  let q := BinaryNine.modulus T (u%4+1)
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one ht
  refine ⟨(x:ZMod q),?_⟩
  rw [← sq,← Nat.cast_pow,hs]
  unfold S
  push_cast
  rw [BinaryNine.reduce_power k d h _ u rfl (u%4+1),BinaryNine.reduce_power k d h _ v rfl (u%4+1)]
  push_cast
  rfl

theorem at_center (x b c : ℕ) (hb : Int.ModEq H b 15)
    (hc : Int.ModEq H c 9)
    (hsq : x^2=1+2^15+2^b+2^c) : b=15 ∧ c=9 := by
  unfold Int.ModEq H at hb hc
  let u := b/H
  let v := c/H
  have hb' : b=15+D*8*u := by unfold D u H; omega
  have hc' : c=9+D*8*v := by unfold D v H; omega
  have hs : x^2=32769+32768*2^(D*8*u)+512*2^(D*8*v) := by
    rw [hsq,hb',hc',pow_add,pow_add]
    norm_num
  have all (r : ℕ) : ∃ y z, u=2^r*y ∧ v=2^r*z := by
    induction r with
    | zero => exact ⟨u,v,by simp,by simp⟩
    | succ r ih =>
      obtain ⟨y,z,hu,hv⟩ := ih
      have hs' := hs
      have eq (w : ℕ) : D*8*(2^r*w)=D*2^(r+3)*w := by rw [pow_add]; ring
      rw [hu,hv,eq,eq] at hs'
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := step _ (r+3) _ _ (by omega) hs'
      exact ⟨a,b,by rw [hu,ha,pow_succ,mul_assoc],by rw [hv,hb,pow_succ,mul_assoc]⟩
  have zero (w : ℕ) (h : 2^w ∣ w) : w=0 := by
    by_contra hn
    exact (Nat.not_le_of_lt (Nat.lt_two_pow_self (n:=w))) (Nat.le_of_dvd (by omega) h)
  obtain ⟨y,_,hy,_⟩ := all u
  obtain ⟨_,z,_,hz⟩ := all v
  rw [zero u ⟨y,hy⟩,mul_zero,add_zero] at hb'
  rw [zero v ⟨z,hz⟩,mul_zero,add_zero] at hc'
  exact ⟨hb',hc'⟩

end Center15

theorem result : _root_.FourOnes.Reduction.BinaryTests := by
  exact ⟨Center15.at_center, BinaryNine.no_center, Center21.at_center, FourOnesDeparture.binary⟩

end BinaryLifting
