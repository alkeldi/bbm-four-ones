import Squares.Reductions
import Squares.QuadraticCharacters

/-!
# Three residue families modulo 5040

Sieve the exponents and rule out exceptional classes by quadratic characters.
The conclusion allows each of the three possible choices of the repeated pair.
-/

open FourOnes.Reduction (Family Families Expansion Large)
open FourOnes.Lifting (rep rep_mod lift_digit limit_eq jacobi_of_prime_casts)

namespace ResidueFamilies

/-! ## Jacobi symbols for the sieve -/

namespace OrbitSign
open QuadraticCharacters (toSign)

set_option maxHeartbeats 20000000

private theorem mod7682347481 : QuadraticCharacters.Valid 7682347481 [17, 37, 37, 330097] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> constructor <;> norm_num
def s7682347481 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 8) 17)) (Int.mul (toSign (Nat.mod (Nat.pow a 18) 37)) (Int.mul (toSign (Nat.mod (Nat.pow a 18) 37)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 40) 330097) 64) (Nat.pow a 18)) 330097) 64) (Nat.pow a 56)) 330097)) (1))))
theorem s7682347481_eq (a : ℕ) : s7682347481 a = jacobiSym a 7682347481 := by
  rw [← QuadraticCharacters.calc_eq mod7682347481]; rfl
private theorem mod2900576201 : QuadraticCharacters.Valid 2900576201 [29, 29, 41, 84121] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> constructor <;> norm_num
def s2900576201 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 14) 29)) (Int.mul (toSign (Nat.mod (Nat.pow a 14) 29)) (Int.mul (toSign (Nat.mod (Nat.pow a 20) 41)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 10) 84121) 64) (Nat.pow a 17)) 84121) 64) (Nat.pow a 12)) 84121)) (1))))
theorem s2900576201_eq (a : ℕ) : s2900576201 a = jacobiSym a 2900576201 := by
  rw [← QuadraticCharacters.calc_eq mod2900576201]; rfl
private theorem mod138494465 : QuadraticCharacters.Valid 138494465 [5, 27698893] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s138494465 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 2) 5)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 52) 27698893) 64) (Nat.pow a 53)) 27698893) 64) (Nat.pow a 13)) 27698893) 64) (Nat.pow a 38)) 27698893)) (1))
theorem s138494465_eq (a : ℕ) : s138494465 a = jacobiSym a 138494465 := by
  rw [← QuadraticCharacters.calc_eq mod138494465]; rfl
private theorem mod138460673 : QuadraticCharacters.Valid 138460673 [13, 10650821] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s138460673 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 6) 13)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 20) 10650821) 64) (Nat.pow a 20)) 10650821) 64) (Nat.pow a 9)) 10650821) 64) (Nat.pow a 34)) 10650821)) (1))
theorem s138460673_eq (a : ℕ) : s138460673 a = jacobiSym a 138460673 := by
  rw [← QuadraticCharacters.calc_eq mod138460673]; rfl
private theorem mod67125247 : QuadraticCharacters.Valid 67125247 [7, 7, 23, 59561] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> constructor <;> norm_num
def s67125247 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 3) 7)) (Int.mul (toSign (Nat.mod (Nat.pow a 3) 7)) (Int.mul (toSign (Nat.mod (Nat.pow a 11) 23)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 7) 59561) 64) (Nat.pow a 17)) 59561) 64) (Nat.pow a 20)) 59561)) (1))))
theorem s67125247_eq (a : ℕ) : s67125247 a = jacobiSym a 67125247 := by
  rw [← QuadraticCharacters.calc_eq mod67125247]; rfl
private theorem mod16801793 : QuadraticCharacters.Valid 16801793 [16801793] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s16801793 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 32) 16801793) 64) (Nat.pow a 3)) 16801793) 64) (Nat.pow a 0)) 16801793) 64) (Nat.pow a 0)) 16801793)) (1)
theorem s16801793_eq (a : ℕ) : s16801793 a = jacobiSym a 16801793 := by
  rw [← QuadraticCharacters.calc_eq mod16801793]; rfl
private theorem mod15388217 : QuadraticCharacters.Valid 15388217 [13, 1183709] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s15388217 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 6) 13)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 144) 1183709) 64) (Nat.pow a 31)) 1183709) 64) (Nat.pow a 46)) 1183709)) (1))
theorem s15388217_eq (a : ℕ) : s15388217 a = jacobiSym a 15388217 := by
  rw [← QuadraticCharacters.calc_eq mod15388217]; rfl
private theorem mod5611649 : QuadraticCharacters.Valid 5611649 [17, 330097] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s5611649 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 8) 17)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 40) 330097) 64) (Nat.pow a 18)) 330097) 64) (Nat.pow a 56)) 330097)) (1))
theorem s5611649_eq (a : ℕ) : s5611649 a = jacobiSym a 5611649 := by
  rw [← QuadraticCharacters.calc_eq mod5611649]; rfl
private theorem mod4198399 : QuadraticCharacters.Valid 4198399 [1399, 3001] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s4198399 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 10) 1399) 64) (Nat.pow a 59)) 1399)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 23) 3001) 64) (Nat.pow a 28)) 3001)) (1))
theorem s4198399_eq (a : ℕ) : s4198399 a = jacobiSym a 4198399 := by
  rw [← QuadraticCharacters.calc_eq mod4198399]; rfl
private theorem mod4190207 : QuadraticCharacters.Valid 4190207 [7, 71, 8431] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> constructor <;> norm_num
def s4190207 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 3) 7)) (Int.mul (toSign (Nat.mod (Nat.pow a 35) 71)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 65) 8431) 64) (Nat.pow a 55)) 8431)) (1)))
theorem s4190207_eq (a : ℕ) : s4190207 a = jacobiSym a 4190207 := by
  rw [← QuadraticCharacters.calc_eq mod4190207]; rfl
private theorem mod3448961 : QuadraticCharacters.Valid 3448961 [41, 84121] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl <;> constructor <;> norm_num
def s3448961 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 20) 41)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 10) 84121) 64) (Nat.pow a 17)) 84121) 64) (Nat.pow a 12)) 84121)) (1))
theorem s3448961_eq (a : ℕ) : s3448961 a = jacobiSym a 3448961 := by
  rw [← QuadraticCharacters.calc_eq mod3448961]; rfl
private theorem mod2369665 : QuadraticCharacters.Valid 2369665 [5, 37, 12809] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> constructor <;> norm_num
def s2369665 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.pow a 2) 5)) (Int.mul (toSign (Nat.mod (Nat.pow a 18) 37)) (Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 100) 12809) 64) (Nat.pow a 4)) 12809)) (1)))
theorem s2369665_eq (a : ℕ) : s2369665 a = jacobiSym a 2369665 := by
  rw [← QuadraticCharacters.calc_eq mod2369665]; rfl
private theorem mod2365313 : QuadraticCharacters.Valid 2365313 [2365313] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s2365313 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 4) 2365313) 64) (Nat.pow a 32)) 2365313) 64) (Nat.pow a 47)) 2365313) 64) (Nat.pow a 0)) 2365313)) (1)
theorem s2365313_eq (a : ℕ) : s2365313 a = jacobiSym a 2365313 := by
  rw [← QuadraticCharacters.calc_eq mod2365313]; rfl
private theorem mod1054721 : QuadraticCharacters.Valid 1054721 [1054721] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s1054721 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 128) 1054721) 64) (Nat.pow a 48)) 1054721) 64) (Nat.pow a 0)) 1054721)) (1)
theorem s1054721_eq (a : ℕ) : s1054721 a = jacobiSym a 1054721 := by
  rw [← QuadraticCharacters.calc_eq mod1054721]; rfl
private theorem mod1046527 : QuadraticCharacters.Valid 1046527 [1046527] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s1046527 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 127) 1046527) 64) (Nat.pow a 47)) 1046527) 64) (Nat.pow a 63)) 1046527)) (1)
theorem s1046527_eq (a : ℕ) : s1046527 a = jacobiSym a 1046527 := by
  rw [← QuadraticCharacters.calc_eq mod1046527]; rfl
private theorem mod263167 : QuadraticCharacters.Valid 263167 [263167] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s263167 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 32) 263167) 64) (Nat.pow a 7)) 263167) 64) (Nat.pow a 63)) 263167)) (1)
theorem s263167_eq (a : ℕ) : s263167 a = jacobiSym a 263167 := by
  rw [← QuadraticCharacters.calc_eq mod263167]; rfl
private theorem mod231241 : QuadraticCharacters.Valid 231241 [231241] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s231241 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 28) 231241) 64) (Nat.pow a 14)) 231241) 64) (Nat.pow a 36)) 231241)) (1)
theorem s231241_eq (a : ℕ) : s231241 a = jacobiSym a 231241 := by
  rw [← QuadraticCharacters.calc_eq mod231241]; rfl
private theorem mod16127 : QuadraticCharacters.Valid 16127 [16127] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s16127 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 125) 16127) 64) (Nat.pow a 63)) 16127)) (1)
theorem s16127_eq (a : ℕ) : s16127 a = jacobiSym a 16127 := by
  rw [← QuadraticCharacters.calc_eq mod16127]; rfl
private theorem mod4127 : QuadraticCharacters.Valid 4127 [4127] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s4127 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 32) 4127) 64) (Nat.pow a 15)) 4127)) (1)
theorem s4127_eq (a : ℕ) : s4127 a = jacobiSym a 4127 := by
  rw [← QuadraticCharacters.calc_eq mod4127]; rfl
private theorem mod3967 : QuadraticCharacters.Valid 3967 [3967] := by
  refine ⟨by decide,?_⟩
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl
  constructor <;> norm_num
def s3967 (a : Nat) : Int := Int.mul (toSign (Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow a 30) 3967) 64) (Nat.pow a 63)) 3967)) (1)
theorem s3967_eq (a : ℕ) : s3967 a = jacobiSym a 3967 := by
  rw [← QuadraticCharacters.calc_eq mod3967]; rfl

def fast (n a : ℕ) : ℤ :=
  if n == 7682347481 then s7682347481 a else
  if n == 2900576201 then s2900576201 a else
  if n == 138494465 then s138494465 a else
  if n == 138460673 then s138460673 a else
  if n == 67125247 then s67125247 a else
  if n == 16801793 then s16801793 a else
  if n == 15388217 then s15388217 a else
  if n == 5611649 then s5611649 a else
  if n == 4198399 then s4198399 a else
  if n == 4190207 then s4190207 a else
  if n == 3448961 then s3448961 a else
  if n == 2369665 then s2369665 a else
  if n == 2365313 then s2365313 a else
  if n == 1054721 then s1054721 a else
  if n == 1046527 then s1046527 a else
  if n == 263167 then s263167 a else
  if n == 231241 then s231241 a else
  if n == 16127 then s16127 a else
  if n == 4127 then s4127 a else
  if n == 3967 then s3967 a else
  jacobiSym a n

set_option maxHeartbeats 2000000 in
theorem fast_eq (n a : ℕ) : fast n a = jacobiSym a n := by
  unfold fast
  by_cases h7682347481 : (n == 7682347481) = true
  · rw [if_pos h7682347481]; rw [beq_iff_eq] at h7682347481; subst n; exact s7682347481_eq a
  rw [if_neg h7682347481]
  by_cases h2900576201 : (n == 2900576201) = true
  · rw [if_pos h2900576201]; rw [beq_iff_eq] at h2900576201; subst n; exact s2900576201_eq a
  rw [if_neg h2900576201]
  by_cases h138494465 : (n == 138494465) = true
  · rw [if_pos h138494465]; rw [beq_iff_eq] at h138494465; subst n; exact s138494465_eq a
  rw [if_neg h138494465]
  by_cases h138460673 : (n == 138460673) = true
  · rw [if_pos h138460673]; rw [beq_iff_eq] at h138460673; subst n; exact s138460673_eq a
  rw [if_neg h138460673]
  by_cases h67125247 : (n == 67125247) = true
  · rw [if_pos h67125247]; rw [beq_iff_eq] at h67125247; subst n; exact s67125247_eq a
  rw [if_neg h67125247]
  by_cases h16801793 : (n == 16801793) = true
  · rw [if_pos h16801793]; rw [beq_iff_eq] at h16801793; subst n; exact s16801793_eq a
  rw [if_neg h16801793]
  by_cases h15388217 : (n == 15388217) = true
  · rw [if_pos h15388217]; rw [beq_iff_eq] at h15388217; subst n; exact s15388217_eq a
  rw [if_neg h15388217]
  by_cases h5611649 : (n == 5611649) = true
  · rw [if_pos h5611649]; rw [beq_iff_eq] at h5611649; subst n; exact s5611649_eq a
  rw [if_neg h5611649]
  by_cases h4198399 : (n == 4198399) = true
  · rw [if_pos h4198399]; rw [beq_iff_eq] at h4198399; subst n; exact s4198399_eq a
  rw [if_neg h4198399]
  by_cases h4190207 : (n == 4190207) = true
  · rw [if_pos h4190207]; rw [beq_iff_eq] at h4190207; subst n; exact s4190207_eq a
  rw [if_neg h4190207]
  by_cases h3448961 : (n == 3448961) = true
  · rw [if_pos h3448961]; rw [beq_iff_eq] at h3448961; subst n; exact s3448961_eq a
  rw [if_neg h3448961]
  by_cases h2369665 : (n == 2369665) = true
  · rw [if_pos h2369665]; rw [beq_iff_eq] at h2369665; subst n; exact s2369665_eq a
  rw [if_neg h2369665]
  by_cases h2365313 : (n == 2365313) = true
  · rw [if_pos h2365313]; rw [beq_iff_eq] at h2365313; subst n; exact s2365313_eq a
  rw [if_neg h2365313]
  by_cases h1054721 : (n == 1054721) = true
  · rw [if_pos h1054721]; rw [beq_iff_eq] at h1054721; subst n; exact s1054721_eq a
  rw [if_neg h1054721]
  by_cases h1046527 : (n == 1046527) = true
  · rw [if_pos h1046527]; rw [beq_iff_eq] at h1046527; subst n; exact s1046527_eq a
  rw [if_neg h1046527]
  by_cases h263167 : (n == 263167) = true
  · rw [if_pos h263167]; rw [beq_iff_eq] at h263167; subst n; exact s263167_eq a
  rw [if_neg h263167]
  by_cases h231241 : (n == 231241) = true
  · rw [if_pos h231241]; rw [beq_iff_eq] at h231241; subst n; exact s231241_eq a
  rw [if_neg h231241]
  by_cases h16127 : (n == 16127) = true
  · rw [if_pos h16127]; rw [beq_iff_eq] at h16127; subst n; exact s16127_eq a
  rw [if_neg h16127]
  by_cases h4127 : (n == 4127) = true
  · rw [if_pos h4127]; rw [beq_iff_eq] at h4127; subst n; exact s4127_eq a
  rw [if_neg h4127]
  by_cases h3967 : (n == 3967) = true
  · rw [if_pos h3967]; rw [beq_iff_eq] at h3967; subst n; exact s3967_eq a
  rw [if_neg h3967]
end OrbitSign

/-! ## Character polynomials and their orbits -/

section
namespace FourOnes.Character
abbrev Poly := List ℤ

def eval (t : ℤ) : Poly → ℤ
  | [] => 0
  | a :: p => a + t * eval t p

def plus : Poly → Poly → Poly
  | [], q => q
  | a::p, [] => a::p
  | a::p, b::q => (a+b)::plus p q

def scale (c : ℤ) (p : Poly) : Poly := p.map (c*·)

def times : Poly → Poly → Poly
  | [], _ => []
  | a::p, q => plus (scale a q) (0::times p q)

def shift : ℕ → Poly → Poly
  | 0, p => p
  | n+1, p => 0::shift n p

def same (p q : Poly) : Bool := (plus p (scale (-1) q)).all (· == 0)

theorem plus_eval (t : ℤ) (p q : Poly) : eval t (plus p q) = eval t p + eval t q := by
  induction p generalizing q with
  | nil => simp [eval,plus]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q => rw [plus,eval,eval,eval,ih]; ring

theorem scale_eval (t c : ℤ) (p : Poly) : eval t (scale c p) = c * eval t p := by
  induction p with
  | nil => simp [scale,eval]
  | cons a p ih =>
    rw [show scale c (a::p) = c*a :: scale c p from rfl, eval,eval,ih]
    ring

theorem times_eval (t : ℤ) (p q : Poly) : eval t (times p q) = eval t p * eval t q := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih => rw [times, plus_eval, scale_eval, eval, eval, ih]; ring

theorem shift_eval (t : ℤ) (n : ℕ) (p : Poly) : eval t (shift n p) = t^n * eval t p := by
  induction n with
  | zero => simp [shift]
  | succ n ih => rw [shift, eval, ih, pow_succ]; ring

theorem same_eval {p q : Poly} (h : same p q) (t : ℤ) : eval t p = eval t q := by
  have hz : ∀ l : Poly, l.all (· == 0) → eval t l = 0 := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]
      rintro ⟨rfl,hl⟩
      rw [eval,ih hl,mul_zero,zero_add]
  have he := hz _ h
  rw [plus_eval,scale_eval] at he
  omega

theorem eval_congr {t z m : ℤ} (h : t ≡ z [ZMOD m]) (p : Poly) :
    eval t p ≡ eval z p [ZMOD m] := by
  induction p with
  | nil => rfl
  | cons a p ih => exact (h.mul ih).add_left a

theorem eval_const (t : ℤ) (p : Poly) : eval t p ≡ p.headD 0 [ZMOD t] := by
  cases p with
  | nil => rfl
  | cons a p =>
    apply Int.modEq_iff_dvd.mpr
    change t ∣ a - (a+t*eval t p)
    rw [show a - (a+t*eval t p) = t * -eval t p by ring]
    exact dvd_mul_right _ _

def positive (l : ℤ) : Poly → Bool
  | [] => false
  | [a] => decide (0 < a)
  | a::b::p => decide (-l < a) && positive l (b::p)

theorem positive_eval {t l : ℤ} {p : Poly} (hl : 0 < l) (ht : l ≤ t) (hp : positive l p) :
    0 < eval t p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    cases p with
    | nil => simpa [positive,eval] using hp
    | cons b p =>
      rw [positive, Bool.and_eq_true,decide_eq_true_eq] at hp
      have he : 1 ≤ eval t (b::p) := ih hp.2
      rw [eval]
      have := mul_le_mul_of_nonneg_left he (by omega : 0 ≤ t)
      omega

structure Den where
  p : Poly
  v : ℕ
  deriving Repr, DecidableEq

def Den.low (b : Den) := b.p.headD 0 / 2^b.v
def Den.r (b : Den) := (b.low % 8).toNat
def Den.oddAt (b : Den) (t : ℤ) := (eval t b.p / 2^b.v).toNat

def Den.check (b : Den) (K : ℕ) : Bool :=
  positive (2^K) b.p && decide (b.v+3 ≤ K) &&
    decide (b.p.headD 0 = 2^b.v * b.low) && decide (b.low % 2 = 1)

structure Den.Sound (b : Den) (t : ℤ) : Prop where
  eqn : eval t b.p = 2^b.v * (b.oddAt t : ℤ)
  odd : b.oddAt t % 2 = 1
  res : b.oddAt t % 8 = b.r

theorem Den.sound {b : Den} {K : ℕ} {t : ℤ}
    (h : b.check K) (ht : 2^K ≤ t) (hd : (2:ℤ)^K ∣ t) : b.Sound t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hv⟩,he⟩,ho⟩ := h
  have ht' := positive_eval (by positivity) ht hp
  have hd' : (2:ℤ)^b.v * 8 ∣ t :=
    dvd_trans (by rw [pow_add]; norm_num : (2:ℤ)^b.v * 8 ∣ 2^(b.v+3))
      (dvd_trans (pow_dvd_pow _ hv) hd)
  have hm := (eval_const t b.p).of_dvd hd'
  rw [he] at hm
  have hdiv : (2:ℤ)^b.v ∣ eval t b.p := by
    have h := Int.modEq_iff_dvd.mp hm
    exact (dvd_sub_right (dvd_mul_right ((2:ℤ)^b.v) b.low)).mp
      (dvd_trans (dvd_mul_right _ _) h)
  have eqn : eval t b.p = 2^b.v * (b.oddAt t : ℤ) := by
    rw [oddAt,Int.toNat_of_nonneg (Int.ediv_nonneg ht'.le (by positivity))]
    exact (Int.mul_ediv_cancel' hdiv).symm
  rw [eqn] at hm
  have hr := Int.ModEq.mul_left_cancel' (by positivity : (2:ℤ)^b.v ≠ 0) hm
  unfold Int.ModEq at hr
  exact ⟨eqn,by omega,by unfold r; omega⟩

end FourOnes.Character
end

section
namespace FourOnes.Character

def twoSign (r : ℕ) : ℤ := if r = 1 ∨ r = 7 then 1 else -1
def minusSign (r : ℕ) : ℤ := if r % 4 = 1 then 1 else -1
def swapSign (a b : ℕ) : ℤ := if a % 4 = 3 ∧ b % 4 = 3 then -1 else 1
def flipSign (a α b β : ℕ) : ℤ := twoSign b ^ α * swapSign a b * twoSign a ^ β

theorem sign_sq (r n : ℕ) : twoSign r ^ n * twoSign r ^ n = 1 := by
  rw [← mul_pow, show twoSign r * twoSign r = 1 by unfold twoSign; split <;> norm_num,
    one_pow]

theorem two_symbol {m : ℕ} (hm : m%2=1) :
    jacobiSym 2 m = twoSign (m%8) := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hm),ZMod.χ₈_nat_eq_if_mod_eight,
      if_neg (by omega : m%2 ≠ 0)]
  rfl

theorem reciprocal {m n : ℕ} (hm : m%2=1) (hn : n%2=1) (α β : ℕ) :
    jacobiSym (2^α * (m:ℤ)) n = flipSign (m%8) α (n%8) β * jacobiSym (2^β * (n:ℤ)) m := by
  have hj : jacobiSym (↑m) n = swapSign (m%8) (n%8) * jacobiSym (↑n) m := by
    rw [← jacobiSym.quadratic_reciprocity_if hm hn,swapSign,
      Nat.mod_mod_of_dvd m (by decide : 4 ∣ 8),Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8)]
    split <;> ring
  rw [jacobiSym.mul_left,jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.pow_left,
    two_symbol hn,two_symbol hm,hj,flipSign]
  conv => rhs; rw [mul_assoc _ (twoSign _ ^ _), ← mul_assoc (twoSign _ ^ _) (twoSign _ ^ _),
    sign_sq,one_mul]
  ring

theorem Den.flip {a b : Den} {t : ℤ} (ha : a.Sound t) (hb : b.Sound t) :
    jacobiSym (eval t a.p) (b.oddAt t) =
      flipSign a.r a.v b.r b.v * jacobiSym (eval t b.p) (a.oddAt t) := by
  rw [ha.eqn,hb.eqn,reciprocal ha.odd hb.odd,ha.res,hb.res]

structure Factor where
  neg : Bool
  g : ℕ
  v : ℕ
  j : ℕ
  deriving Repr, DecidableEq

def Factor.val (f : Factor) : ℤ := if f.neg then -(2^f.v * (f.g:ℤ)) else 2^f.v * f.g

def Factor.mul (f : Factor) (p : Poly) := shift f.j (scale f.val p)

def Factor.sign (f : Factor) (b : Den) : ℤ :=
  (if f.neg then minusSign b.r else 1) * flipSign (f.g%8) f.v b.r b.v

def Factor.sym (f : Factor) (b : Den) (z : ℤ) : ℤ :=
  f.sign b * jacobiSym (eval z b.p) f.g

theorem Factor.val_symbol {f : Factor} {t : ℤ} {b : Den} (hg : f.g%2 = 1)
    (hb : b.Sound t) : jacobiSym f.val (b.oddAt t) = f.sym b t := by
  rw [sym,sign,hb.eqn,←hb.res,val]
  split
  · rw [jacobiSym.neg _ (Nat.odd_iff.mpr hb.odd),ZMod.χ₄_nat_eq_if_mod_four,
      if_neg (by have := hb.odd; omega : b.oddAt t % 2 ≠ 0),
      reciprocal hg hb.odd,minusSign,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
    ring
  · rw [reciprocal hg hb.odd,one_mul]

theorem Factor.symbol {f : Factor} {t : ℤ} {b : Den} (hg : f.g%2 = 1)
    (hb : b.Sound t) (ht : ∃ j : ℕ, t = 4^j) (p : Poly) :
    jacobiSym (eval t (f.mul p)) (b.oddAt t) =
      f.sym b t * jacobiSym (eval t p) (b.oddAt t) := by
  have h4 : jacobiSym t (b.oddAt t) = 1 := by
    obtain ⟨j,hj⟩ := ht
    rw [hj,jacobiSym.pow_left,jacobiSym.at_four (Nat.odd_iff.mpr (by rw [← hj]; exact hb.odd)),one_pow]
  rw [mul, shift_eval, scale_eval, jacobiSym.mul_left,jacobiSym.pow_left,
      h4,one_pow,one_mul,jacobiSym.mul_left,f.val_symbol hg hb]

theorem remainder {a : Den} {t : ℤ} (ha : a.Sound t)
    {h : ℤ} {b q r : Poly} (he : same (scale (h^2) b) (plus (times q a.p) r))
    (hr : jacobiSym (eval t r) (a.oddAt t) ≠ 0) :
    jacobiSym (eval t b) (a.oddAt t) = jacobiSym (eval t r) (a.oddAt t) := by
  have he' := same_eval he t
  rw [scale_eval,plus_eval,times_eval,ha.eqn] at he'
  have hs : jacobiSym (eval t r) (a.oddAt t) =
      jacobiSym h (a.oddAt t) ^ 2 * jacobiSym (eval t b) (a.oddAt t) := by
    rw [←jacobiSym.pow_left,←jacobiSym.mul_left,he']
    apply jacobiSym.mod_left'
    apply Int.modEq_iff_dvd.mpr
    rw [add_sub_cancel_right]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  rw [hs] at hr ⊢
  rcases jacobiSym.trichotomy h (a.oddAt t) with hz|hz|hz <;> simp [hz] at hr ⊢

end FourOnes.Character
end

section
namespace FourOnes.Character

inductive Plan where
  | stop (f : Factor)
  | step (f : Factor) (a : Den) (h : ℤ) (q : Poly) (next : Plan)
  deriving Repr

def Plan.num : Plan → Poly
  | .stop f => f.mul [1]
  | .step f a _ _ _ => f.mul a.p

def Factor.check (f : Factor) (L : ℕ) : Bool :=
  decide (f.g%2=1) && decide (f.g ∣ L^64)

def Plan.check (K L : ℕ) (b : Den) : Plan → Bool
  | .stop f => f.check L
  | .step f a h q next =>
    f.check L && a.check K && same (scale (h^2) b.p) (plus (times q a.p) next.num) &&
      Plan.check K L a next

def Plan.sym (b : Den) (z : ℤ) : Plan → ℤ
  | .stop f => f.sym b z
  | .step f a _ _ next => f.sym b z * (flipSign a.r a.v b.r b.v * Plan.sym a z next)

theorem Factor.congr {f : Factor} {L : ℕ} (hf : f.check L) (b : Den)
    {t z : ℤ} (ht : t ≡ z [ZMOD (L:ℤ)]) : f.sym b t = f.sym b z := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hf
  rw [sym,sym]
  congr 1
  apply jacobi_of_prime_casts (by omega : 0 < f.g)
  intro p hp hd
  have hpl := hp.dvd_of_dvd_pow (dvd_trans hd hf.2)
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mpr
  exact eval_congr (ht.of_dvd (by exact_mod_cast hpl : (p:ℤ) ∣ L)) _

theorem Plan.congr {K L : ℕ} {t z : ℤ} (ht : t ≡ z [ZMOD (L:ℤ)])
    {b : Den} {p : Plan} (hp : p.check K L b) : p.sym b t = p.sym b z := by
  induction p generalizing b with
  | stop f => exact Factor.congr hp b ht
  | step f a h q next ih =>
    simp only [check,Bool.and_eq_true] at hp
    rw [sym,sym,Factor.congr hp.1.1.1 b ht,ih hp.2]

theorem Plan.sound {K L : ℕ} {t : ℤ} (ht : 2^K ≤ t) (hd : (2:ℤ)^K ∣ t)
    (h4 : ∃ j : ℕ, t = 4^j) {b : Den} (hb : b.Sound t)
    {p : Plan} (hp : p.check K L b) (hne : p.sym b t ≠ 0) :
    jacobiSym (eval t p.num) (b.oddAt t) = p.sym b t := by
  induction p generalizing b with
  | stop f =>
    simp only [check,Factor.check,Bool.and_eq_true,decide_eq_true_eq] at hp
    rw [num,Factor.symbol hp.1 hb h4,eval,eval,mul_zero,add_zero,jacobiSym.one_left,mul_one,sym]
  | step f a h q next ih =>
    simp only [check,Bool.and_eq_true] at hp
    obtain ⟨⟨⟨hf,ha⟩,he⟩,hn⟩ := hp
    have ha' := Den.sound ha ht hd
    rw [sym] at hne
    have hnz := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
    have hj := ih ha' hn hnz
    have hr := remainder ha' he (by rw [hj]; exact hnz)
    simp only [Factor.check,Bool.and_eq_true,decide_eq_true_eq] at hf
    rw [num,Factor.symbol hf.1 hb h4,Den.flip ha' hb,hr,hj,sym]

theorem Plan.result {K L : ℕ} {t z : ℤ} (ht : 2^K ≤ t) (hd : (2:ℤ)^K ∣ t)
    (h4 : ∃ j : ℕ, t = 4^j) (hz : t ≡ z [ZMOD (L:ℤ)])
    {b : Den} (hb : b.check K) {p : Plan} (hp : p.check K L b)
    (hne : p.sym b z ≠ 0) :
    jacobiSym (eval t p.num) (b.oddAt t) = p.sym b z := by
  rw [←Plan.congr hz hp] at hne ⊢
  exact Plan.sound ht hd h4 (Den.sound hb ht hd) hp hne

end FourOnes.Character
end

section
namespace WalkFast

def power (n z v : Nat) : Nat :=
  if v = 0 then 1%n else if v = 1 then z%n else
    let y := power n z (v/2)
    if v%2=0 then y*y%n else (y*y%n)*z%n
termination_by v
decreasing_by all_goals omega

end WalkFast
end

section
namespace WalkFast

theorem power_spec (n z v : ℕ) : (power n z v : ZMod n) = (z:ZMod n)^v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rw [power]
    split
    · rename_i e; simp [e]
    split
    · rename_i e; simp [e]
    split
    · simp only [ZMod.natCast_mod,Nat.cast_mul, ih (v/2) (by omega)]
      rw [←pow_add,show v/2+v/2=v by omega]
    · simp only [ZMod.natCast_mod,Nat.cast_mul, ih (v/2) (by omega)]
      rw [←pow_add,←pow_succ,show v/2+v/2+1=v by omega]

structure Entry where
  A : ℤ
  D : ℤ
  v : ℕ
  g : ℤ
  u : ℤ
  e : ℕ
  h : ℕ

end WalkFast
end

section
namespace FourOnes.Character

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ
  D : ℕ
  k₀ : ℕ
  fixed : Bool
  deriving Repr, DecidableEq

def Row.r (s : Row) := min 0 (min s.a (min s.b s.c))

structure Vec where
  i : ℕ
  j : ℕ
  l : ℕ
  deriving Repr, DecidableEq

def Vec.red (e : Vec) (h : ℕ) : Vec := ⟨e.i%(2*h),e.j%(2*h),e.l%(2*h)⟩

def residue (h w : ℕ) (m : ℤ) : Poly := shift (w%h) [m * (-1)^(w/h)]

def num (s : Row) (e : Vec) (h d : ℕ) : Poly :=
  plus (plus (plus [2^(-s.r).toNat]
    (residue h (s.D/d*e.i) (2^(s.a-s.r).toNat)))
    (residue h (s.D/d*e.j) (2^(s.b-s.r).toNat)))
    (residue h (s.D/d*e.l) (2^(s.c-s.r).toNat))

def den (h : ℕ) : Den := ⟨plus [1] (shift h [1]),0⟩

def Row.Sound (s : Row) : Prop :=
  ∀ k ≥ s.k₀, ∀ e : Vec, (s.fixed → e.i = 0) →
    (e.i%2=1 ∨ e.j%2=1 ∨ e.l%2=1) →
    ∃ h d : ℕ, h ∣ 4 ∧ 0 < d ∧ d ∣ s.D ∧
      jacobiSym (eval ((2:ℤ)^(d*2^k)) (num s (e.red h) h d)) ((2^(d*2^k))^h+1) = -1

theorem eval_den (h t : ℕ) : eval t (den h).p = (↑(t^h+1:ℕ) : ℤ) := by
  simp [den,plus_eval,shift_eval,eval,add_comm]

theorem oddAt_den (h t : ℕ) : (den h).oddAt t = t^h+1 := by
  rw [Den.oddAt, eval_den]
  rw [show (den h).v=0 from rfl,pow_zero,Int.ediv_one,Int.toNat_natCast]

structure Trial where
  d : ℕ
  K : ℕ
  p : Plan
  deriving Repr

def Trial.ok (s : Row) (e : Vec) (h L : ℕ) (t : Trial) :=
  decide (0 < t.d) && decide (t.d ∣ s.D) && (den h).check t.K &&
    same (num s e h t.d) t.p.num && t.p.check t.K L (den h)

def Trial.hit (h L z k : ℕ) (t : Trial) :=
  decide (t.K ≤ t.d * 2^k) &&
    decide (t.p.sym (den h) (WalkFast.power L z t.d) = -1)

def state (L k : ℕ) := 2^(2^k)%L

theorem state_step (L k : ℕ) :
    state L (k+1) = state L k * state L k % L := by
  unfold state
  rw [pow_succ, pow_mul, sq,Nat.mod_mul_mod,Nat.mul_mod_mod]

theorem eval_residue (T h d e : ℕ) (m : ℤ) :
    (eval T (residue h (d*(e%(2*h))) m) : ZMod (T^h+1)) =
      (m : ZMod (T^h+1)) * (T : ZMod (T^h+1))^(d*e) := by
  have hminus : (T : ZMod (T^h+1))^h = -1 := by
    have hq := ZMod.natCast_self (T^h+1)
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one] at hq
    exact eq_neg_of_add_eq_zero_left hq
  have hp : ((T : ZMod (T^h+1))^d)^(2*h) = 1 := by
    rw [←pow_mul,Nat.mul_comm d _,pow_mul,Nat.mul_comm 2 h,pow_mul,hminus]
    simp
  rw [pow_mul _ d e,pow_eq_pow_mod e hp,←pow_mul]
  generalize d*(e%(2*h))=w
  rw [residue,shift_eval,eval,eval,mul_zero,add_zero]
  push_cast
  rw [← hminus,←pow_mul]
  rw [mul_left_comm,←pow_add,Nat.mod_add_div]

theorem eval_num (s : Row) (e : Vec) (h d T : ℕ) :
    (eval T (num s (e.red h) h d) : ZMod (T^h+1)) =
      2^(-s.r).toNat + 2^(s.a-s.r).toNat * (T : ZMod (T^h+1))^(s.D/d*e.i) +
      2^(s.b-s.r).toNat * (T : ZMod (T^h+1))^(s.D/d*e.j) +
      2^(s.c-s.r).toNat * (T : ZMod (T^h+1))^(s.D/d*e.l) := by
  simp only [num,Vec.red,plus_eval,Int.cast_add,eval_residue]
  rw [eval,eval,mul_zero,add_zero]
  push_cast
  rfl

end FourOnes.Character
end

section
namespace FourOnes.Character

theorem Trial.sound {s : Row} {e : Vec} {h L z k K : ℕ} {t : Trial}
    (ht : t.ok s e h L) (hh : t.hit h L z k)
    (hk : 1 ≤ K) (hk' : k ≤ K) (hz : state L K = z) :
    0 < t.d ∧ t.d ∣ s.D ∧
    jacobiSym (eval ((2:ℤ)^(t.d*2^K)) (num s e h t.d)) ((2^(t.d*2^K))^h+1) = -1 := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq] at ht
  simp only [hit,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨⟨hd,hd'⟩,hb⟩,he⟩,hp⟩ := ht
  obtain ⟨hk₁,hs⟩ := hh
  have hK := hk₁.trans (Nat.mul_le_mul_left t.d (Nat.pow_le_pow_right (by decide) hk'))
  have h4 : ∃ j : ℕ, (2:ℤ)^(t.d*2^K) = 4^j := by
    obtain ⟨j,hj⟩ := dvd_mul_of_dvd_right (dvd_pow_self (2:ℕ) (by omega : K ≠ 0)) t.d
    exact ⟨j,by rw [hj,pow_mul]; norm_num⟩
  have hcon : (2:ℤ)^(t.d*2^K) ≡ (WalkFast.power L z t.d : ℤ) [ZMOD L] := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    rw [Int.cast_pow,Int.cast_ofNat, Int.cast_natCast, WalkFast.power_spec,
      Nat.mul_comm t.d,pow_mul,← hz,state,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat]
  have hr := Plan.result (pow_le_pow_right₀ (by norm_num) hK) (pow_dvd_pow _ hK) h4
    hcon hb hp (by rw [hs]; decide)
  rw [hs, show (2:ℤ)^(t.d*2^K) = ((2^(t.d*2^K):ℕ):ℤ) by push_cast; rfl,
      oddAt_den] at hr
  refine ⟨hd,hd',?_⟩
  rw [same_eval he, show (2:ℤ)^(t.d*2^K) = ((2^(t.d*2^K):ℕ):ℤ) by push_cast; rfl]
  exact hr

def sweep (h L : ℕ) (ts : List Trial) (stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, z => z == stop
  | n+1, k, z =>
      if ts.any (Trial.hit h L z (min 6 k)) then sweep h L ts stop n (k+1) (z*z%L) else false

theorem sweep_sound {h L k n stop : ℕ} {ts : List Trial}
    (hs : sweep h L ts stop n k (state L k)) :
    state L (k+n) = stop ∧ ∀ i, k ≤ i → i < k+n →
      ∃ t ∈ ts, t.hit h L (state L i) (min 6 i) := by
  induction n generalizing k with
  | zero => exact ⟨beq_iff_eq.mp hs,by intro i hi hi'; omega⟩
  | succ n ih =>
    rw [sweep] at hs
    split at hs
    · rename_i hhit
      rw [← state_step] at hs
      obtain ⟨he,hp⟩ := ih hs
      rw [show k+n.succ=k+1+n by omega]
      refine ⟨he,?_⟩
      intro i hi hi'
      rcases hi.eq_or_lt with rfl | hl
      · exact List.any_eq_true.mp hhit
      · exact hp i hl hi'
    · contradiction

theorem repeat_sound {L a b k : ℕ} (ha : a < b) (hr : state L a = state L b)
    (hk : a ≤ k) :
    ∃ i, a ≤ i ∧ i < b ∧ i ≤ k ∧ state L k = state L i := by
  have hs (n : ℕ) : state L (b+n) = state L (a+n) := by
    induction n with
    | zero => exact hr.symm
    | succ n ih => rw [←Nat.add_assoc,←Nat.add_assoc,state_step,state_step,ih]
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < b
    · exact ⟨k,hk,h,le_rfl,rfl⟩
    obtain ⟨i,hi,hi',hik,he⟩ := ih (a+(k-b)) (by omega) (by omega)
    refine ⟨i,hi,hi',by omega,?_⟩
    exact (show state L k = state L (b+(k-b)) by rw [Nat.add_sub_of_le (by omega : b ≤ k)]).trans
      ((hs (k-b)).trans he)

structure Leaf where
  e : Vec
  h : ℕ
  L : ℕ
  offset : ℕ
  length : ℕ
  ts : List Trial
  deriving Repr

def Leaf.check (s : Row) (f : Leaf) : Bool :=
  decide (f.h ∣ 4) && decide (f.offset < f.length) &&
    f.ts.all (Trial.ok s f.e f.h f.L) &&
    sweep f.h f.L f.ts (state f.L (s.k₀+f.offset)) f.length s.k₀ (state f.L s.k₀)

theorem Leaf.sound {s : Row} {f : Leaf} (h : f.check s) (h₀ : 1 ≤ s.k₀)
    {k : ℕ} (hk : s.k₀ ≤ k) :
    f.h ∣ 4 ∧ ∃ d : ℕ, 0 < d ∧ d ∣ s.D ∧
      jacobiSym (eval ((2:ℤ)^(d*2^k)) (num s f.e f.h d)) ((2^(d*2^k))^f.h+1) = -1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hh,ho⟩,ht⟩,hs⟩ := h
  obtain ⟨hr,hit⟩ := sweep_sound hs
  have he : ∃ i, s.k₀ ≤ i ∧ i < s.k₀ + f.length ∧ i ≤ k ∧ state f.L k = state f.L i := by
    by_cases h : k < s.k₀+f.length
    · exact ⟨k,hk,h,le_rfl,rfl⟩
    obtain ⟨i,hi,hi',hik,he⟩ := repeat_sound (by omega) hr.symm (by omega : s.k₀+f.offset ≤ k)
    exact ⟨i,by omega,hi',hik,he⟩
  obtain ⟨i,hi,hi',hik,he⟩ := he
  obtain ⟨t,hmem,ht'⟩ := hit i hi hi'
  exact ⟨hh,t.d,Trial.sound (ht t hmem) ht' (h₀.trans hk) ((min_le_right _ _).trans hik) he⟩

def covered (fs : List Leaf) (e : Vec) :=
  fs.any fun f => decide (e.red f.h = f.e)

def Row.check (s : Row) (fs : List Leaf) : Bool :=
  decide (1 ≤ s.k₀) && fs.all (Leaf.check s) &&
    (List.range 8).all fun i => (List.range 8).all fun j => (List.range 8).all fun l =>
      !(decide ((s.fixed → i=0) ∧ (i%2=1 ∨ j%2=1 ∨ l%2=1))) || covered fs ⟨i,j,l⟩

theorem Row.sound {s : Row} {fs : List Leaf} (h : s.check fs) : s.Sound := by
  intro k hk e hf he
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  obtain ⟨⟨h₀,hfs⟩,hr⟩ := h
  have h' := hr (e.i%8) (by omega) (e.j%8) (by omega) (e.l%8) (by omega)
  have htest : (s.fixed → e.i%8=0) ∧ (e.i%8%2=1 ∨ e.j%8%2=1 ∨ e.l%8%2=1) := by
    exact ⟨by intro hs; rw [hf hs],by omega⟩
  rw [decide_eq_true htest] at h'
  obtain ⟨f,hm,hf⟩ := List.any_eq_true.mp (show covered fs (e.red 4) from h')
  obtain ⟨hd,d,hd',hdD,hj⟩ := Leaf.sound (hfs f hm) h₀ hk
  have hh : 2*f.h ∣ 8 := Nat.mul_dvd_mul_left 2 hd
  have heq : e.red f.h = f.e := by
    have hv := of_decide_eq_true hf
    simpa only [Vec.red, show 2*4=8 by decide, Nat.mod_mod_of_dvd _ hh] using hv
  exact ⟨f.h,d,hd,hd',hdD,heq.symm ▸ hj⟩

end FourOnes.Character
end

/-! ## Test plans for the exceptional triples -/

section
namespace FourOnes.Character
set_option maxHeartbeats 5000000

def trials (K : ℕ) (p : Plan) (ds : List ℕ) : List Trial := ds.map (fun d => ⟨d,K,p⟩)

/- Trial plans shared across the character tables. -/
private def plan10 := trials 3 (.stop ⟨true,31,0,0⟩)
private def plan13 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[64, 161],6⟩ 161 [-64, 161] (.stop ⟨false,30017,0,0⟩))
private def plan14 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[-64, 161],6⟩ 161 [64, 161] (.stop ⟨false,30017,0,0⟩))
private def plan15 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[-64, 97],6⟩ 97 [64, 97] (.stop ⟨false,13505,0,0⟩))
private def plan16 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[64, 97],6⟩ 97 [-64, 97] (.stop ⟨false,13505,0,0⟩))
private def plan17 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[-64, 159],6⟩ 159 [64, 159] (.stop ⟨false,29377,0,0⟩))
private def plan18 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[64, 159],6⟩ 159 [-64, 159] (.stop ⟨false,29377,0,0⟩))
private def plan19 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[64, 95],6⟩ 95 [-64, 95] (.stop ⟨false,13121,0,0⟩))
private def plan20 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[-64, 95],6⟩ 95 [64, 95] (.stop ⟨false,13121,0,0⟩))
private def plan23 := trials 7 (.step ⟨true,1,1,0⟩ ⟨[-17, 32],0⟩ 32 [17, 32] (.stop ⟨false,1313,0,0⟩))
private def plan24 := trials 7 (.step ⟨false,1,1,0⟩ ⟨[17, 32],0⟩ 32 [-17, 32] (.stop ⟨false,1313,0,0⟩))
private def plan25 := trials 8 (.step ⟨true,1,0,0⟩ ⟨[-33, 65],0⟩ 65 [33, 65] (.stop ⟨false,2657,1,0⟩))
private def plan26 := trials 8 (.step ⟨false,1,0,0⟩ ⟨[33, 65],0⟩ 65 [-33, 65] (.stop ⟨false,2657,1,0⟩))
private def plan27 := trials 3 (.step ⟨false,1,5,0⟩ ⟨[1, 2],0⟩ 2 [-1, 2] (.stop ⟨false,5,0,0⟩))
private def plan28 := trials 6 (.step ⟨false,3,0,0⟩ ⟨[11, 21],0⟩ 21 [-11, 21] (.stop ⟨false,281,1,0⟩))
private def plan29 := trials 6 (.step ⟨true,3,0,0⟩ ⟨[-11, 21],0⟩ 21 [11, 21] (.stop ⟨false,281,1,0⟩))
private def plan30 := trials 7 (.step ⟨true,1,1,0⟩ ⟨[-16, 33],4⟩ 33 [16, 33] (.stop ⟨false,1345,0,0⟩))
private def plan31 := trials 7 (.step ⟨false,1,1,0⟩ ⟨[16, 33],4⟩ 33 [-16, 33] (.stop ⟨false,1345,0,0⟩))
private def plan32 := trials 8 (.step ⟨false,1,0,0⟩ ⟨[31, 65],0⟩ 65 [-31, 65] (.stop ⟨false,2593,1,0⟩))
private def plan33 := trials 8 (.step ⟨true,1,0,0⟩ ⟨[-31, 65],0⟩ 65 [31, 65] (.stop ⟨false,2593,1,0⟩))
private def plan34 := trials 7 (.step ⟨true,1,1,0⟩ ⟨[-15, 32],0⟩ 32 [15, 32] (.stop ⟨false,1249,0,0⟩))
private def plan35 := trials 7 (.step ⟨false,1,1,0⟩ ⟨[15, 32],0⟩ 32 [-15, 32] (.stop ⟨false,1249,0,0⟩))
private def plan36 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[31, 63],0⟩ 63 [-31, 63] (.stop ⟨false,2465,1,0⟩))
private def plan37 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-31, 63],0⟩ 63 [31, 63] (.stop ⟨false,2465,1,0⟩))
private def plan38 := trials 7 (.step ⟨true,1,1,0⟩ ⟨[-16, 31],4⟩ 31 [16, 31] (.stop ⟨false,1217,0,0⟩))
private def plan39 := trials 7 (.step ⟨false,1,1,0⟩ ⟨[16, 31],4⟩ 31 [-16, 31] (.stop ⟨false,1217,0,0⟩))
private def plan40 := trials 3 (.stop ⟨false,33,0,0⟩)
private def plan42 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-17, 32],0⟩ 32 [17, 32] (.stop ⟨false,1313,0,0⟩))
private def plan43 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[17, 32],0⟩ 32 [-17, 32] (.stop ⟨false,1313,0,0⟩))
private def plan44 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[1, 32],0⟩ 32 [-1, 32] (.stop ⟨false,1025,0,0⟩))
private def plan45 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-1, 32],0⟩ 32 [1, 32] (.stop ⟨false,1025,0,0⟩))
private def plan46 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-33, 16],0⟩ 16 [33, 16] (.stop ⟨false,1345,0,0⟩))
private def plan47 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[33, 16],0⟩ 16 [-33, 16] (.stop ⟨false,1345,0,0⟩))
private def plan48 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[31, 16],0⟩ 16 [-31, 16] (.stop ⟨false,1217,0,0⟩))
private def plan49 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[-31, 16],0⟩ 16 [31, 16] (.stop ⟨false,1217,0,0⟩))
private def plan50 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[-15, 32],0⟩ 32 [15, 32] (.stop ⟨false,1249,0,0⟩))
private def plan51 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[15, 32],0⟩ 32 [-15, 32] (.stop ⟨false,1249,0,0⟩))
private def plan63 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[161, 8],0⟩ 8 [-161, 8] (.stop ⟨false,25985,0,0⟩))
private def plan64 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[-161, 8],0⟩ 8 [161, 8] (.stop ⟨false,25985,0,0⟩))
private def plan65 := trials 8 (.step ⟨false,1,0,0⟩ ⟨[-95, 8],0⟩ 8 [95, 8] (.stop ⟨false,9089,0,0⟩))
private def plan66 := trials 8 (.step ⟨true,1,0,0⟩ ⟨[95, 8],0⟩ 8 [-95, 8] (.stop ⟨false,9089,0,0⟩))
private def plan67 := trials 8 (.step ⟨false,1,0,0⟩ ⟨[97, 8],0⟩ 8 [-97, 8] (.stop ⟨false,9473,0,0⟩))
private def plan68 := trials 8 (.step ⟨true,1,0,0⟩ ⟨[-97, 8],0⟩ 8 [97, 8] (.stop ⟨false,9473,0,0⟩))
private def plan69 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[159, 8],0⟩ 8 [-159, 8] (.stop ⟨false,25345,0,0⟩))
private def plan70 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[-159, 8],0⟩ 8 [159, 8] (.stop ⟨false,25345,0,0⟩))
private def plan73 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[161, 64],0⟩ 64 [-161, 64] (.stop ⟨false,30017,0,0⟩))
private def plan74 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[-161, 64],0⟩ 64 [161, 64] (.stop ⟨false,30017,0,0⟩))
private def plan75 := trials 8 (.step ⟨false,1,0,0⟩ ⟨[-95, 64],0⟩ 64 [95, 64] (.stop ⟨false,13121,0,0⟩))
private def plan76 := trials 8 (.step ⟨true,1,0,0⟩ ⟨[95, 64],0⟩ 64 [-95, 64] (.stop ⟨false,13121,0,0⟩))
private def plan77 := trials 8 (.step ⟨false,1,0,0⟩ ⟨[97, 64],0⟩ 64 [-97, 64] (.stop ⟨false,13505,0,0⟩))
private def plan78 := trials 8 (.step ⟨true,1,0,0⟩ ⟨[-97, 64],0⟩ 64 [97, 64] (.stop ⟨false,13505,0,0⟩))
private def plan79 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[159, 64],0⟩ 64 [-159, 64] (.stop ⟨false,29377,0,0⟩))
private def plan80 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[-159, 64],0⟩ 64 [159, 64] (.stop ⟨false,29377,0,0⟩))
private def plan98 := trials 6 (.step ⟨false,1,1,0⟩ ⟨[17, 1],0⟩ 1 [-17, 1] (.stop ⟨false,145,1,0⟩))
private def plan99 := trials 6 (.step ⟨true,1,1,0⟩ ⟨[-17, 1],0⟩ 1 [17, 1] (.stop ⟨false,145,1,0⟩))
private def plan100 := trials 6 (.step ⟨false,1,1,0⟩ ⟨[1, 17],0⟩ 17 [-1, 17] (.stop ⟨false,145,1,0⟩))
private def plan101 := trials 6 (.step ⟨true,1,1,0⟩ ⟨[-1, 17],0⟩ 17 [1, 17] (.stop ⟨false,145,1,0⟩))
private def plan102 := trials 5 (.step ⟨false,1,1,0⟩ ⟨[-15, 1],0⟩ 1 [15, 1] (.stop ⟨false,113,1,0⟩))
private def plan103 := trials 5 (.step ⟨true,1,1,0⟩ ⟨[15, 1],0⟩ 1 [-15, 1] (.stop ⟨false,113,1,0⟩))
private def plan104 := trials 5 (.step ⟨false,1,1,0⟩ ⟨[1, 15],0⟩ 15 [-1, 15] (.stop ⟨false,113,1,0⟩))
private def plan105 := trials 5 (.step ⟨true,1,1,0⟩ ⟨[-1, 15],0⟩ 15 [1, 15] (.stop ⟨false,113,1,0⟩))
private def plan106 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-35, 1],0⟩ 1 [35, 1] (.stop ⟨false,613,1,0⟩))
private def plan107 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[35, 1],0⟩ 1 [-35, 1] (.stop ⟨false,613,1,0⟩))
private def plan108 := trials 5 (.step ⟨false,3,0,0⟩ ⟨[1, 11],0⟩ 11 [-1, 11] (.stop ⟨false,61,1,0⟩))
private def plan109 := trials 5 (.step ⟨true,3,0,0⟩ ⟨[-1, 11],0⟩ 11 [1, 11] (.stop ⟨false,61,1,0⟩))
private def plan110 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[-29, 1],0⟩ 1 [29, 1] (.stop ⟨false,421,1,0⟩))
private def plan111 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[29, 1],0⟩ 1 [-29, 1] (.stop ⟨false,421,1,0⟩))
private def plan112 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[-3, 31],0⟩ 31 [3, 31] (.stop ⟨false,485,1,0⟩))
private def plan113 := trials 5 (.step ⟨false,3,0,0⟩ ⟨[11, 1],0⟩ 1 [-11, 1] (.stop ⟨false,61,1,0⟩))
private def plan114 := trials 5 (.step ⟨true,3,0,0⟩ ⟨[-11, 1],0⟩ 1 [11, 1] (.stop ⟨false,61,1,0⟩))
private def plan115 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[1, 35],0⟩ 35 [-1, 35] (.stop ⟨false,613,1,0⟩))
private def plan116 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-1, 35],0⟩ 35 [1, 35] (.stop ⟨false,613,1,0⟩))
private def plan117 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[31, 3],0⟩ 3 [-31, 3] (.stop ⟨false,485,1,0⟩))
private def plan118 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[1, 29],0⟩ 29 [-1, 29] (.stop ⟨false,421,1,0⟩))
private def plan119 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[-1, 29],0⟩ 29 [1, 29] (.stop ⟨false,421,1,0⟩))
private def plan120 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[31, 1],0⟩ 1 [-31, 1] (.stop ⟨false,481,1,0⟩))
private def plan121 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[-31, 1],0⟩ 1 [31, 1] (.stop ⟨false,481,1,0⟩))
private def plan122 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[-1, 33],0⟩ 33 [1, 33] (.stop ⟨false,545,1,0⟩))
private def plan123 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[1, 33],0⟩ 33 [-1, 33] (.stop ⟨false,545,1,0⟩))
private def plan124 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[33, 1],0⟩ 1 [-33, 1] (.stop ⟨false,545,1,0⟩))
private def plan125 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[-33, 1],0⟩ 1 [33, 1] (.stop ⟨false,545,1,0⟩))
private def plan126 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[-1, 31],0⟩ 31 [1, 31] (.stop ⟨false,481,1,0⟩))
private def plan127 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[1, 31],0⟩ 31 [-1, 31] (.stop ⟨false,481,1,0⟩))
private def plan128 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[33, 1],0⟩ 1 [-33, 1] (.stop ⟨false,545,1,0⟩))
private def plan129 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-33, 1],0⟩ 1 [33, 1] (.stop ⟨false,545,1,0⟩))
private def plan130 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[-1, 31],0⟩ 31 [1, 31] (.stop ⟨false,481,1,0⟩))
private def plan131 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[1, 31],0⟩ 31 [-1, 31] (.stop ⟨false,481,1,0⟩))
private def plan132 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[31, 1],0⟩ 1 [-31, 1] (.stop ⟨false,481,1,0⟩))
private def plan133 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[-31, 1],0⟩ 1 [31, 1] (.stop ⟨false,481,1,0⟩))
private def plan134 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-1, 33],0⟩ 33 [1, 33] (.stop ⟨false,545,1,0⟩))
private def plan135 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[1, 33],0⟩ 33 [-1, 33] (.stop ⟨false,545,1,0⟩))
private def plan136 := trials 10 (.step ⟨false,1,0,0⟩ ⟨[33, -2, 1],0⟩ 1 [-29, 2, 1] (.step ⟨true,1,1,0⟩ ⟨[-479, 62],0⟩ 62 [355, 62] (.stop ⟨false,296897,0,0⟩)))
private def plan137 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[33, 0, -1, 2],0⟩ 2 [1, 2] (.step ⟨false,1,0,0⟩ ⟨[-29, -66, 1],0⟩ 1 [131, 2] (.step ⟨false,1,3,0⟩ ⟨[479, 1088],0⟩ 1088 [-72287, 1088] (.stop ⟨false,296897,0,0⟩))))
private def plan138 := trials 12 (.step ⟨true,1,0,0⟩ ⟨[-33, 0, 1, 2],0⟩ 2 [-1, 2] (.step ⟨false,1,0,0⟩ ⟨[-29, 66, 1],0⟩ 1 [-131, 2] (.step ⟨false,1,3,0⟩ ⟨[-479, 1088],0⟩ 1088 [72287, 1088] (.stop ⟨false,296897,0,0⟩))))
private def plan139 := trials 10 (.step ⟨false,1,0,0⟩ ⟨[33, 2, 1],0⟩ 1 [-29, -2, 1] (.step ⟨false,1,1,0⟩ ⟨[479, 62],0⟩ 62 [-355, 62] (.stop ⟨false,296897,0,0⟩)))
private def plan140 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[1, -34, 1],0⟩ 1 [1155, 34, 1] (.step ⟨false,577,1,0⟩ ⟨[-1, 34],0⟩ 34 [-1155, 34] (.stop ⟨false,1,0,0⟩)))
private def plan141 := trials 16 (.step ⟨false,1,0,0⟩ ⟨[1, -2, 33],0⟩ 35937 [-1042173, 2371842, 39135393] (.step ⟨true,35937,1,0⟩ ⟨[-17983, 62],0⟩ 62 [593315, 2046] (.stop ⟨false,10669587489,0,0⟩)))
private def plan142 := trials 16 (.step ⟨false,1,0,0⟩ ⟨[1, 0, -33, 2],0⟩ 2 [33, 2] (.step ⟨false,1,0,0⟩ ⟨[-29, -2, 1089],0⟩ 1089 [-35933, 2178] (.step ⟨true,1,3,0⟩ ⟨[-17983, 1088],0⟩ 1088 [19581311, 1184832] (.stop ⟨false,352096387137,0,0⟩))))
private def plan143 := trials 16 (.step ⟨true,1,0,0⟩ ⟨[-1, 32, 1, 2],0⟩ 2 [-1, 2] (.step ⟨true,1,0,0⟩ ⟨[-3, -34, 63],0⟩ 63 [131, 126] (.step ⟨false,1,3,0⟩ ⟨[-447, 16480],0⟩ 16480 [-532159, 1038240] (.stop ⟨true,1052646273,0,0⟩))))
private def plan144 := trials 12 (.step ⟨true,1,0,0⟩ ⟨[-1, 2, -1, 32],0⟩ 32 [1, 32] (.step ⟨true,1,0,0⟩ ⟨[-1025, -30, 63],0⟩ 1323 [395577, 889056] (.step ⟨false,1323,11,0⟩ ⟨[149, 342],0⟩ 114 [-2183, 2394] (.stop ⟨true,12995633,0,0⟩))))
private def plan145 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[1, 2, 1, 32],0⟩ 32 [-1, 32] (.step ⟨true,1,0,0⟩ ⟨[-1025, 30, 63],0⟩ 1323 [-395577, 889056] (.step ⟨false,1323,11,0⟩ ⟨[-149, 342],0⟩ 114 [2183, 2394] (.stop ⟨true,12995633,0,0⟩))))
private def plan146 := trials 16 (.step ⟨false,1,0,0⟩ ⟨[1, 32, -1, 2],0⟩ 2 [1, 2] (.step ⟨true,1,0,0⟩ ⟨[-3, 34, 63],0⟩ 63 [-131, 126] (.step ⟨false,1,3,0⟩ ⟨[447, 16480],0⟩ 16480 [532159, 1038240] (.stop ⟨true,1052646273,0,0⟩))))
private def plan147 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[-31, 2, 1],0⟩ 1 [35, -2, 1] (.step ⟨true,3,1,0⟩ ⟨[-181, 22],0⟩ 22 [225, 22] (.stop ⟨false,25721,0,0⟩)))
private def plan148 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[-31, -2, 1],0⟩ 1 [35, 2, 1] (.step ⟨false,3,1,0⟩ ⟨[181, 22],0⟩ 22 [-225, 22] (.stop ⟨false,25721,0,0⟩)))
private def plan149 := trials 10 (.step ⟨false,1,0,0⟩ ⟨[-31, 0, -1, 2],0⟩ 2 [1, 2] (.step ⟨false,1,0,0⟩ ⟨[35, 62, 1],0⟩ 1 [-125, 2] (.step ⟨false,3,3,0⟩ ⟨[181, 320],0⟩ 320 [19659, 320] (.stop ⟨false,25721,0,0⟩))))
private def plan150 := trials 10 (.step ⟨true,1,0,0⟩ ⟨[31, 0, 1, 2],0⟩ 2 [-1, 2] (.step ⟨false,1,0,0⟩ ⟨[35, -62, 1],0⟩ 1 [125, 2] (.step ⟨false,3,3,0⟩ ⟨[-181, 320],0⟩ 320 [-19659, 320] (.stop ⟨false,25721,0,0⟩))))
private def plan151 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[1, 30, 1],0⟩ 1 [899, -30, 1] (.step ⟨true,449,1,0⟩ ⟨[1, 30],0⟩ 30 [899, 30] (.stop ⟨false,1,0,0⟩)))
private def plan152 := trials 14 (.step ⟨true,1,0,0⟩ ⟨[-1, 2, 31],0⟩ 29791 [1042685, -1847042, 28629151] (.step ⟨true,89373,1,0⟩ ⟨[-4971, 22],0⟩ 22 [154145, 682] (.stop ⟨false,766254311,0,0⟩)))
private def plan153 := trials 14 (.step ⟨true,1,0,0⟩ ⟨[-1, 0, -31, 2],0⟩ 2 [31, 2] (.step ⟨false,1,0,0⟩ ⟨[35, 2, 961],0⟩ 961 [-29795, 1922] (.step ⟨true,3,3,0⟩ ⟨[-4971, 320],0⟩ 320 [4777771, 307520] (.stop ⟨false,23753883641,0,0⟩))))
private def plan154 := trials 14 (.step ⟨true,1,0,0⟩ ⟨[-1, -2, 31],0⟩ 29791 [1042685, 1847042, 28629151] (.step ⟨false,89373,1,0⟩ ⟨[4971, 22],0⟩ 22 [-154145, 682] (.stop ⟨false,766254311,0,0⟩)))
private def plan155 := trials 14 (.step ⟨false,1,0,0⟩ ⟨[1, 0, 31, 2],0⟩ 2 [-31, 2] (.step ⟨false,1,0,0⟩ ⟨[35, -2, 961],0⟩ 961 [29795, 1922] (.step ⟨true,3,3,0⟩ ⟨[4971, 320],0⟩ 320 [-4777771, 307520] (.stop ⟨false,23753883641,0,0⟩))))
private def plan156 := trials 13 (.step ⟨true,1,0,0⟩ ⟨[-1, -32, 1, 2],0⟩ 2 [-1, 2] (.step ⟨false,1,0,0⟩ ⟨[3, -30, 65],0⟩ 845 [21125, 21970] (.step ⟨true,845,3,0⟩ ⟨[115, 3296],0⟩ 3296 [-106355, 214240] (.stop ⟨false,44821673,0,0⟩))))
private def plan157 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[1, -2, 1, 32],0⟩ 32 [-1, 32] (.step ⟨false,1,0,0⟩ ⟨[1025, -34, 65],0⟩ 65 [1153, 2080] (.step ⟨true,1,11,0⟩ ⟨[575, 1026],0⟩ 1026 [-72259, 66690] (.stop ⟨false,1120541825,0,0⟩))))
private def plan158 := trials 13 (.step ⟨false,1,0,0⟩ ⟨[1, -32, -1, 2],0⟩ 2 [1, 2] (.step ⟨false,1,0,0⟩ ⟨[3, 30, 65],0⟩ 845 [-21125, 21970] (.step ⟨true,845,3,0⟩ ⟨[-115, 3296],0⟩ 3296 [106355, 214240] (.stop ⟨false,44821673,0,0⟩))))
private def plan159 := trials 12 (.step ⟨true,1,0,0⟩ ⟨[-1, -2, -1, 32],0⟩ 32 [1, 32] (.step ⟨false,1,0,0⟩ ⟨[1025, 34, 65],0⟩ 65 [-1153, 2080] (.step ⟨true,1,11,0⟩ ⟨[-575, 1026],0⟩ 1026 [72259, 66690] (.stop ⟨false,1120541825,0,0⟩))))
private def plan160 := trials 12 (.step ⟨true,1,0,0⟩ ⟨[-33, 0, -1, 2],0⟩ 2 [1, 2] (.step ⟨false,1,0,0⟩ ⟨[37, 66, 1],0⟩ 1 [-133, 2] (.step ⟨false,1,3,0⟩ ⟨[611, 1088],0⟩ 1088 [71197, 1088] (.stop ⟨false,297161,0,0⟩))))
private def plan161 := trials 11 (.step ⟨true,1,0,0⟩ ⟨[-33, -2, 1],0⟩ 1 [37, 2, 1] (.step ⟨false,1,1,0⟩ ⟨[611, 70],0⟩ 70 [-751, 70] (.stop ⟨false,297161,0,0⟩)))
private def plan162 := trials 11 (.step ⟨true,1,0,0⟩ ⟨[-33, 2, 1],0⟩ 1 [37, -2, 1] (.step ⟨true,1,1,0⟩ ⟨[-611, 70],0⟩ 70 [751, 70] (.stop ⟨false,297161,0,0⟩)))
private def plan163 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[33, 0, 1, 2],0⟩ 2 [-1, 2] (.step ⟨false,1,0,0⟩ ⟨[37, -66, 1],0⟩ 1 [133, 2] (.step ⟨false,1,3,0⟩ ⟨[-611, 1088],0⟩ 1088 [-71197, 1088] (.stop ⟨false,297161,0,0⟩))))
private def plan164 := trials 14 (.step ⟨false,1,0,0⟩ ⟨[1, 32, 1, 2],0⟩ 2 [-1, 2] (.step ⟨true,1,0,0⟩ ⟨[-5, -30, 63],0⟩ 1323 [54243, 55566] (.step ⟨false,1323,3,0⟩ ⟨[191, 5472],0⟩ 1824 [-19577, 38304] (.stop ⟨true,12895673,0,0⟩))))
private def plan165 := trials 14 (.step ⟨true,1,0,0⟩ ⟨[-1, 32, -1, 2],0⟩ 2 [1, 2] (.step ⟨true,1,0,0⟩ ⟨[-5, 30, 63],0⟩ 1323 [-54243, 55566] (.step ⟨false,1323,3,0⟩ ⟨[-191, 5472],0⟩ 1824 [19577, 38304] (.stop ⟨true,12895673,0,0⟩))))
private def plan166 := trials 12 (.step ⟨true,1,0,0⟩ ⟨[-1, 2, 1, 32],0⟩ 32 [-1, 32] (.step ⟨true,1,0,0⟩ ⟨[-1023, -34, 63],0⟩ 63 [1151, 2016] (.step ⟨false,1,11,0⟩ ⟨[573, 1030],0⟩ 1030 [-71119, 64890] (.stop ⟨true,1044549513,0,0⟩))))
private def plan167 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[1, 2, -1, 32],0⟩ 32 [1, 32] (.step ⟨true,1,0,0⟩ ⟨[-1023, 34, 63],0⟩ 63 [-1151, 2016] (.step ⟨false,1,11,0⟩ ⟨[-573, 1030],0⟩ 1030 [71119, 64890] (.stop ⟨true,1044549513,0,0⟩))))
private def plan168 := trials 16 (.step ⟨true,1,0,0⟩ ⟨[-1, 2, 33],0⟩ 35937 [1329669, -2371842, 39135393] (.step ⟨true,35937,1,0⟩ ⟨[-17987, 70],0⟩ 70 [593711, 2310] (.stop ⟨false,10679074857,0,0⟩)))
private def plan169 := trials 16 (.step ⟨false,1,0,0⟩ ⟨[1, 0, 33, 2],0⟩ 2 [-33, 2] (.step ⟨false,1,0,0⟩ ⟨[37, -2, 1089],0⟩ 1089 [35941, 2178] (.step ⟨true,1,3,0⟩ ⟨[17987, 1088],0⟩ 1088 [-19590019, 1184832] (.stop ⟨false,352409470281,0,0⟩))))
private def plan170 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[1, 0, 1, 34],0⟩ 34 [-1, 34] (.step ⟨false,1,0,0⟩ ⟨[1157, -34, 1],0⟩ 1 [1157, 34] (.stop ⟨true,167331,3,0⟩)))
private def plan171 := trials 11 (.step ⟨true,1,0,0⟩ ⟨[31, 0, -1, 2],0⟩ 2 [1, 2] (.step ⟨false,1,0,0⟩ ⟨[-27, -62, 1],0⟩ 1 [123, 2] (.step ⟨false,1,3,0⟩ ⟨[419, 960],0⟩ 960 [-59939, 960] (.stop ⟨false,231241,0,0⟩))))
private def plan172 := trials 10 (.step ⟨true,1,0,0⟩ ⟨[31, 2, 1],0⟩ 1 [-27, -2, 1] (.step ⟨false,1,1,0⟩ ⟨[419, 58],0⟩ 58 [-303, 58] (.stop ⟨false,231241,0,0⟩)))
private def plan173 := trials 10 (.step ⟨true,1,0,0⟩ ⟨[31, -2, 1],0⟩ 1 [-27, 2, 1] (.step ⟨true,1,1,0⟩ ⟨[-419, 58],0⟩ 58 [303, 58] (.stop ⟨false,231241,0,0⟩)))
private def plan174 := trials 11 (.step ⟨false,1,0,0⟩ ⟨[-31, 0, 1, 2],0⟩ 2 [-1, 2] (.step ⟨false,1,0,0⟩ ⟨[-27, 62, 1],0⟩ 1 [-123, 2] (.step ⟨false,1,3,0⟩ ⟨[-419, 960],0⟩ 960 [59939, 960] (.stop ⟨false,231241,0,0⟩))))
private def plan175 := trials 16 (.step ⟨true,1,0,0⟩ ⟨[-1, -32, -1, 2],0⟩ 2 [1, 2] (.step ⟨false,1,0,0⟩ ⟨[5, 34, 65],0⟩ 65 [-133, 130] (.step ⟨true,1,3,0⟩ ⟨[445, 16416],0⟩ 16416 [529219, 1067040] (.stop ⟨false,1111922825,0,0⟩))))
private def plan176 := trials 11 (.step ⟨false,1,0,0⟩ ⟨[1, -2, -1, 32],0⟩ 32 [1, 32] (.step ⟨false,1,0,0⟩ ⟨[1023, -30, 65],0⟩ 845 [151255, 351520] (.step ⟨true,845,11,0⟩ ⟨[89, 206],0⟩ 206 [-11965, 13390] (.stop ⟨false,44476913,0,0⟩))))
private def plan177 := trials 11 (.step ⟨true,1,0,0⟩ ⟨[-1, -2, 1, 32],0⟩ 32 [-1, 32] (.step ⟨false,1,0,0⟩ ⟨[1023, 30, 65],0⟩ 845 [-151255, 351520] (.step ⟨true,845,11,0⟩ ⟨[-89, 206],0⟩ 206 [11965, 13390] (.stop ⟨false,44476913,0,0⟩))))
private def plan178 := trials 16 (.step ⟨false,1,0,0⟩ ⟨[1, -32, 1, 2],0⟩ 2 [-1, 2] (.step ⟨false,1,0,0⟩ ⟨[5, -34, 65],0⟩ 65 [133, 130] (.step ⟨true,1,3,0⟩ ⟨[-445, 16416],0⟩ 16416 [-529219, 1067040] (.stop ⟨false,1111922825,0,0⟩))))
private def plan179 := trials 15 (.step ⟨false,1,0,0⟩ ⟨[1, 0, -31, 2],0⟩ 2 [31, 2] (.step ⟨false,1,0,0⟩ ⟨[-27, -2, 961],0⟩ 961 [-29787, 1922] (.step ⟨true,1,3,0⟩ ⟨[-14909, 960],0⟩ 960 [14325629, 922560] (.stop ⟨false,213555919561,0,0⟩))))
private def plan180 := trials 15 (.step ⟨true,1,0,0⟩ ⟨[-1, 0, 31, 2],0⟩ 2 [-31, 2] (.step ⟨false,1,0,0⟩ ⟨[-27, 2, 961],0⟩ 961 [29787, 1922] (.step ⟨true,1,3,0⟩ ⟨[14909, 960],0⟩ 960 [-14325629, 922560] (.stop ⟨false,213555919561,0,0⟩))))
private def plan181 := trials 15 (.step ⟨false,1,0,0⟩ ⟨[1, -2, 31],0⟩ 29791 [-804357, 1847042, 28629151] (.step ⟨true,29791,1,0⟩ ⟨[-14909, 58],0⟩ 58 [462063, 1798] (.stop ⟨false,6888900631,0,0⟩)))
private def plan182 := trials 15 (.step ⟨false,1,0,0⟩ ⟨[1, 2, 31],0⟩ 29791 [-804357, -1847042, 28629151] (.step ⟨false,29791,1,0⟩ ⟨[14909, 58],0⟩ 58 [-462063, 1798] (.stop ⟨false,6888900631,0,0⟩)))
private def plan183 := trials 11 (.step ⟨false,1,0,0⟩ ⟨[1, 0, 1, 30],0⟩ 30 [-1, 30] (.step ⟨false,1,0,0⟩ ⟨[901, -30, 1],0⟩ 1 [901, 30] (.stop ⟨true,101475,3,0⟩)))
private def plan184 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[-1, -30, 1],0⟩ 1 [901, 30, 1] (.step ⟨false,451,1,0⟩ ⟨[1, 30],0⟩ 30 [-901, 30] (.stop ⟨false,1,0,0⟩)))
private def plan185 := trials 11 (.step ⟨true,1,0,0⟩ ⟨[-1, 0, -1, 30],0⟩ 30 [1, 30] (.step ⟨false,1,0,0⟩ ⟨[901, 30, 1],0⟩ 1 [-901, 30] (.stop ⟨false,101475,3,0⟩)))
private def plan186 := trials 6 (.step ⟨false,1,0,0⟩ ⟨[1, -30, 1],0⟩ 1 [899, 30, 1] (.step ⟨false,449,1,0⟩ ⟨[-1, 30],0⟩ 30 [-899, 30] (.stop ⟨false,1,0,0⟩)))
private def plan187 := trials 6 (.step ⟨true,1,0,0⟩ ⟨[-1, 30, 1],0⟩ 1 [901, -30, 1] (.step ⟨true,451,1,0⟩ ⟨[-1, 30],0⟩ 30 [901, 30] (.stop ⟨false,1,0,0⟩)))
private def plan188 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-1, -34, 1],0⟩ 1 [1157, 34, 1] (.step ⟨false,579,1,0⟩ ⟨[1, 34],0⟩ 34 [-1157, 34] (.stop ⟨false,1,0,0⟩)))
private def plan190 := trials 13 (.step ⟨true,1,0,0⟩ ⟨[-2177, 1],0⟩ 1 [2177, 1] (.stop ⟨false,2369665,1,0⟩))
private def plan191 := trials 13 (.step ⟨false,1,0,0⟩ ⟨[2177, 1],0⟩ 1 [-2177, 1] (.stop ⟨false,2369665,1,0⟩))
private def plan192 := trials 13 (.step ⟨true,1,0,0⟩ ⟨[-2175, 1],0⟩ 1 [2175, 1] (.stop ⟨false,2365313,1,0⟩))
private def plan193 := trials 13 (.step ⟨false,1,0,0⟩ ⟨[2175, 1],0⟩ 1 [-2175, 1] (.stop ⟨false,2365313,1,0⟩))
private def plan194 := trials 7 (.step ⟨false,1,0,0⟩ ⟨[49, 32],0⟩ 32 [-49, 32] (.stop ⟨false,3425,0,0⟩))
private def plan195 := trials 7 (.step ⟨true,1,0,0⟩ ⟨[-49, 32],0⟩ 32 [49, 32] (.stop ⟨false,3425,0,0⟩))
private def plan197 := trials 15 (.step ⟨true,1,0,0⟩ ⟨[-8449, 8192],0⟩ 8192 [8449, 8192] (.stop ⟨false,138494465,0,0⟩))
private def plan198 := trials 15 (.step ⟨false,1,0,0⟩ ⟨[8449, 8192],0⟩ 8192 [-8449, 8192] (.stop ⟨false,138494465,0,0⟩))
private def plan199 := trials 13 (.step ⟨true,3,0,0⟩ ⟨[-2816, 2731],8⟩ 2731 [2816, 2731] (.stop ⟨false,15388217,0,0⟩))
private def plan200 := trials 13 (.step ⟨false,3,0,0⟩ ⟨[2816, 2731],8⟩ 2731 [-2816, 2731] (.stop ⟨false,15388217,0,0⟩))
private def plan201 := trials 15 (.step ⟨false,1,0,0⟩ ⟨[8448, 8191],8⟩ 8191 [-8448, 8191] (.stop ⟨false,138461185,0,0⟩))
private def plan202 := trials 15 (.step ⟨true,1,0,0⟩ ⟨[-8448, 8191],8⟩ 8191 [8448, 8191] (.stop ⟨false,138461185,0,0⟩))
private def plan203 := trials 15 (.step ⟨true,1,0,0⟩ ⟨[-8447, 8192],0⟩ 8192 [8447, 8192] (.stop ⟨false,138460673,0,0⟩))
private def plan204 := trials 15 (.step ⟨false,1,0,0⟩ ⟨[8447, 8192],0⟩ 8192 [-8447, 8192] (.stop ⟨false,138460673,0,0⟩))
private def plan205 := trials 8 (.step ⟨true,1,0,0⟩ ⟨[-65, 16],0⟩ 16 [65, 16] (.stop ⟨false,4481,0,0⟩))
private def plan206 := trials 8 (.step ⟨false,1,0,0⟩ ⟨[65, 16],0⟩ 16 [-65, 16] (.stop ⟨false,4481,0,0⟩))
private def plan207 := trials 6 (.step ⟨true,3,0,0⟩ ⟨[-11, 16],0⟩ 16 [11, 16] (.stop ⟨false,377,0,0⟩))
private def plan208 := trials 6 (.step ⟨false,3,0,0⟩ ⟨[11, 16],0⟩ 16 [-11, 16] (.stop ⟨false,377,0,0⟩))
private def plan209 := trials 13 (.step ⟨false,1,0,0⟩ ⟨[33, 0, -32, 16],0⟩ 4 [2, 1] (.step ⟨false,1,0,0⟩ ⟨[-50, -33, 64],1⟩ 16 [-95, 64] (.step ⟨false,1,0,0⟩ ⟨[3698, 65],1⟩ 65 [-238817, 4160] (.stop ⟨false,3448961,8,0⟩))))
private def plan210 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[33, 16, 32],0⟩ 32 [-25, -16, 32] (.step ⟨false,1,0,0⟩ ⟨[1849, 928],0⟩ 26912 [-37273120, 24974336] (.stop ⟨false,2900576201,5,0⟩)))
private def plan211 := trials 13 (.step ⟨true,1,0,0⟩ ⟨[-33, 0, 32, 16],0⟩ 4 [-2, 1] (.step ⟨false,1,0,0⟩ ⟨[-50, 33, 64],1⟩ 16 [95, 64] (.step ⟨false,1,0,0⟩ ⟨[-3698, 65],1⟩ 65 [238817, 4160] (.stop ⟨false,3448961,8,0⟩))))
private def plan212 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[33, -16, 32],0⟩ 32 [-25, 16, 32] (.step ⟨true,1,0,0⟩ ⟨[-1849, 928],0⟩ 26912 [37273120, 24974336] (.stop ⟨false,2900576201,5,0⟩)))
private def plan213 := trials 14 (.step ⟨false,1,0,0⟩ ⟨[33, 0, 32, 16],0⟩ 4 [-2, 1] (.step ⟨false,1,0,0⟩ ⟨[82, -33, 64],1⟩ 16 [161, 64] (.step ⟨false,1,0,0⟩ ⟨[-4754, 65],1⟩ 65 [302111, 4160] (.stop ⟨false,5611649,8,0⟩))))
private def plan214 := trials 13 (.step ⟨true,1,0,0⟩ ⟨[-33, -16, 32],0⟩ 32 [41, 16, 32] (.step ⟨false,1,0,0⟩ ⟨[2377, 1184],0⟩ 43808 [-130065952, 51868672] (.stop ⟨false,7682347481,5,0⟩)))
private def plan215 := trials 13 (.step ⟨true,1,0,0⟩ ⟨[-33, 16, 32],0⟩ 32 [41, -16, 32] (.step ⟨true,1,0,0⟩ ⟨[-2377, 1184],0⟩ 43808 [130065952, 51868672] (.stop ⟨false,7682347481,5,0⟩)))
private def plan216 := trials 14 (.step ⟨true,1,0,0⟩ ⟨[-33, 0, -32, 16],0⟩ 4 [2, 1] (.step ⟨false,1,0,0⟩ ⟨[82, 33, 64],1⟩ 16 [-161, 64] (.step ⟨false,1,0,0⟩ ⟨[4754, 65],1⟩ 65 [-302111, 4160] (.stop ⟨false,5611649,8,0⟩))))
private def plan218 := trials 3 (.stop ⟨false,1025,0,0⟩)
private def plan222 := trials 3 (.stop ⟨false,65,0,0⟩)
private def plan225 := trials 10 (.step ⟨true,1,0,0⟩ ⟨[-257, 32],0⟩ 32 [257, 32] (.stop ⟨false,67073,0,0⟩))
private def plan226 := trials 10 (.step ⟨false,1,0,0⟩ ⟨[257, 32],0⟩ 32 [-257, 32] (.stop ⟨false,67073,0,0⟩))
private def plan230 := trials 3 (.stop ⟨false,129,0,0⟩)
private def plan234 := trials 12 (.step ⟨false,1,0,0⟩ ⟨[1025, 64],0⟩ 64 [-1025, 64] (.stop ⟨false,1054721,0,0⟩))
private def plan235 := trials 12 (.step ⟨true,1,0,0⟩ ⟨[-1025, 64],0⟩ 64 [1025, 64] (.stop ⟨false,1054721,0,0⟩))
private def plan240 := trials 14 (.step ⟨true,1,0,0⟩ ⟨[-4097, 128],0⟩ 128 [4097, 128] (.stop ⟨false,16801793,0,0⟩))
private def plan241 := trials 14 (.step ⟨false,1,0,0⟩ ⟨[4097, 128],0⟩ 128 [-4097, 128] (.stop ⟨false,16801793,0,0⟩))
private def plan242 := trials 9 (.step ⟨true,1,0,0⟩ ⟨[-1, 128],0⟩ 128 [1, 128] (.stop ⟨false,16385,0,0⟩))
private def plan243 := trials 9 (.step ⟨false,1,0,0⟩ ⟨[1, 128],0⟩ 128 [-1, 128] (.stop ⟨false,16385,0,0⟩))

def leaves0 : List Leaf := [
  ⟨⟨0,0,1⟩,1,12257,0,8,(trials 3 (.stop ⟨false,12257,0,0⟩) [1, 3, 5])⟩,
  ⟨⟨0,1,0⟩,1,12319,0,6,(trials 3 (.stop ⟨false,12319,0,0⟩) [1, 3])⟩,
  ⟨⟨0,1,1⟩,1,12255,0,6,(trials 3 (.stop ⟨false,12255,0,0⟩) [1, 5, 3])⟩,
  ⟨⟨1,0,0⟩,1,4063,0,24,(trials 3 (.stop ⟨true,4063,0,0⟩) [5, 1, 3, 7])⟩,
  ⟨⟨1,0,1⟩,1,4127,0,1031,(trials 3 (.stop ⟨true,4127,0,0⟩) [5, 9, 3, 1, 11, 7, 35, 21, 15, 33, 55])⟩,
  ⟨⟨1,1,0⟩,1,4065,0,36,(trials 3 (.stop ⟨true,4065,0,0⟩) [1, 3, 5, 9, 7])⟩,
  ⟨⟨1,1,1⟩,1,4129,0,14,(trials 3 (.stop ⟨true,4129,0,0⟩) [1, 9, 3, 5])⟩]

def leaves1 : List Leaf := [
  ⟨⟨0,0,1⟩,1,161,0,10,(trials 3 (.stop ⟨false,161,0,0⟩) [3, 1, 11])⟩,
  ⟨⟨0,1,0⟩,1,223,0,36,(trials 3 (.stop ⟨false,223,0,0⟩) [1, 7, 3, 5])⟩,
  ⟨⟨0,1,1⟩,1,159,0,12,(trials 3 (.stop ⟨false,159,0,0⟩) [1, 3, 5])⟩,
  ⟨⟨1,0,0⟩,1,31,0,4,(plan10 [1, 3])⟩,
  ⟨⟨1,0,1⟩,1,95,0,6,(trials 3 (.stop ⟨true,95,0,0⟩) [1, 5])⟩,
  ⟨⟨1,1,0⟩,1,33,0,4,(trials 3 (.stop ⟨true,33,0,0⟩) [3, 1])⟩,
  ⟨⟨1,1,1⟩,2,30017,0,144,(plan13 [1, 5, 9, 33]) ++ (plan14 [3, 11, 7, 35, 15])⟩,
  ⟨⟨1,1,3⟩,2,13505,0,6,(plan15 [3]) ++ (plan16 [1])⟩,
  ⟨⟨1,3,1⟩,2,29377,0,33,(plan17 [15, 7, 3]) ++ (plan18 [1, 9, 5])⟩,
  ⟨⟨1,3,3⟩,2,13121,0,20,(plan19 [5, 1]) ++ (plan20 [7, 3, 11])⟩,
  ⟨⟨3,1,1⟩,2,13121,0,20,(plan19 [3, 11, 7]) ++ (plan20 [5, 1])⟩,
  ⟨⟨3,1,3⟩,2,29377,0,33,(plan17 [9, 1, 5]) ++ (plan18 [3, 15, 7])⟩,
  ⟨⟨3,3,1⟩,2,13505,0,6,(plan15 [1]) ++ (plan16 [3])⟩,
  ⟨⟨3,3,3⟩,2,30017,0,144,(plan14 [1, 5, 9]) ++ (plan13 [7, 3, 11, 15])⟩]

def leaves2 : List Leaf := [
  ⟨⟨0,0,1⟩,1,3,0,1,(trials 3 (.stop ⟨false,3,5,0⟩) [1])⟩,
  ⟨⟨0,1,0⟩,1,3,0,1,(trials 3 (.stop ⟨false,3,5,0⟩) [1])⟩,
  ⟨⟨0,1,1⟩,1,47,0,11,(trials 3 (.stop ⟨false,47,1,0⟩) [1, 3, 5, 7])⟩,
  ⟨⟨1,0,0⟩,2,1313,0,20,(plan23 [3, 11, 7]) ++ (plan24 [5, 1])⟩,
  ⟨⟨1,0,1⟩,2,2657,0,82,(plan25 [3, 7, 11]) ++ (plan26 [1, 5, 9])⟩,
  ⟨⟨1,0,2⟩,2,5,0,1,(plan27 [1])⟩,
  ⟨⟨1,0,3⟩,2,843,0,12,(plan28 [1, 5]) ++ (plan29 [3])⟩,
  ⟨⟨1,1,0⟩,2,2657,0,82,(plan25 [3, 7, 11]) ++ (plan26 [1, 5, 9])⟩,
  ⟨⟨1,1,1⟩,2,1345,0,66,(plan30 [3, 7, 11]) ++ (plan31 [9, 1, 5, 21, 33])⟩,
  ⟨⟨1,1,2⟩,2,2593,0,54,(plan32 [5, 1, 9]) ++ (plan33 [3, 15, 11, 7])⟩,
  ⟨⟨1,1,3⟩,2,5,0,1,(plan27 [1])⟩,
  ⟨⟨1,2,0⟩,2,5,0,1,(plan27 [1])⟩,
  ⟨⟨1,2,1⟩,2,2593,0,54,(plan32 [5, 1, 9]) ++ (plan33 [3, 15, 11, 7])⟩,
  ⟨⟨1,2,2⟩,2,1249,0,12,(plan34 [3]) ++ (plan35 [1, 9, 5])⟩,
  ⟨⟨1,2,3⟩,2,2465,0,3,(plan36 [1, 5]) ++ (plan37 [3])⟩,
  ⟨⟨1,3,0⟩,2,843,0,12,(plan28 [1, 5]) ++ (plan29 [3])⟩,
  ⟨⟨1,3,1⟩,2,5,0,1,(plan27 [1])⟩,
  ⟨⟨1,3,2⟩,2,2465,0,3,(plan36 [1, 5]) ++ (plan37 [3])⟩,
  ⟨⟨1,3,3⟩,2,1217,0,18,(plan38 [7, 3]) ++ (plan39 [1, 5])⟩,
  ⟨⟨3,0,0⟩,2,1313,0,20,(plan23 [1, 5]) ++ (plan24 [3, 7])⟩,
  ⟨⟨3,0,1⟩,2,843,0,12,(plan29 [1, 5, 9]) ++ (plan28 [3, 7])⟩,
  ⟨⟨3,0,2⟩,2,5,0,1,(plan27 [3])⟩,
  ⟨⟨3,0,3⟩,2,2657,0,82,(plan25 [1, 5, 9]) ++ (plan26 [3, 11, 7])⟩,
  ⟨⟨3,1,0⟩,2,843,0,12,(plan29 [1, 5, 9]) ++ (plan28 [3, 7])⟩,
  ⟨⟨3,1,1⟩,2,1217,0,18,(plan38 [1, 5]) ++ (plan39 [3, 7])⟩,
  ⟨⟨3,1,2⟩,2,2465,0,3,(plan37 [1]) ++ (plan36 [3])⟩,
  ⟨⟨3,1,3⟩,2,5,0,1,(plan27 [3])⟩,
  ⟨⟨3,2,0⟩,2,5,0,1,(plan27 [3])⟩,
  ⟨⟨3,2,1⟩,2,2465,0,3,(plan37 [1]) ++ (plan36 [3])⟩,
  ⟨⟨3,2,2⟩,2,1249,0,12,(plan34 [1, 5]) ++ (plan35 [3])⟩,
  ⟨⟨3,2,3⟩,2,2593,0,54,(plan33 [1, 5, 9]) ++ (plan32 [3, 7, 15, 11])⟩,
  ⟨⟨3,3,0⟩,2,2657,0,82,(plan25 [1, 5, 9]) ++ (plan26 [3, 11, 7])⟩,
  ⟨⟨3,3,1⟩,2,5,0,1,(plan27 [3])⟩,
  ⟨⟨3,3,2⟩,2,2593,0,54,(plan33 [1, 5, 9]) ++ (plan32 [3, 7, 15, 11])⟩,
  ⟨⟨3,3,3⟩,2,1345,0,66,(plan31 [3, 7, 11]) ++ (plan30 [1, 5, 21, 33, 9])⟩]

def leaves3 : List Leaf := [
  ⟨⟨0,1,0⟩,1,33,0,4,(plan40 [3, 1])⟩,
  ⟨⟨0,1,1⟩,1,31,0,4,(plan10 [1, 3])⟩,
  ⟨⟨1,0,0⟩,1,33,0,4,(plan40 [3, 1])⟩,
  ⟨⟨1,0,1⟩,1,31,0,4,(plan10 [1, 3])⟩,
  ⟨⟨1,1,1⟩,1,47,0,11,(trials 3 (.stop ⟨true,47,0,0⟩) [1, 3, 5, 7])⟩,
  ⟨⟨0,0,1⟩,2,1313,0,20,(plan42 [3, 11, 7]) ++ (plan43 [5, 1])⟩,
  ⟨⟨0,0,3⟩,2,1313,0,20,(plan42 [1, 5]) ++ (plan43 [3, 7])⟩,
  ⟨⟨0,2,1⟩,2,205,0,4,(plan44 [1]) ++ (plan45 [7, 3])⟩,
  ⟨⟨0,2,3⟩,2,205,0,4,(plan44 [3, 7]) ++ (plan45 [1])⟩,
  ⟨⟨1,1,0⟩,2,1345,0,66,(plan46 [3, 7, 11]) ++ (plan47 [1, 5, 21, 33, 9])⟩,
  ⟨⟨1,1,2⟩,2,1217,0,18,(plan48 [7, 3]) ++ (plan49 [1, 5])⟩,
  ⟨⟨1,3,0⟩,2,33,0,4,(plan40 [1]) ++ (plan40 [3])⟩,
  ⟨⟨1,3,2⟩,2,31,0,4,(plan10 [3]) ++ (plan10 [1])⟩,
  ⟨⟨2,0,1⟩,2,205,0,4,(plan44 [1]) ++ (plan45 [7, 3])⟩,
  ⟨⟨2,0,3⟩,2,205,0,4,(plan44 [3, 7]) ++ (plan45 [1])⟩,
  ⟨⟨2,2,1⟩,2,1249,0,12,(plan50 [1, 5]) ++ (plan51 [3])⟩,
  ⟨⟨2,2,3⟩,2,1249,0,12,(plan50 [3]) ++ (plan51 [1, 9, 5])⟩,
  ⟨⟨3,1,0⟩,2,33,0,4,(plan40 [1]) ++ (plan40 [3])⟩,
  ⟨⟨3,1,2⟩,2,31,0,4,(plan10 [3]) ++ (plan10 [1])⟩,
  ⟨⟨3,3,0⟩,2,1345,0,66,(plan47 [3, 7, 11]) ++ (plan46 [9, 1, 5, 21, 33])⟩,
  ⟨⟨3,3,2⟩,2,1217,0,18,(plan48 [1, 5]) ++ (plan49 [3, 7])⟩]

def leaves4 : List Leaf := [
  ⟨⟨0,0,1⟩,1,165,0,4,(trials 3 (.stop ⟨true,495,0,0⟩) [3, 1])⟩,
  ⟨⟨0,1,0⟩,1,57,0,6,(trials 3 (.stop ⟨false,513,0,0⟩) [1, 5])⟩,
  ⟨⟨0,1,1⟩,1,511,0,6,(trials 3 (.stop ⟨true,511,0,0⟩) [5, 7, 1])⟩,
  ⟨⟨1,0,0⟩,1,57,0,6,(trials 3 (.stop ⟨false,513,0,0⟩) [1, 5])⟩,
  ⟨⟨1,0,1⟩,1,511,0,6,(trials 3 (.stop ⟨true,511,0,0⟩) [5, 7, 1])⟩,
  ⟨⟨1,1,0⟩,1,497,0,12,(trials 3 (.stop ⟨false,497,0,0⟩) [1, 3, 5])⟩,
  ⟨⟨1,1,1⟩,1,527,0,4,(trials 3 (.stop ⟨true,527,0,0⟩) [1, 3])⟩]

def leaves5 : List Leaf := [
  ⟨⟨0,0,1⟩,1,87,0,3,(trials 3 (.stop ⟨true,87,0,0⟩) [3, 5, 1])⟩,
  ⟨⟨0,1,0⟩,1,105,0,2,(trials 3 (.stop ⟨false,105,0,0⟩) [1])⟩,
  ⟨⟨0,1,1⟩,1,151,0,4,(trials 3 (.stop ⟨true,151,0,0⟩) [1, 3, 5])⟩,
  ⟨⟨1,0,1⟩,1,103,0,8,(trials 3 (.stop ⟨true,103,0,0⟩) [5, 3, 1])⟩,
  ⟨⟨1,1,0⟩,1,89,0,10,(trials 3 (.stop ⟨false,89,0,0⟩) [1, 3, 7])⟩,
  ⟨⟨1,1,1⟩,1,167,0,82,(trials 3 (.stop ⟨true,167,0,0⟩) [1, 3, 7, 5, 9])⟩,
  ⟨⟨1,0,0⟩,2,25985,0,72,(plan63 [1, 5, 9]) ++ (plan64 [7, 3, 11, 15])⟩,
  ⟨⟨1,0,2⟩,2,9089,0,36,(plan65 [1, 9, 5]) ++ (plan66 [3, 7])⟩,
  ⟨⟨1,2,0⟩,2,9473,2,38,(plan67 [1, 5, 33, 9]) ++ (plan68 [7, 3, 15])⟩,
  ⟨⟨1,2,2⟩,2,25345,0,24,(plan69 [3, 7]) ++ (plan70 [5, 1])⟩,
  ⟨⟨3,0,0⟩,2,25985,0,72,(plan63 [3, 11, 15, 7]) ++ (plan64 [1, 5, 9])⟩,
  ⟨⟨3,0,2⟩,2,9089,0,36,(plan66 [1, 5]) ++ (plan65 [15, 3])⟩,
  ⟨⟨3,2,0⟩,2,9473,2,38,(plan68 [1, 9, 5, 33]) ++ (plan67 [15, 3, 7])⟩,
  ⟨⟨3,2,2⟩,2,25345,0,24,(plan69 [1, 5, 9]) ++ (plan70 [7, 3])⟩]

def leaves6 : List Leaf := [
  ⟨⟨0,0,1⟩,1,31,0,4,(plan10 [1, 3])⟩,
  ⟨⟨0,1,1⟩,1,159,0,12,(trials 3 (.stop ⟨true,159,0,0⟩) [1, 3, 5])⟩,
  ⟨⟨1,0,0⟩,1,161,0,10,(trials 3 (.stop ⟨false,161,0,0⟩) [3, 1, 11])⟩,
  ⟨⟨1,0,1⟩,1,95,0,6,(trials 3 (.stop ⟨true,95,0,0⟩) [1, 5])⟩,
  ⟨⟨1,1,0⟩,1,33,0,4,(plan40 [3, 1])⟩,
  ⟨⟨1,1,1⟩,1,223,0,36,(trials 3 (.stop ⟨true,223,0,0⟩) [1, 7, 3, 5])⟩,
  ⟨⟨0,1,0⟩,2,30017,0,144,(plan73 [1, 5, 9]) ++ (plan74 [7, 3, 11, 15])⟩,
  ⟨⟨0,1,2⟩,2,13121,0,20,(plan75 [5, 1]) ++ (plan76 [7, 3, 11])⟩,
  ⟨⟨0,3,0⟩,2,30017,0,144,(plan74 [1, 5, 9, 33]) ++ (plan73 [3, 11, 7, 35, 15])⟩,
  ⟨⟨0,3,2⟩,2,13121,0,20,(plan75 [3, 11, 7]) ++ (plan76 [5, 1])⟩,
  ⟨⟨2,1,0⟩,2,13505,0,6,(plan77 [1]) ++ (plan78 [3])⟩,
  ⟨⟨2,1,2⟩,2,29377,0,33,(plan79 [15, 7, 3]) ++ (plan80 [1, 9, 5])⟩,
  ⟨⟨2,3,0⟩,2,13505,0,6,(plan77 [3]) ++ (plan78 [1])⟩,
  ⟨⟨2,3,2⟩,2,29377,0,33,(plan79 [9, 1, 5]) ++ (plan80 [3, 15, 7])⟩]

def leaves7 : List Leaf := [
  ⟨⟨0,0,1⟩,1,1887,0,6,(trials 3 (.stop ⟨true,1887,0,0⟩) [1, 3])⟩,
  ⟨⟨0,1,0⟩,1,651,0,4,(trials 3 (.stop ⟨false,1953,0,0⟩) [5, 1])⟩,
  ⟨⟨0,1,1⟩,1,2143,0,8,(trials 3 (.stop ⟨true,2143,0,0⟩) [5, 1, 3])⟩,
  ⟨⟨1,0,0⟩,1,2145,0,4,(trials 3 (.stop ⟨false,2145,0,0⟩) [1, 5])⟩,
  ⟨⟨1,0,1⟩,1,1951,0,60,(trials 3 (.stop ⟨true,1951,0,0⟩) [1, 3, 5, 11, 7])⟩,
  ⟨⟨1,1,0⟩,1,1889,0,58,(trials 3 (.stop ⟨false,1889,0,0⟩) [3, 7, 1, 5, 11])⟩,
  ⟨⟨1,1,1⟩,1,2207,0,29,(trials 3 (.stop ⟨true,2207,0,0⟩) [7, 1, 3])⟩]

def leaves8 : List Leaf := [
  ⟨⟨0,0,1⟩,1,4063,0,24,(trials 3 (.stop ⟨true,4063,0,0⟩) [5, 1, 3, 7])⟩,
  ⟨⟨0,1,0⟩,1,4129,0,14,(trials 3 (.stop ⟨false,4129,0,0⟩) [1, 9, 3, 5])⟩,
  ⟨⟨0,1,1⟩,1,12255,0,6,(trials 3 (.stop ⟨true,12255,0,0⟩) [1, 5, 3])⟩,
  ⟨⟨1,0,0⟩,1,12257,0,8,(trials 3 (.stop ⟨false,12257,0,0⟩) [1, 3, 5])⟩,
  ⟨⟨1,0,1⟩,1,4127,0,1031,(trials 3 (.stop ⟨true,4127,0,0⟩) [5, 9, 3, 1, 11, 7, 35, 21, 15, 33, 55])⟩,
  ⟨⟨1,1,0⟩,1,4065,0,36,(trials 3 (.stop ⟨false,4065,0,0⟩) [1, 3, 5, 9, 7])⟩,
  ⟨⟨1,1,1⟩,1,12319,0,6,(trials 3 (.stop ⟨true,12319,0,0⟩) [1, 3])⟩]

def leaves9 : List Leaf := [
  ⟨⟨0,0,1⟩,1,33,0,4,(trials 3 (.stop ⟨false,33,5,0⟩) [3, 1])⟩,
  ⟨⟨0,1,0⟩,1,33,0,4,(trials 3 (.stop ⟨false,33,5,0⟩) [3, 1])⟩,
  ⟨⟨0,1,1⟩,1,527,0,4,(trials 3 (.stop ⟨false,527,1,0⟩) [1, 3])⟩,
  ⟨⟨1,0,0⟩,1,165,0,4,(trials 3 (.stop ⟨true,495,1,0⟩) [3, 1])⟩,
  ⟨⟨1,0,1⟩,1,31,0,4,(trials 3 (.stop ⟨true,31,5,0⟩) [1, 3])⟩,
  ⟨⟨1,1,0⟩,1,31,0,4,(trials 3 (.stop ⟨true,31,5,0⟩) [1, 3])⟩,
  ⟨⟨1,1,1⟩,1,497,0,12,(trials 3 (.stop ⟨true,497,1,0⟩) [1, 3, 5])⟩]

def leaves10 : List Leaf := [
  ⟨⟨0,0,1⟩,1,7,0,2,(trials 3 (.stop ⟨true,7,2,0⟩) [1])⟩,
  ⟨⟨0,1,0⟩,2,145,0,3,(plan98 [1]) ++ (plan99 [3])⟩,
  ⟨⟨0,1,1⟩,2,145,0,3,(plan100 [1, 5]) ++ (plan101 [3])⟩,
  ⟨⟨0,1,2⟩,2,113,0,3,(plan102 [1, 9]) ++ (plan103 [3])⟩,
  ⟨⟨0,1,3⟩,2,113,0,3,(plan104 [3]) ++ (plan105 [9, 1])⟩,
  ⟨⟨0,3,0⟩,2,145,0,3,(plan99 [1, 5]) ++ (plan98 [3])⟩,
  ⟨⟨0,3,1⟩,2,113,0,3,(plan104 [1, 9]) ++ (plan105 [3])⟩,
  ⟨⟨0,3,2⟩,2,113,0,3,(plan102 [3]) ++ (plan103 [9, 1])⟩,
  ⟨⟨0,3,3⟩,2,145,0,3,(plan101 [1]) ++ (plan100 [3])⟩,
  ⟨⟨1,0,0⟩,2,613,0,24,(plan106 [3, 15, 7, 11]) ++ (plan107 [5, 1, 13])⟩,
  ⟨⟨1,0,1⟩,2,183,0,4,(plan108 [1]) ++ (plan109 [3, 7])⟩,
  ⟨⟨1,0,2⟩,2,421,0,12,(plan110 [1, 9]) ++ (plan111 [7, 3])⟩,
  ⟨⟨1,0,3⟩,2,485,0,2,(plan112 [1])⟩,
  ⟨⟨1,1,0⟩,2,183,0,4,(plan113 [1]) ++ (plan114 [3])⟩,
  ⟨⟨1,1,1⟩,2,613,0,24,(plan115 [1, 5, 9]) ++ (plan116 [3, 7])⟩,
  ⟨⟨1,1,2⟩,2,485,0,2,(plan117 [3])⟩,
  ⟨⟨1,1,3⟩,2,421,0,12,(plan118 [3, 7]) ++ (plan119 [9, 1, 5])⟩,
  ⟨⟨1,2,0⟩,2,481,0,6,(plan120 [1, 5]) ++ (plan121 [3, 7])⟩,
  ⟨⟨1,2,1⟩,2,545,0,6,(plan122 [13, 1]) ++ (plan123 [3, 11])⟩,
  ⟨⟨1,2,2⟩,2,545,0,6,(plan124 [3, 11]) ++ (plan125 [13, 1])⟩,
  ⟨⟨1,2,3⟩,2,481,0,6,(plan126 [7, 3]) ++ (plan127 [1, 5])⟩,
  ⟨⟨1,3,0⟩,2,545,0,6,(plan128 [3, 11]) ++ (plan129 [13, 1])⟩,
  ⟨⟨1,3,1⟩,2,481,0,6,(plan130 [7, 3]) ++ (plan131 [1, 5])⟩,
  ⟨⟨1,3,2⟩,2,481,0,6,(plan132 [1, 5]) ++ (plan133 [3, 7])⟩,
  ⟨⟨1,3,3⟩,2,545,0,6,(plan134 [13, 1]) ++ (plan135 [3, 11])⟩,
  ⟨⟨3,0,0⟩,2,613,0,24,(plan106 [1, 5, 9]) ++ (plan107 [3, 7])⟩,
  ⟨⟨3,0,1⟩,2,485,0,2,(plan112 [3])⟩,
  ⟨⟨3,0,2⟩,2,421,0,12,(plan110 [3, 7]) ++ (plan111 [9, 1, 5])⟩,
  ⟨⟨3,0,3⟩,2,183,0,4,(plan109 [1]) ++ (plan108 [3])⟩,
  ⟨⟨3,1,0⟩,2,545,0,6,(plan128 [13, 1]) ++ (plan129 [3, 11])⟩,
  ⟨⟨3,1,1⟩,2,545,0,6,(plan134 [3, 11]) ++ (plan135 [13, 1])⟩,
  ⟨⟨3,1,2⟩,2,481,0,6,(plan132 [7, 3]) ++ (plan133 [1, 5])⟩,
  ⟨⟨3,1,3⟩,2,481,0,6,(plan130 [1, 5]) ++ (plan131 [3, 7])⟩,
  ⟨⟨3,2,0⟩,2,481,0,6,(plan120 [7, 3]) ++ (plan121 [1, 5])⟩,
  ⟨⟨3,2,1⟩,2,481,0,6,(plan126 [1, 5]) ++ (plan127 [3, 7])⟩,
  ⟨⟨3,2,2⟩,2,545,0,6,(plan124 [13, 1]) ++ (plan125 [3, 11])⟩,
  ⟨⟨3,2,3⟩,2,545,0,6,(plan122 [3, 11]) ++ (plan123 [13, 1])⟩,
  ⟨⟨3,3,0⟩,2,183,0,4,(plan114 [1]) ++ (plan113 [3, 7])⟩,
  ⟨⟨3,3,1⟩,2,421,0,12,(plan118 [1, 9]) ++ (plan119 [7, 3])⟩,
  ⟨⟨3,3,2⟩,2,485,0,2,(plan117 [1])⟩,
  ⟨⟨3,3,3⟩,2,613,0,24,(plan115 [3, 15, 7, 11]) ++ (plan116 [5, 1, 13])⟩,
  ⟨⟨2,1,0⟩,4,296897,0,60,(plan136 [1, 9]) ++ (plan137 [7]) ++ (plan138 [3, 11]) ++ (plan139 [13, 5, 21])⟩,
  ⟨⟨2,1,1⟩,4,9809,0,6,(plan140 [1, 65])⟩,
  ⟨⟨2,1,2⟩,4,9797601,0,60,(plan141 [1, 9]) ++ (plan142 [7, 39, 15, 55])⟩,
  ⟨⟨2,1,3⟩,4,5569557,0,60,(plan143 [3, 11]) ++ (plan144 [9, 1]) ++ (plan145 [5, 13]) ++ (plan146 [7])⟩,
  ⟨⟨2,1,4⟩,4,4539,0,10,(plan147 [5]) ++ (plan148 [1]) ++ (plan149 [15]) ++ (plan150 [3])⟩,
  ⟨⟨2,1,5⟩,4,6735,1,4,(plan151 [1, 9])⟩,
  ⟨⟨2,1,6⟩,4,140709,0,20,(plan152 [1]) ++ (plan153 [3]) ++ (plan154 [5]) ++ (plan155 [15])⟩,
  ⟨⟨2,1,7⟩,4,17239105,0,60,(plan156 [3, 11]) ++ (plan157 [1, 9]) ++ (plan158 [7]) ++ (plan159 [13, 5])⟩,
  ⟨⟨2,3,0⟩,4,297161,0,72,(plan160 [33, 1, 9]) ++ (plan161 [7, 15]) ++ (plan162 [3, 11, 35]) ++ (plan163 [5, 13])⟩,
  ⟨⟨2,3,1⟩,4,5526717,0,24,(plan164 [5]) ++ (plan165 [1, 9]) ++ (plan166 [11]) ++ (plan167 [7])⟩,
  ⟨⟨2,3,2⟩,4,9806313,0,72,(plan168 [3, 11, 99]) ++ (plan169 [5, 21, 13])⟩,
  ⟨⟨2,3,3⟩,4,9843,1,3,(plan170 [5])⟩,
  ⟨⟨2,3,4⟩,4,231241,0,460,(plan171 [9, 1, 33]) ++ (plan172 [3, 11, 35]) ++ (plan173 [7, 15]) ++ (plan174 [5, 13])⟩,
  ⟨⟨2,3,5⟩,4,17106505,0,24,(plan175 [1]) ++ (plan176 [3, 11]) ++ (plan177 [7]) ++ (plan178 [5])⟩,
  ⟨⟨2,3,6⟩,4,7168471,0,460,(plan179 [5, 13]) ++ (plan180 [1, 9, 33]) ++ (plan181 [3, 35, 11]) ++ (plan182 [7, 15])⟩,
  ⟨⟨2,3,7⟩,4,6765,0,4,(plan183 [1]) ++ (plan184 [3]) ++ (plan185 [5])⟩,
  ⟨⟨2,5,0⟩,4,296897,0,60,(plan136 [5]) ++ (plan137 [3, 11]) ++ (plan139 [1]) ++ (plan138 [7])⟩,
  ⟨⟨2,5,1⟩,4,6735,1,4,(plan186 [1]) ++ (plan151 [5])⟩,
  ⟨⟨2,5,2⟩,4,9797601,0,60,(plan142 [3, 35, 11]) ++ (plan141 [21, 13, 5])⟩,
  ⟨⟨2,5,3⟩,4,17239105,0,60,(plan159 [1, 9]) ++ (plan158 [3, 11]) ++ (plan156 [7]) ++ (plan157 [5])⟩,
  ⟨⟨2,5,4⟩,4,4539,0,10,(plan147 [1, 9]) ++ (plan148 [5]) ++ (plan149 [3])⟩,
  ⟨⟨2,5,5⟩,4,9809,0,6,(plan140 [5005, 5])⟩,
  ⟨⟨2,5,6⟩,4,140709,0,20,(plan152 [5]) ++ (plan154 [9, 1]) ++ (plan155 [3]) ++ (plan153 [7])⟩,
  ⟨⟨2,5,7⟩,4,5569557,0,60,(plan145 [1, 9]) ++ (plan143 [7]) ++ (plan144 [5]) ++ (plan146 [11, 3])⟩,
  ⟨⟨2,7,0⟩,4,297161,0,72,(plan163 [1, 9]) ++ (plan161 [3, 11]) ++ (plan162 [7, 15]) ++ (plan160 [5, 13])⟩,
  ⟨⟨2,7,1⟩,4,17106505,0,24,(plan178 [1, 9]) ++ (plan177 [35, 11]) ++ (plan176 [7]) ++ (plan175 [5])⟩,
  ⟨⟨2,7,2⟩,4,9806313,0,72,(plan169 [9, 1, 33, 273]) ++ (plan168 [7, 15, 55, 39, 63])⟩,
  ⟨⟨2,7,3⟩,4,6765,0,4,(plan185 [1]) ++ (plan187 [3])⟩,
  ⟨⟨2,7,4⟩,4,231241,0,460,(plan173 [3, 11]) ++ (plan174 [1, 9]) ++ (plan171 [5, 21, 45, 13]) ++ (plan172 [7, 15])⟩,
  ⟨⟨2,7,5⟩,4,5526717,0,24,(plan167 [3, 11]) ++ (plan164 [1]) ++ (plan165 [5]) ++ (plan166 [7])⟩,
  ⟨⟨2,7,6⟩,4,7168471,0,460,(plan182 [3, 11, 35]) ++ (plan179 [1, 9, 33]) ++ (plan180 [5, 13, 21]) ++ (plan181 [15, 7])⟩,
  ⟨⟨2,7,7⟩,4,9843,1,3,(plan170 [1])⟩,
  ⟨⟨6,1,0⟩,4,297161,0,72,(plan162 [1, 9]) ++ (plan160 [3, 11]) ++ (plan161 [5, 13]) ++ (plan163 [7])⟩,
  ⟨⟨6,1,1⟩,4,9843,1,3,(plan188 [5])⟩,
  ⟨⟨6,1,2⟩,4,7168471,0,460,(plan180 [11, 3, 35]) ++ (plan179 [7, 15]) ++ (plan181 [1, 9, 33]) ++ (plan182 [5, 13, 21])⟩,
  ⟨⟨6,1,3⟩,4,5526717,0,24,(plan166 [1]) ++ (plan165 [3, 11]) ++ (plan164 [7]) ++ (plan167 [5])⟩,
  ⟨⟨6,1,4⟩,4,231241,0,460,(plan173 [5, 21]) ++ (plan172 [1, 9]) ++ (plan171 [3, 11]) ++ (plan174 [7, 15])⟩,
  ⟨⟨6,1,5⟩,4,6765,0,4,(plan184 [1]) ++ (plan183 [3]) ++ (plan187 [5])⟩,
  ⟨⟨6,1,6⟩,4,9806313,0,72,(plan168 [33, 1, 9]) ++ (plan169 [7, 55, 15, 39])⟩,
  ⟨⟨6,1,7⟩,4,17106505,0,24,(plan177 [5]) ++ (plan176 [1, 9]) ++ (plan175 [11]) ++ (plan178 [7])⟩,
  ⟨⟨6,3,0⟩,4,296897,0,60,(plan138 [1]) ++ (plan139 [7, 15]) ++ (plan137 [5, 13, 21]) ++ (plan136 [3, 11])⟩,
  ⟨⟨6,3,1⟩,4,5569557,0,60,(plan143 [1, 9]) ++ (plan144 [3]) ++ (plan145 [7]) ++ (plan146 [5])⟩,
  ⟨⟨6,3,2⟩,4,140709,0,20,(plan153 [1, 9]) ++ (plan155 [5]) ++ (plan152 [3])⟩,
  ⟨⟨6,3,3⟩,4,9809,0,6,(plan140 [11, 35])⟩,
  ⟨⟨6,3,4⟩,4,4539,0,10,(plan149 [5]) ++ (plan148 [3]) ++ (plan150 [1, 9])⟩,
  ⟨⟨6,3,5⟩,4,17239105,0,60,(plan156 [1, 9]) ++ (plan158 [5]) ++ (plan159 [7]) ++ (plan157 [3])⟩,
  ⟨⟨6,3,6⟩,4,9797601,0,60,(plan142 [5, 13, 21]) ++ (plan141 [3, 11, 35])⟩,
  ⟨⟨6,3,7⟩,4,6735,1,4,(plan186 [15, 39]) ++ (plan151 [3])⟩,
  ⟨⟨6,5,0⟩,4,297161,0,72,(plan163 [3, 11]) ++ (plan161 [1, 9]) ++ (plan160 [7]) ++ (plan162 [5, 21])⟩,
  ⟨⟨6,5,1⟩,4,6765,0,4,(plan187 [1]) ++ (plan185 [3])⟩,
  ⟨⟨6,5,2⟩,4,7168471,0,460,(plan179 [3, 11]) ++ (plan182 [1, 9]) ++ (plan181 [5, 21, 45, 13]) ++ (plan180 [7, 15])⟩,
  ⟨⟨6,5,3⟩,4,17106505,0,24,(plan178 [3, 11]) ++ (plan177 [1]) ++ (plan176 [5]) ++ (plan175 [7])⟩,
  ⟨⟨6,5,4⟩,4,231241,0,460,(plan174 [3, 11, 35]) ++ (plan173 [1, 9, 33]) ++ (plan172 [5, 13]) ++ (plan171 [7, 15])⟩,
  ⟨⟨6,5,5⟩,4,9843,1,3,(plan188 [1])⟩,
  ⟨⟨6,5,6⟩,4,9806313,0,72,(plan169 [3, 11]) ++ (plan168 [45, 21, 5, 13])⟩,
  ⟨⟨6,5,7⟩,4,5526717,0,24,(plan167 [1, 9]) ++ (plan164 [35, 11]) ++ (plan165 [7]) ++ (plan166 [5])⟩,
  ⟨⟨6,7,0⟩,4,296897,0,60,(plan137 [1, 9]) ++ (plan136 [7]) ++ (plan139 [11, 3]) ++ (plan138 [13, 5])⟩,
  ⟨⟨6,7,1⟩,4,17239105,0,60,(plan159 [3, 11]) ++ (plan157 [7]) ++ (plan156 [5, 13]) ++ (plan158 [1, 9])⟩,
  ⟨⟨6,7,2⟩,4,140709,0,20,(plan153 [5]) ++ (plan155 [1]) ++ (plan152 [15]) ++ (plan154 [3])⟩,
  ⟨⟨6,7,3⟩,4,6735,1,4,(plan186 [3]) ++ (plan151 [15])⟩,
  ⟨⟨6,7,4⟩,4,4539,0,10,(plan149 [1]) ++ (plan147 [3]) ++ (plan150 [5]) ++ (plan148 [15])⟩,
  ⟨⟨6,7,5⟩,4,5569557,0,60,(plan145 [3, 11]) ++ (plan144 [7]) ++ (plan146 [1, 9]) ++ (plan143 [13, 5])⟩,
  ⟨⟨6,7,6⟩,4,9797601,0,60,(plan142 [1, 9, 273, 33]) ++ (plan141 [7, 39, 63, 15])⟩,
  ⟨⟨6,7,7⟩,4,9809,0,6,(plan140 [7, 55])⟩]

def leaves11 : List Leaf := [
  ⟨⟨0,1,1⟩,1,1087,0,180,(trials 3 (.stop ⟨false,1087,1,0⟩) [3, 5, 1, 7, 9, 21, 15, 11])⟩,
  ⟨⟨0,0,1⟩,2,2369665,1,1201,(plan190 [3, 7, 11, 15]) ++ (plan191 [1, 5, 21, 9, 33, 45])⟩,
  ⟨⟨0,0,3⟩,2,2369665,1,1201,(plan191 [3, 15, 7, 11, 35]) ++ (plan190 [1, 5, 9, 45, 21])⟩,
  ⟨⟨0,1,0⟩,2,2369665,1,1201,(plan190 [3, 7, 11, 15]) ++ (plan191 [1, 5, 21, 9, 33, 45])⟩,
  ⟨⟨0,1,2⟩,2,2365313,1,4345,(plan192 [3, 63, 7, 11, 15, 35, 55]) ++ (plan193 [1, 5, 9, 21, 33, 45])⟩,
  ⟨⟨0,2,1⟩,2,2365313,1,4345,(plan192 [3, 63, 7, 11, 15, 35, 55]) ++ (plan193 [1, 5, 9, 21, 33, 45])⟩,
  ⟨⟨0,2,3⟩,2,2365313,1,4345,(plan192 [5, 9, 1, 21, 33, 45]) ++ (plan193 [3, 11, 7, 15, 35, 55, 99, 63])⟩,
  ⟨⟨0,3,0⟩,2,2369665,1,1201,(plan191 [3, 15, 7, 11, 35]) ++ (plan190 [1, 5, 9, 45, 21])⟩,
  ⟨⟨0,3,2⟩,2,2365313,1,4345,(plan192 [5, 9, 1, 21, 33, 45]) ++ (plan193 [3, 11, 7, 15, 35, 55, 99, 63])⟩]

def leaves12 : List Leaf := [
  ⟨⟨0,1,1⟩,1,47,0,11,(trials 3 (.stop ⟨true,47,0,0⟩) [1, 3, 5, 7])⟩,
  ⟨⟨0,0,1⟩,2,685,0,8,(plan194 [1, 5])⟩,
  ⟨⟨0,0,3⟩,2,685,0,8,(plan195 [5, 1])⟩,
  ⟨⟨0,1,0⟩,2,685,0,8,(plan194 [1, 5])⟩,
  ⟨⟨0,1,2⟩,2,1249,0,12,(plan51 [3]) ++ (plan50 [1, 5])⟩,
  ⟨⟨0,2,1⟩,2,1249,0,12,(plan51 [3]) ++ (plan50 [1, 5])⟩,
  ⟨⟨0,2,3⟩,2,1249,0,12,(plan51 [1, 9, 5]) ++ (plan50 [3])⟩,
  ⟨⟨0,3,0⟩,2,685,0,8,(plan195 [5, 1])⟩,
  ⟨⟨0,3,2⟩,2,1249,0,12,(plan51 [1, 9, 5]) ++ (plan50 [3])⟩]

def leaves13 : List Leaf := [
  ⟨⟨0,1,0⟩,1,16639,0,90,(trials 3 (.stop ⟨false,16639,0,0⟩) [1, 3, 5, 7])⟩,
  ⟨⟨0,0,1⟩,2,138494465,1,4417,(plan197 [3, 7, 15, 11, 35, 55]) ++ (plan198 [1, 33, 9, 5, 21, 45])⟩,
  ⟨⟨0,0,3⟩,2,138494465,1,4417,(plan198 [3, 7, 35, 15, 11]) ++ (plan197 [1, 5, 9, 33, 21, 45])⟩,
  ⟨⟨0,1,1⟩,2,46164651,1,49141,(plan199 [3, 15, 7, 11, 35, 55, 99, 63]) ++ (plan200 [1, 5, 9, 33, 21, 45, 77, 105])⟩,
  ⟨⟨0,1,3⟩,2,138461185,1,199,(plan201 [7, 3, 11, 15]) ++ (plan202 [1, 5, 9, 33])⟩,
  ⟨⟨0,2,1⟩,2,138460673,1,129205,(plan203 [3, 7, 15, 11, 35, 55, 63]) ++ (plan204 [1, 5, 9, 33, 21, 105, 45, 77, 165])⟩,
  ⟨⟨0,2,3⟩,2,138460673,1,129205,(plan204 [11, 7, 3, 15, 35, 55, 63, 99]) ++ (plan203 [1, 5, 9, 21, 33, 77, 45, 105, 385, 165])⟩,
  ⟨⟨0,3,1⟩,2,138461185,1,199,(plan201 [5, 9, 1, 21]) ++ (plan202 [3, 15, 7, 11])⟩,
  ⟨⟨0,3,3⟩,2,46164651,1,49141,(plan199 [5, 1, 9, 33, 21, 105, 45, 77]) ++ (plan200 [3, 7, 11, 15, 35, 63, 55])⟩]

def leaves14 : List Leaf := [
  ⟨⟨0,0,1⟩,2,685,0,8,(plan194 [1, 5])⟩,
  ⟨⟨0,0,3⟩,2,685,0,8,(plan195 [5, 1])⟩,
  ⟨⟨0,1,0⟩,2,4481,1,13,(plan205 [3, 7]) ++ (plan206 [1, 5, 9])⟩,
  ⟨⟨0,1,1⟩,2,1131,0,6,(plan207 [3]) ++ (plan208 [9, 1])⟩,
  ⟨⟨0,1,3⟩,2,1345,0,66,(plan46 [5, 9, 1, 21, 33]) ++ (plan47 [3, 7, 11])⟩,
  ⟨⟨0,2,1⟩,2,1313,0,20,(plan42 [7, 3, 11]) ++ (plan43 [5, 1])⟩,
  ⟨⟨0,2,3⟩,2,1313,0,20,(plan42 [1, 5]) ++ (plan43 [3, 7])⟩,
  ⟨⟨0,3,0⟩,2,4481,1,13,(plan206 [7, 3, 11]) ++ (plan205 [1, 5])⟩,
  ⟨⟨0,3,1⟩,2,1345,0,66,(plan47 [1, 5, 21, 33, 9]) ++ (plan46 [3, 7, 11])⟩,
  ⟨⟨0,3,3⟩,2,1131,0,6,(plan207 [1, 5]) ++ (plan208 [7, 3])⟩,
  ⟨⟨0,1,2⟩,4,100019869,1,2101,(plan209 [11, 3]) ++ (plan210 [1, 9]) ++ (plan211 [7, 15]) ++ (plan212 [5, 21])⟩,
  ⟨⟨0,1,6⟩,4,207631013,1,3037,(plan213 [3, 11, 35]) ++ (plan214 [1, 9, 33]) ++ (plan215 [5, 21, 45]) ++ (plan216 [7, 15])⟩,
  ⟨⟨0,3,2⟩,4,207631013,1,3037,(plan214 [3, 11, 35]) ++ (plan213 [1, 9, 33, 105]) ++ (plan216 [5, 45, 21]) ++ (plan215 [7, 15])⟩,
  ⟨⟨0,3,6⟩,4,100019869,1,2101,(plan210 [3, 11]) ++ (plan209 [1, 9, 33]) ++ (plan211 [5, 21]) ++ (plan212 [7, 15])⟩,
  ⟨⟨0,5,2⟩,4,100019869,1,2101,(plan211 [3, 11]) ++ (plan212 [1, 9]) ++ (plan209 [7, 15]) ++ (plan210 [5, 21])⟩,
  ⟨⟨0,5,6⟩,4,207631013,1,3037,(plan214 [5, 21, 45]) ++ (plan215 [1, 9, 33]) ++ (plan213 [7, 15]) ++ (plan216 [3, 11, 35])⟩,
  ⟨⟨0,7,2⟩,4,207631013,1,3037,(plan215 [3, 11, 35]) ++ (plan216 [1, 9, 33]) ++ (plan214 [7, 15, 63]) ++ (plan213 [5, 21, 45])⟩,
  ⟨⟨0,7,6⟩,4,100019869,1,2101,(plan209 [5, 21]) ++ (plan211 [1, 9, 33]) ++ (plan210 [7, 15]) ++ (plan212 [3, 11, 35])⟩]

def leaves15 : List Leaf := [
  ⟨⟨0,0,1⟩,1,959,0,8,(trials 3 (.stop ⟨true,959,0,0⟩) [1, 3, 5])⟩,
  ⟨⟨0,1,0⟩,1,205,0,4,(plan218 [1])⟩,
  ⟨⟨0,1,1⟩,1,1023,0,4,(trials 3 (.stop ⟨true,1023,0,0⟩) [1])⟩]

def leaves16 : List Leaf := [
  ⟨⟨0,0,1⟩,1,33,0,4,(plan40 [1, 3])⟩,
  ⟨⟨0,1,0⟩,1,33,0,4,(plan40 [1, 3])⟩,
  ⟨⟨0,1,1⟩,1,223,0,36,(trials 3 (.stop ⟨true,223,0,0⟩) [3, 1, 7, 5])⟩]

def leaves17 : List Leaf := [
  ⟨⟨0,0,1⟩,1,65,0,2,(trials 3 (.stop ⟨false,65,9,0⟩) [1])⟩,
  ⟨⟨0,1,0⟩,1,65,0,2,(trials 3 (.stop ⟨false,65,9,0⟩) [1])⟩,
  ⟨⟨0,1,1⟩,1,16639,0,90,(trials 3 (.stop ⟨false,16639,1,0⟩) [1, 3, 5, 7])⟩]

def leaves18 : List Leaf := [
  ⟨⟨0,0,1⟩,1,65,0,2,(plan222 [1])⟩,
  ⟨⟨0,1,0⟩,1,65,0,2,(plan222 [1])⟩,
  ⟨⟨0,1,1⟩,2,4481,1,13,(plan205 [3, 7]) ++ (plan206 [1, 5, 9])⟩,
  ⟨⟨0,1,3⟩,2,65,0,2,(plan222 [1])⟩,
  ⟨⟨0,3,1⟩,2,65,0,2,(plan222 [1])⟩,
  ⟨⟨0,3,3⟩,2,4481,1,13,(plan206 [7, 3, 11]) ++ (plan205 [1, 5])⟩]

def leaves19 : List Leaf := [
  ⟨⟨0,0,1⟩,1,65,0,2,(plan222 [1])⟩,
  ⟨⟨0,1,0⟩,1,65,0,2,(plan222 [1])⟩,
  ⟨⟨0,1,1⟩,1,959,0,8,(trials 3 (.stop ⟨true,959,0,0⟩) [1, 3, 5])⟩]

def leaves20 : List Leaf := [
  ⟨⟨0,0,1⟩,1,205,0,4,(plan218 [1])⟩,
  ⟨⟨0,1,0⟩,1,263167,0,20966,(trials 3 (.stop ⟨false,263167,0,0⟩) [9, 1, 21, 3, 11, 15, 5, 7, 45, 77, 105, 35, 99, 33, 63, 55])⟩,
  ⟨⟨0,1,1⟩,1,1023,0,4,(trials 3 (.stop ⟨false,1023,0,0⟩) [1])⟩]

def leaves21 : List Leaf := [
  ⟨⟨0,0,1⟩,1,33,0,4,(plan40 [1, 3])⟩,
  ⟨⟨0,1,1⟩,1,31,0,4,(plan10 [3, 1])⟩,
  ⟨⟨0,1,0⟩,2,67073,2,132,(plan225 [3, 7, 15, 11]) ++ (plan226 [1, 9, 5, 21, 77])⟩,
  ⟨⟨0,1,2⟩,2,205,0,4,(plan44 [1]) ++ (plan45 [7, 3])⟩,
  ⟨⟨0,3,0⟩,2,67073,2,132,(plan225 [9, 1, 5, 77, 21]) ++ (plan226 [3, 7, 11, 15])⟩,
  ⟨⟨0,3,2⟩,2,205,0,4,(plan44 [7, 3]) ++ (plan45 [1])⟩]

def leaves22 : List Leaf := [
  ⟨⟨0,0,1⟩,1,16127,0,1220,(trials 3 (.stop ⟨true,16127,0,0⟩) [5, 3, 21, 15, 1, 7, 9, 11, 33, 35, 77])⟩,
  ⟨⟨0,1,0⟩,1,16385,0,3,(trials 3 (.stop ⟨false,16385,0,0⟩) [1])⟩,
  ⟨⟨0,1,1⟩,1,16383,0,3,(trials 3 (.stop ⟨true,16383,0,0⟩) [1])⟩]

def leaves23 : List Leaf := [
  ⟨⟨0,0,1⟩,1,129,0,3,(plan230 [3, 5, 1])⟩,
  ⟨⟨0,1,0⟩,1,129,0,3,(plan230 [3, 5, 1])⟩,
  ⟨⟨0,1,1⟩,1,3967,0,660,(trials 3 (.stop ⟨true,3967,0,0⟩) [1, 9, 5, 3, 7, 11, 15, 21, 33, 55])⟩]

def leaves24 : List Leaf := [
  ⟨⟨0,0,1⟩,1,205,0,4,(trials 3 (.stop ⟨false,1025,13,0⟩) [1])⟩,
  ⟨⟨0,1,0⟩,1,205,0,4,(trials 3 (.stop ⟨false,1025,13,0⟩) [1])⟩,
  ⟨⟨0,1,1⟩,1,4198399,0,2900,(trials 3 (.stop ⟨false,4198399,1,0⟩) [1, 3, 7, 5, 9, 15, 11, 21, 33, 63, 35, 45])⟩]

def leaves25 : List Leaf := [
  ⟨⟨0,0,1⟩,1,205,0,4,(plan218 [1])⟩,
  ⟨⟨0,1,0⟩,1,205,0,4,(plan218 [1])⟩,
  ⟨⟨0,1,1⟩,2,1054721,2,206,(plan234 [9, 1, 5]) ++ (plan235 [3, 11, 7, 35, 15, 63])⟩,
  ⟨⟨0,1,3⟩,2,205,0,4,(plan218 [1])⟩,
  ⟨⟨0,3,1⟩,2,205,0,4,(plan218 [1])⟩,
  ⟨⟨0,3,3⟩,2,1054721,2,206,(plan234 [3, 7, 11, 63, 15]) ++ (plan235 [5, 1, 9, 21])⟩]

def leaves26 : List Leaf := [
  ⟨⟨0,0,1⟩,1,205,0,4,(plan218 [1])⟩,
  ⟨⟨0,1,0⟩,1,205,0,4,(plan218 [1])⟩,
  ⟨⟨0,1,1⟩,1,261119,0,70,(trials 3 (.stop ⟨true,261119,0,0⟩) [1, 5, 9, 3, 7, 11])⟩]

def leaves27 : List Leaf := [
  ⟨⟨0,0,1⟩,1,16385,0,3,(trials 3 (.stop ⟨false,16385,0,0⟩) [1])⟩,
  ⟨⟨0,1,0⟩,1,9589321,0,3720,(trials 3 (.stop ⟨false,67125247,0,0⟩) [1, 9, 5, 3, 7, 15, 11, 33, 21, 35])⟩,
  ⟨⟨0,1,1⟩,1,16383,0,3,(trials 3 (.stop ⟨false,16383,0,0⟩) [1])⟩]

def leaves28 : List Leaf := [
  ⟨⟨0,0,1⟩,1,129,0,3,(plan230 [3, 5, 1])⟩,
  ⟨⟨0,1,1⟩,1,127,0,3,(trials 3 (.stop ⟨true,127,0,0⟩) [1, 3])⟩,
  ⟨⟨0,1,0⟩,2,16801793,5,881,(plan240 [3, 7, 11, 15]) ++ (plan241 [1, 21, 5, 9])⟩,
  ⟨⟨0,1,2⟩,2,16385,1,4,(plan242 [3]) ++ (plan243 [9, 1])⟩,
  ⟨⟨0,3,0⟩,2,16801793,5,881,(plan241 [3, 7, 11, 15, 35]) ++ (plan240 [1, 5, 9, 21])⟩,
  ⟨⟨0,3,2⟩,2,16385,1,4,(plan242 [9, 1]) ++ (plan243 [3])⟩]

def leaves29 : List Leaf := [
  ⟨⟨0,0,1⟩,1,4190207,0,420,(trials 3 (.stop ⟨true,4190207,0,0⟩) [3, 5, 1, 7, 9, 11, 33, 21, 15])⟩,
  ⟨⟨0,1,0⟩,1,4194305,0,10,(trials 3 (.stop ⟨false,4194305,0,0⟩) [1])⟩,
  ⟨⟨0,1,1⟩,1,4194303,0,10,(trials 3 (.stop ⟨true,4194303,0,0⟩) [1])⟩]

def leaves30 : List Leaf := [
  ⟨⟨0,0,1⟩,1,2049,0,10,(trials 3 (.stop ⟨false,2049,0,0⟩) [1, 3, 7])⟩,
  ⟨⟨0,1,0⟩,1,2049,0,10,(trials 3 (.stop ⟨false,2049,0,0⟩) [1, 3, 7])⟩,
  ⟨⟨0,1,1⟩,1,1046527,0,6708,(trials 3 (.stop ⟨true,1046527,0,0⟩) [5, 1, 11, 3, 33, 7, 9, 15, 77, 21, 55, 35, 63, 105, 45])⟩]

def data : List (Row × List Leaf) := [
  (⟨1,-12,-7,3465,4,false⟩,leaves0),
  (⟨1,-6,-1,3465,4,false⟩,leaves1),
  (⟨1,-5,-5,3465,4,false⟩,leaves2),
  (⟨3,3,5,3465,4,false⟩,leaves3),
  (⟨3,3,9,3465,4,false⟩,leaves4),
  (⟨3,5,7,3465,4,false⟩,leaves5),
  (⟨5,6,7,3465,4,false⟩,leaves6),
  (⟨5,7,11,3465,4,false⟩,leaves7),
  (⟨5,12,13,3465,4,false⟩,leaves8),
  (⟨5,-5,-5,3465,4,false⟩,leaves9),
  (⟨0,1,5,45045,4,false⟩,leaves10),
  (⟨4,-7,-7,3465,3,true⟩,leaves11),
  (⟨4,5,5,3465,3,true⟩,leaves12),
  (⟨5,-8,5,3465,3,true⟩,leaves13),
  (⟨5,4,5,3465,3,true⟩,leaves14),
  (⟨5,5,10,3465,3,true⟩,leaves15),
  (⟨5,7,7,3465,3,true⟩,leaves16),
  (⟨6,-9,-9,3465,3,true⟩,leaves17),
  (⟨6,3,3,3465,3,true⟩,leaves18),
  (⟨6,9,9,3465,3,true⟩,leaves19),
  (⟨7,-10,7,3465,3,true⟩,leaves20),
  (⟨7,5,7,3465,3,true⟩,leaves21),
  (⟨7,7,14,3465,3,true⟩,leaves22),
  (⟨7,11,11,3465,3,true⟩,leaves23),
  (⟨10,-13,-13,3465,3,true⟩,leaves24),
  (⟨10,5,5,3465,3,true⟩,leaves25),
  (⟨10,17,17,3465,3,true⟩,leaves26),
  (⟨11,-14,11,3465,3,true⟩,leaves27),
  (⟨11,7,11,3465,3,true⟩,leaves28),
  (⟨11,11,22,3465,3,true⟩,leaves29),
  (⟨11,19,19,3465,3,true⟩,leaves30)]

def rows := data.map Prod.fst

end FourOnes.Character
end

/-! ## Verification of the character tests -/

section
namespace FourOnes.Character.Kernel
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def sign : ℕ → ℕ → ℕ → Bool → ℤ
  | 0, _, _, _ => 0
  | k+1, a, b, flip =>
    if b = 1 then (if flip then -1 else 1)
    else if a = 0 then 0
    else if a = 1 then (if flip then -1 else 1)
    else if a%2=0 then sign k (a/2) b (xor (b%8=3 ∨ b%8=5) flip)
    else sign k (b%a) a (xor (a%4=3 ∧ b%4=3) flip)

def sym (b : Den) (z : ℤ) (f : Factor) : ℤ :=
  if f.g = 1 then f.sign b else
    f.sign b * sign 180 (eval z b.p % f.g).toNat f.g false

def symbol (b : Den) (z : ℤ) : Plan → ℤ
  | .stop f => sym b z f
  | .step f a _ _ next => sym b z f * (flipSign a.r a.v b.r b.v * symbol a z next)

def hit (h L z k : ℕ) (t : Trial) :=
  decide (t.K ≤ t.d * 2^k) &&
    (symbol (den h) (z^t.d%L : ℕ) t.p == -1)

def walk (h L : ℕ) (ts : List Trial) (stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, z => z == stop
  | n+1, k, z =>
    if ts.any (hit h L z (min 6 k)) then walk h L ts stop n (k+1) (z*z%L) else false

def valid (s : Row) (f : Leaf) : Bool :=
  decide (f.h ∣ 4) && decide (f.offset < f.length) &&
    f.ts.all (Trial.ok s f.e f.h f.L)

def check (s : Row) (f : Leaf) : Bool :=
  valid s f && walk f.h f.L f.ts (state f.L (s.k₀+f.offset)) f.length s.k₀ (state f.L s.k₀)

def cover (s : Row) (fs : List Leaf) : Bool :=
  decide (1 ≤ s.k₀) &&
    (List.range 8).all fun i => (List.range 8).all fun j => (List.range 8).all fun l =>
      !(decide ((s.fixed → i=0) ∧ (i%2=1 ∨ j%2=1 ∨ l%2=1))) || covered fs ⟨i,j,l⟩

theorem sign_ok {k a b : ℕ} {flip : Bool} (hb : b%2=1)
    (h : sign k a b flip ≠ 0) :
    sign k a b flip = (if flip then -1 else 1) * jacobiSym (a:ℤ) b := by
  induction k generalizing a b flip with
  | zero => simp [sign] at h
  | succ k ih =>
    rw [sign] at h ⊢
    split at h <;> rename_i h1
    · simp [h1]
    rw [if_neg h1]
    split at h
    · contradiction
    rename_i ha
    rw [if_neg ha]
    split at h
    · rename_i h2
      subst a
      simp
    rename_i h2
    rw [if_neg h2]
    split at h
    · rename_i h3
      rw [if_pos h3,ih hb h,Int.natCast_ediv,Nat.cast_ofNat,
        ← jacobiSym.even_odd (show (a:ℤ)%2=0 by exact_mod_cast h3) hb]
      by_cases ht : b%8=3 ∨ b%8=5 <;> cases flip <;> simp [ht]
    · rename_i h3
      have ha' : a%2=1 := by omega
      rw [if_neg h3,ih ha' h,Int.natCast_emod, ← jacobiSym.mod_left,
        ← jacobiSym.quadratic_reciprocity_if ha' hb]
      by_cases ht : a%4=3 ∧ b%4=3 <;> cases flip <;> simp [ht]

theorem sym_ok {f : Factor} {L : ℕ} {b : Den} {z : ℤ}
    (hf : f.check L) (h : sym b z f ≠ 0) : sym b z f = f.sym b z := by
  simp only [Factor.check,Bool.and_eq_true,decide_eq_true_eq] at hf
  unfold sym at h ⊢
  unfold Factor.sym
  split
  · rename_i hg
    simp [hg]
  · rename_i hg
    rw [if_neg hg] at h
    rw [sign_ok hf.1 (right_ne_zero_of_mul h), Int.toNat_of_nonneg
        (Int.emod_nonneg _ (by exact_mod_cast (by omega : f.g ≠ 0))), ← jacobiSym.mod_left]
    simp

theorem symbol_ok {p : Plan} {K L : ℕ} {b : Den} {z : ℤ}
    (hp : p.check K L b) (h : symbol b z p ≠ 0) : symbol b z p = p.sym b z := by
  induction p generalizing b with
  | stop f => exact sym_ok hp h
  | step f a q w next ih =>
    simp only [Plan.check,Bool.and_eq_true] at hp
    rw [symbol] at h ⊢
    rw [Plan.sym,sym_ok hp.1.1.1 (left_ne_zero_of_mul h),
      ih hp.2 (right_ne_zero_of_mul (right_ne_zero_of_mul h))]

theorem hit_ok {s : Row} {e : Vec} {h L z k : ℕ} {t : Trial}
    (ht : t.ok s e h L) (hh : hit h L z k t) : t.hit h L z k := by
  simp only [Trial.ok,Bool.and_eq_true] at ht
  simp only [hit,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  simp only [Trial.hit,Bool.and_eq_true,decide_eq_true_eq]
  have hc : (WalkFast.power L z t.d : ℤ) ≡ ((z^t.d%L:ℕ):ℤ) [ZMOD L] := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    rw [Int.cast_natCast,Int.cast_natCast,WalkFast.power_spec,ZMod.natCast_mod,Nat.cast_pow]
  refine ⟨hh.1,?_⟩
  rw [Plan.congr hc ht.2,← symbol_ok ht.2 (by rw [hh.2]; decide),hh.2]

theorem walk_ok {s : Row} {e : Vec} {h L a b k n : ℕ} {ts : List Trial}
    (ht : ts.all (Trial.ok s e h L)) (hw : walk h L ts b n k a) :
    sweep h L ts b n k a := by
  induction n generalizing a k with
  | zero => exact hw
  | succ n ih =>
    rw [walk] at hw
    split at hw
    · rename_i hh
      obtain ⟨t,hm,hit⟩ := List.any_eq_true.mp hh
      rw [sweep,if_pos (List.any_eq_true.mpr ⟨t,hm,hit_ok (List.all_eq_true.mp ht _ hm) hit⟩)]
      exact ih hw
    · contradiction

theorem check_ok {s : Row} {f : Leaf} (h : check s f) : f.check s := by
  rw [check,Bool.and_eq_true] at h
  rw [Leaf.check,Bool.and_eq_true]
  refine ⟨h.1,?_⟩
  have hs := h.1
  rw [valid,Bool.and_eq_true] at hs
  exact walk_ok hs.2 h.2

theorem row_ok {s : Row} {fs : List Leaf} (ha : cover s fs)
    (hb : fs.all (Leaf.check s)) : s.check fs := by
  rw [cover,Bool.and_eq_true] at ha
  rw [Row.check,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨ha.1,hb⟩,ha.2⟩

theorem cons {α : Type} {a : α} {l : List α} {f : α → Bool}
    (ha : f a) (hb : l.all f) : (a :: l).all f := by
  simp [ha,hb]

theorem cons_checks {s : Row} {f : Leaf} {fs : List Leaf}
    (ha : check s f) (hb : fs.all (Leaf.check s)) : (f :: fs).all (Leaf.check s) :=
  cons (check_ok ha) hb

theorem checks {s : Row} {fs : List Leaf} (ha : fs.all (check s)) :
    fs.all (Leaf.check s) :=
  List.all_eq_true.mpr (fun _ hm => check_ok (List.all_eq_true.mp ha _ hm))

end FourOnes.Character.Kernel
end

section
namespace FourOnes.Character.Kernel
set_option maxHeartbeats 5000000

structure Pin where
  d : ℕ
  r : ℕ
  n : ℕ
  A : ℕ
  B : ℕ
  c : ℕ

def score (w : Pin) (b : Den) : Plan → ℤ
  | .stop f =>
    if f.g = w.n ∧ same b.p [(w.A:ℤ)-w.n,w.B] then
      f.sign b * sign 180 w.c w.n false else 0
  | .step f a _ _ p =>
    if f.g ∣ w.r then sym b 1 f * (flipSign a.r a.v b.r b.v * score w a p) else 0

def Pin.check (f : Leaf) (w : Pin) : Bool :=
  f.ts.any (fun t => t.d == w.d && decide (t.K ≤ t.d * 16) &&
    score w (den f.h) t.p == -1)

def Pin.matchAt (w : Pin) (z : ℕ) :=
  let T := z^w.d
  T%w.r == 1%w.r && OrbitSign.fast w.n ((w.A+w.B*T)%w.n) == OrbitSign.fast w.n w.c

def edge (es : List Pin) (z : ℕ) : Bool :=
  es.any (fun w => w.matchAt z)

def segment (L : ℕ) (es : List Pin) (b : ℕ) : ℕ → ℕ → Bool
  | 0, z => z == b
  | k+1, z => edge es z && segment L es b k (z*z%L)

theorem score_ok {w : Pin} {p : Plan} {b : Den} {z L K : ℕ}
    (hp : p.check K L b) (hw : w.matchAt z)
    (h : score w b p ≠ 0) : score w b p = p.sym b ((z^w.d : ℕ):ℤ) := by
  simp only [Pin.matchAt,Bool.and_eq_true,beq_iff_eq] at hw
  induction p generalizing b with
  | stop f =>
    rw [score] at h ⊢
    split at h
    · rename_i hl
      rw [if_pos hl,Plan.sym,Factor.sym,hl.1,same_eval hl.2]
      have hn : w.n%2=1 := by
        simp only [Plan.check,Factor.check,Bool.and_eq_true,decide_eq_true_eq] at hp
        exact hl.1 ▸ hp.1
      have he : jacobiSym (eval ((z^w.d:ℕ):ℤ) [(w.A:ℤ)-w.n,w.B]) w.n =
          jacobiSym (w.c:ℤ) w.n := by
        have ht := hw.2
        rw [OrbitSign.fast_eq,OrbitSign.fast_eq] at ht
        refine Eq.trans (jacobiSym.mod_left' (b:=w.n) ?_) ht
        apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
        simp only [eval,mul_zero,add_zero,Int.cast_natCast,ZMod.natCast_mod]
        push_cast
        rw [ZMod.natCast_self,sub_zero,mul_comm ((z:ZMod w.n)^w.d)]
      rw [he,sign_ok hn (right_ne_zero_of_mul h)]
      simp
    · contradiction
  | step f a m q p ih =>
    simp only [Plan.check,Bool.and_eq_true] at hp
    rw [score] at h ⊢
    split at h
    · rename_i hd
      have he : ((z^w.d:ℕ):ℤ) ≡ 1 [ZMOD f.g] := by
        have hg := (show Nat.ModEq w.r (z^w.d) 1 from hw.1).of_dvd hd
        exact_mod_cast Int.natCast_modEq_iff.mpr hg
      have hf : f.sym b ((z^w.d:ℕ):ℤ) = f.sym b 1 := by
        rw [Factor.sym,Factor.sym,jacobiSym.mod_left' (eval_congr he b.p)]
      rw [if_pos hd,Plan.sym,hf,sym_ok hp.1.1.1 (left_ne_zero_of_mul h),
        ih hp.2 (right_ne_zero_of_mul (right_ne_zero_of_mul h))]
    · contradiction

theorem edge_ok {s : Row} {f : Leaf} {z k : ℕ} {es : List Pin}
    (hv : valid s f) (he : es.all (Pin.check f)) (hk : 4 ≤ k)
    (h : edge es z) : f.ts.any (Trial.hit f.h f.L z (min 6 k)) := by
  obtain ⟨w,hm,h⟩ := List.any_eq_true.mp h
  ·
    obtain ⟨u,hu,hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp he w hm)
    refine List.any_eq_true.mpr ⟨u,hu,?_⟩
    rw [valid,Bool.and_eq_true] at hv
    have ht := List.all_eq_true.mp hv.2 u hu
    simp only [Trial.ok,Bool.and_eq_true] at ht
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hs
    simp only [Trial.hit,Bool.and_eq_true,decide_eq_true_eq]
    have hc : (WalkFast.power f.L z u.d : ℤ) ≡ ((z^w.d:ℕ):ℤ) [ZMOD f.L] := by
      apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
      rw [Int.cast_natCast,Int.cast_natCast,WalkFast.power_spec,Nat.cast_pow,hs.1.1]
    have hm : (16:ℕ) ≤ 2^(min 6 k) :=
      Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 4 ≤ min 6 k)
    rw [Plan.congr hc ht.2,← score_ok ht.2 h (by rw [hs.2]; decide)]
    exact ⟨hs.1.2.trans (Nat.mul_le_mul_left _ hm),hs.2⟩

def Path (L : ℕ) (es : List Pin) (a b size : ℕ) : Prop :=
  ∀ (s : Row) (f : Leaf), f.L = L → valid s f → es.all (Pin.check f) →
  ∀ k : ℕ, 4 ≤ k → ∀ n stop : ℕ, sweep f.h L f.ts stop n (k+size) b →
    sweep f.h L f.ts stop (size+n) k a

theorem Path.join {L : ℕ} {es : List Pin} {a b c i j : ℕ}
    (p : Path L es a b i) (q : Path L es b c j) : Path L es a c (i+j) := by
  intro s f hl hv he k hk n stop hs
  rw [← Nat.add_assoc] at hs
  rw [Nat.add_assoc]
  exact p s f hl hv he k hk _ stop (q s f hl hv he _ (by omega) _ stop hs)

theorem segment_ok {L : ℕ} {es : List Pin} {a b size : ℕ}
    (h : segment L es b size a) : Path L es a b size := by
  induction size generalizing a with
  | zero =>
    rw [segment,beq_iff_eq] at h
    intro s f hl hv he k hk n stop hs
    simpa only [h,Nat.zero_add,Nat.add_zero] using hs
  | succ m ih =>
    rw [segment,Bool.and_eq_true] at h
    intro s f hl hv he k hk n stop hs
    subst L
    rw [show m.succ+n = m+n+1 by omega,sweep,if_pos (edge_ok hv he hk h.1)]
    rw [show k+m.succ=k+1+m by omega] at hs
    exact ih h.2 s f rfl hv he (k+1) (by omega) _ stop hs

theorem leaf_ok {L a b n : ℕ} {es : List Pin}
    {s : Row} {f : Leaf} (hp : Path L es a b n)
    (hc : valid s f && es.all (Pin.check f) && decide (f.L=L ∧
      f.length=n+1 ∧ 4 ≤ s.k₀+1 ∧ b = state f.L (s.k₀+f.offset)) &&
      walk f.h f.L f.ts a 1 s.k₀ (state f.L s.k₀)) : f.check s := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hv,he⟩,hl,hn,hk,hb⟩,hw⟩ := hc
  subst L b
  rw [Leaf.check,Bool.and_eq_true]
  refine ⟨hv,?_⟩
  rw [hn]
  rw [walk] at hw
  split at hw
  · rename_i hh
    rw [walk,beq_iff_eq] at hw
    subst a
    have ht := hv
    rw [valid,Bool.and_eq_true] at ht
    obtain ⟨u,hu,hh⟩ := List.any_eq_true.mp hh
    rw [sweep,if_pos (List.any_eq_true.mpr
      ⟨u,hu,hit_ok (List.all_eq_true.mp ht.2 _ hu) hh⟩)]
    exact hp s f rfl hv he _ hk 0 _ (by rw [sweep,beq_iff_eq])
  · contradiction

end FourOnes.Character.Kernel
end

section
namespace FourOnes.Character.Kernel
set_option maxHeartbeats 40000000
set_option maxRecDepth 32000

private def group (s : Row) (fs : List Leaf) (i : ℕ) :=
  (List.range 8).all fun j => (List.range 8).all fun l =>
    !(decide ((s.fixed → i=0) ∧ (i%2=1 ∨ j%2=1 ∨ l%2=1))) || covered fs ⟨i,j,l⟩

private def proofData82 : PLift (Row.check ⟨1,-6,-1,3465,4,false⟩ leaves1) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row1 : Row.check ⟨1,-6,-1,3465,4,false⟩ leaves1 := proofData82.down

private def proofData83 : PLift (Row.check ⟨1,-5,-5,3465,4,false⟩ leaves2) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row2 : Row.check ⟨1,-5,-5,3465,4,false⟩ leaves2 := proofData83.down

private def proofData84 : PLift (Row.check ⟨3,3,5,3465,4,false⟩ leaves3) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row3 : Row.check ⟨3,3,5,3465,4,false⟩ leaves3 := proofData84.down

private def proofData85 : PLift (Row.check ⟨3,3,9,3465,4,false⟩ leaves4) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row4 : Row.check ⟨3,3,9,3465,4,false⟩ leaves4 := proofData85.down

private def proofData86 : PLift (Row.check ⟨3,5,7,3465,4,false⟩ leaves5) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row5 : Row.check ⟨3,5,7,3465,4,false⟩ leaves5 := proofData86.down

private def proofData87 : PLift (Row.check ⟨5,6,7,3465,4,false⟩ leaves6) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row6 : Row.check ⟨5,6,7,3465,4,false⟩ leaves6 := proofData87.down

private def proofData88 : PLift (Row.check ⟨5,7,11,3465,4,false⟩ leaves7) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row7 : Row.check ⟨5,7,11,3465,4,false⟩ leaves7 := proofData88.down

private def proofData89 : PLift (Row.check ⟨5,-5,-5,3465,4,false⟩ leaves9) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row9 : Row.check ⟨5,-5,-5,3465,4,false⟩ leaves9 := proofData89.down

private def proofData1 : PLift (group ⟨0,1,5,45045,4,false⟩ leaves10 0 = true) := ⟨by decide +kernel⟩
private theorem part0 : group ⟨0,1,5,45045,4,false⟩ leaves10 0 = true := proofData1.down

private def proofData2 : PLift (group ⟨0,1,5,45045,4,false⟩ leaves10 1 = true) := ⟨by decide +kernel⟩
private theorem part1 : group ⟨0,1,5,45045,4,false⟩ leaves10 1 = true := proofData2.down

private def proofData3 : PLift (group ⟨0,1,5,45045,4,false⟩ leaves10 2 = true) := ⟨by decide +kernel⟩
private theorem part2 : group ⟨0,1,5,45045,4,false⟩ leaves10 2 = true := proofData3.down

private def proofData4 : PLift (group ⟨0,1,5,45045,4,false⟩ leaves10 3 = true) := ⟨by decide +kernel⟩
private theorem part3 : group ⟨0,1,5,45045,4,false⟩ leaves10 3 = true := proofData4.down

private def proofData5 : PLift (group ⟨0,1,5,45045,4,false⟩ leaves10 4 = true) := ⟨by decide +kernel⟩
private theorem part4 : group ⟨0,1,5,45045,4,false⟩ leaves10 4 = true := proofData5.down

private def proofData6 : PLift (group ⟨0,1,5,45045,4,false⟩ leaves10 5 = true) := ⟨by decide +kernel⟩
private theorem part5 : group ⟨0,1,5,45045,4,false⟩ leaves10 5 = true := proofData6.down

private def proofData7 : PLift (group ⟨0,1,5,45045,4,false⟩ leaves10 6 = true) := ⟨by decide +kernel⟩
private theorem part6 : group ⟨0,1,5,45045,4,false⟩ leaves10 6 = true := proofData7.down

private def proofData8 : PLift (group ⟨0,1,5,45045,4,false⟩ leaves10 7 = true) := ⟨by decide +kernel⟩
private theorem part7 : group ⟨0,1,5,45045,4,false⟩ leaves10 7 = true := proofData8.down

private theorem cover10 : cover ⟨0,1,5,45045,4,false⟩ leaves10 := by
  rw [cover,Bool.and_eq_true]
  refine ⟨by decide,?_⟩
  change ([0,1,2,3,4,5,6,7]:List ℕ).all (group ⟨0,1,5,45045,4,false⟩ leaves10) = true
  refine cons part0 ?_
  refine cons part1 ?_
  refine cons part2 ?_
  refine cons part3 ?_
  refine cons part4 ?_
  refine cons part5 ?_
  refine cons part6 ?_
  refine cons part7 ?_
  rfl

private def es10_53 : List Pin := [
  ⟨3,1,231241,231660,58,1⟩,
  ⟨1,1,231241,231660,960,1⟩,
  ⟨9,1,231241,231660,960,1⟩,
  ⟨33,1,231241,231660,960,1⟩,
  ⟨11,1,231241,231660,58,1⟩,
  ⟨15,1,231241,230822,58,1⟩,
  ⟨35,1,231241,231660,58,1⟩,
  ⟨7,1,231241,230822,58,1⟩,
  ⟨5,1,231241,230822,960,1⟩]

set_option maxHeartbeats 200000000 in
private def block10_53_0 : PLift (Path 231241 es10_53 128203 65536 459) := ⟨segment_ok (by decide +kernel)⟩

private theorem path10_53 : Path 231241 es10_53 128203 65536 459 :=
  block10_53_0.down

theorem leaf10_53 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[53]'(by decide +kernel)) :=
  leaf_ok path10_53 (by decide +kernel)

private def es10_69 : List Pin := [
  ⟨3,1,231241,230822,58,1⟩,
  ⟨11,1,231241,230822,58,1⟩,
  ⟨9,1,231241,230822,960,1⟩,
  ⟨1,1,231241,230822,960,1⟩,
  ⟨5,1,231241,231660,960,1⟩,
  ⟨21,1,231241,231660,960,1⟩,
  ⟨45,1,231241,231660,960,1⟩,
  ⟨13,1,231241,231660,960,1⟩,
  ⟨15,1,231241,231660,58,1⟩]

set_option maxHeartbeats 200000000 in
private def block10_69_0 : PLift (Path 231241 es10_69 128203 65536 459) := ⟨segment_ok (by decide +kernel)⟩

private theorem path10_69 : Path 231241 es10_69 128203 65536 459 :=
  block10_69_0.down

theorem leaf10_69 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[69]'(by decide +kernel)) :=
  leaf_ok path10_69 (by decide +kernel)

private def es10_77 : List Pin := [
  ⟨21,1,231241,230822,58,1⟩,
  ⟨5,1,231241,230822,58,1⟩,
  ⟨1,1,231241,231660,58,1⟩,
  ⟨9,1,231241,231660,58,1⟩,
  ⟨3,1,231241,231660,960,1⟩,
  ⟨7,1,231241,230822,960,1⟩,
  ⟨11,1,231241,231660,960,1⟩]

set_option maxHeartbeats 200000000 in
private def block10_77_0 : PLift (Path 231241 es10_77 128203 65536 459) := ⟨segment_ok (by decide +kernel)⟩

private theorem path10_77 : Path 231241 es10_77 128203 65536 459 :=
  block10_77_0.down

theorem leaf10_77 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[77]'(by decide +kernel)) :=
  leaf_ok path10_77 (by decide +kernel)

private def es10_93 : List Pin := [
  ⟨35,1,231241,230822,960,1⟩,
  ⟨1,1,231241,230822,58,1⟩,
  ⟨11,1,231241,230822,960,1⟩,
  ⟨33,1,231241,230822,58,1⟩,
  ⟨3,1,231241,230822,960,1⟩,
  ⟨9,1,231241,230822,58,1⟩,
  ⟨13,1,231241,231660,58,1⟩,
  ⟨5,1,231241,231660,58,1⟩]

set_option maxHeartbeats 200000000 in
private def block10_93_0 : PLift (Path 231241 es10_93 128203 65536 459) := ⟨segment_ok (by decide +kernel)⟩

private theorem path10_93 : Path 231241 es10_93 128203 65536 459 :=
  block10_93_0.down

theorem leaf10_93 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[93]'(by decide +kernel)) :=
  leaf_ok path10_93 (by decide +kernel)

private theorem leaf10_0 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[0]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_1 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[1]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_2 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[2]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_3 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[3]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_4 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[4]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_5 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[5]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_6 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[6]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_7 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[7]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_8 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[8]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_9 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[9]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_10 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[10]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_11 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[11]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_12 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[12]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_13 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[13]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_14 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[14]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_15 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[15]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_16 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[16]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_17 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[17]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_18 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[18]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_19 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[19]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_20 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[20]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_21 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[21]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_22 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[22]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_23 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[23]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_24 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[24]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_25 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[25]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_26 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[26]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_27 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[27]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_28 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[28]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_29 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[29]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_30 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[30]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_31 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[31]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_32 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[32]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_33 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[33]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_34 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[34]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_35 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[35]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_36 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[36]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_37 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[37]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_38 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[38]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_39 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[39]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_40 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[40]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_41 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[41]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_42 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[42]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_43 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[43]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_44 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[44]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_45 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[45]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_46 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[46]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_47 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[47]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_48 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[48]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_49 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[49]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_50 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[50]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_51 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[51]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_52 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[52]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_54 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[54]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_55 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[55]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_56 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[56]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_57 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[57]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_58 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[58]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_59 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[59]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_60 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[60]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_61 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[61]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_62 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[62]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_63 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[63]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_64 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[64]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_65 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[65]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_66 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[66]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_67 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[67]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_68 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[68]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_70 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[70]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_71 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[71]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_72 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[72]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_73 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[73]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_74 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[74]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_75 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[75]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_76 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[76]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_78 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[78]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_79 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[79]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_80 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[80]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_81 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[81]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_82 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[82]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_83 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[83]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_84 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[84]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_85 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[85]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_86 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[86]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_87 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[87]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_88 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[88]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_89 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[89]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_90 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[90]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_91 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[91]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_92 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[92]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_94 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[94]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_95 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[95]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_96 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[96]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_97 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[97]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_98 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[98]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_99 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[99]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_100 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[100]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_101 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[101]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_102 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[102]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_103 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[103]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

private theorem leaf10_104 : Leaf.check ⟨0,1,5,45045,4,false⟩ (leaves10[104]'(by decide +kernel)) :=
  check_ok (by decide +kernel)

theorem row10 : Row.check ⟨0,1,5,45045,4,false⟩ leaves10 := by
  refine row_ok cover10 ?_
  unfold leaves10
  refine cons leaf10_0 ?_
  refine cons leaf10_1 ?_
  refine cons leaf10_2 ?_
  refine cons leaf10_3 ?_
  refine cons leaf10_4 ?_
  refine cons leaf10_5 ?_
  refine cons leaf10_6 ?_
  refine cons leaf10_7 ?_
  refine cons leaf10_8 ?_
  refine cons leaf10_9 ?_
  refine cons leaf10_10 ?_
  refine cons leaf10_11 ?_
  refine cons leaf10_12 ?_
  refine cons leaf10_13 ?_
  refine cons leaf10_14 ?_
  refine cons leaf10_15 ?_
  refine cons leaf10_16 ?_
  refine cons leaf10_17 ?_
  refine cons leaf10_18 ?_
  refine cons leaf10_19 ?_
  refine cons leaf10_20 ?_
  refine cons leaf10_21 ?_
  refine cons leaf10_22 ?_
  refine cons leaf10_23 ?_
  refine cons leaf10_24 ?_
  refine cons leaf10_25 ?_
  refine cons leaf10_26 ?_
  refine cons leaf10_27 ?_
  refine cons leaf10_28 ?_
  refine cons leaf10_29 ?_
  refine cons leaf10_30 ?_
  refine cons leaf10_31 ?_
  refine cons leaf10_32 ?_
  refine cons leaf10_33 ?_
  refine cons leaf10_34 ?_
  refine cons leaf10_35 ?_
  refine cons leaf10_36 ?_
  refine cons leaf10_37 ?_
  refine cons leaf10_38 ?_
  refine cons leaf10_39 ?_
  refine cons leaf10_40 ?_
  refine cons leaf10_41 ?_
  refine cons leaf10_42 ?_
  refine cons leaf10_43 ?_
  refine cons leaf10_44 ?_
  refine cons leaf10_45 ?_
  refine cons leaf10_46 ?_
  refine cons leaf10_47 ?_
  refine cons leaf10_48 ?_
  refine cons leaf10_49 ?_
  refine cons leaf10_50 ?_
  refine cons leaf10_51 ?_
  refine cons leaf10_52 ?_
  refine cons leaf10_53 ?_
  refine cons leaf10_54 ?_
  refine cons leaf10_55 ?_
  refine cons leaf10_56 ?_
  refine cons leaf10_57 ?_
  refine cons leaf10_58 ?_
  refine cons leaf10_59 ?_
  refine cons leaf10_60 ?_
  refine cons leaf10_61 ?_
  refine cons leaf10_62 ?_
  refine cons leaf10_63 ?_
  refine cons leaf10_64 ?_
  refine cons leaf10_65 ?_
  refine cons leaf10_66 ?_
  refine cons leaf10_67 ?_
  refine cons leaf10_68 ?_
  refine cons leaf10_69 ?_
  refine cons leaf10_70 ?_
  refine cons leaf10_71 ?_
  refine cons leaf10_72 ?_
  refine cons leaf10_73 ?_
  refine cons leaf10_74 ?_
  refine cons leaf10_75 ?_
  refine cons leaf10_76 ?_
  refine cons leaf10_77 ?_
  refine cons leaf10_78 ?_
  refine cons leaf10_79 ?_
  refine cons leaf10_80 ?_
  refine cons leaf10_81 ?_
  refine cons leaf10_82 ?_
  refine cons leaf10_83 ?_
  refine cons leaf10_84 ?_
  refine cons leaf10_85 ?_
  refine cons leaf10_86 ?_
  refine cons leaf10_87 ?_
  refine cons leaf10_88 ?_
  refine cons leaf10_89 ?_
  refine cons leaf10_90 ?_
  refine cons leaf10_91 ?_
  refine cons leaf10_92 ?_
  refine cons leaf10_93 ?_
  refine cons leaf10_94 ?_
  refine cons leaf10_95 ?_
  refine cons leaf10_96 ?_
  refine cons leaf10_97 ?_
  refine cons leaf10_98 ?_
  refine cons leaf10_99 ?_
  refine cons leaf10_100 ?_
  refine cons leaf10_101 ?_
  refine cons leaf10_102 ?_
  refine cons leaf10_103 ?_
  refine cons leaf10_104 ?_
  rfl

private def proofData98 : PLift (Row.check ⟨4,5,5,3465,3,true⟩ leaves12) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row12 : Row.check ⟨4,5,5,3465,3,true⟩ leaves12 := proofData98.down

private def proofData99 : PLift (Row.check ⟨5,5,10,3465,3,true⟩ leaves15) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row15 : Row.check ⟨5,5,10,3465,3,true⟩ leaves15 := proofData99.down

private def proofData100 : PLift (Row.check ⟨5,7,7,3465,3,true⟩ leaves16) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row16 : Row.check ⟨5,7,7,3465,3,true⟩ leaves16 := proofData100.down

private def proofData101 : PLift (Row.check ⟨6,-9,-9,3465,3,true⟩ leaves17) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row17 : Row.check ⟨6,-9,-9,3465,3,true⟩ leaves17 := proofData101.down

private def proofData102 : PLift (Row.check ⟨6,3,3,3465,3,true⟩ leaves18) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row18 : Row.check ⟨6,3,3,3465,3,true⟩ leaves18 := proofData102.down

private def proofData103 : PLift (Row.check ⟨6,9,9,3465,3,true⟩ leaves19) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row19 : Row.check ⟨6,9,9,3465,3,true⟩ leaves19 := proofData103.down

private def proofData104 : PLift (Row.check ⟨7,5,7,3465,3,true⟩ leaves21) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row21 : Row.check ⟨7,5,7,3465,3,true⟩ leaves21 := proofData104.down

private def es23_2 : List Pin := [
  ⟨1,1,3967,3968,1,3⟩,
  ⟨9,1,3967,3968,1,3⟩,
  ⟨5,1,3967,3968,1,3⟩,
  ⟨3,1,3967,3968,1,3⟩,
  ⟨7,1,3967,3968,1,3⟩,
  ⟨11,1,3967,3968,1,3⟩,
  ⟨15,1,3967,3968,1,3⟩,
  ⟨21,1,3967,3968,1,3⟩,
  ⟨33,1,3967,3968,1,3⟩,
  ⟨55,1,3967,3968,1,3⟩]

set_option maxHeartbeats 200000000 in
private def block23_2_0 : PLift (Path 3967 es23_2 2064 256 659) := ⟨segment_ok (by decide +kernel)⟩

private theorem path23_2 : Path 3967 es23_2 2064 256 659 :=
  block23_2_0.down

theorem leaf23_2 : Leaf.check ⟨7,11,11,3465,3,true⟩ (leaves23[2]'(by decide +kernel)) :=
  leaf_ok path23_2 (by decide +kernel)

theorem row23 : Row.check ⟨7,11,11,3465,3,true⟩ leaves23 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves23
  iterate 2 refine cons_checks (by decide +kernel) ?_
  refine cons leaf23_2 ?_
  rfl

private def es25_2 : List Pin := [
  ⟨9,1,1054721,1055746,64,3⟩,
  ⟨1,1,1054721,1055746,64,3⟩,
  ⟨3,1,1054721,1053696,64,3⟩,
  ⟨5,1,1054721,1055746,64,3⟩,
  ⟨11,1,1054721,1053696,64,3⟩,
  ⟨7,1,1054721,1053696,64,3⟩,
  ⟨35,1,1054721,1053696,64,3⟩,
  ⟨15,1,1054721,1053696,64,3⟩,
  ⟨63,1,1054721,1053696,64,3⟩]

set_option maxHeartbeats 200000000 in
private def block25_2_0 : PLift (Path 1054721 es25_2 65536 143384 205) := ⟨segment_ok (by decide +kernel)⟩

private theorem path25_2 : Path 1054721 es25_2 65536 143384 205 :=
  block25_2_0.down

theorem leaf25_2 : Leaf.check ⟨10,5,5,3465,3,true⟩ (leaves25[2]'(by decide +kernel)) :=
  leaf_ok path25_2 (by decide +kernel)

private def es25_5 : List Pin := [
  ⟨7,1,1054721,1055746,64,3⟩,
  ⟨3,1,1054721,1055746,64,3⟩,
  ⟨63,1,1054721,1055746,64,3⟩,
  ⟨11,1,1054721,1055746,64,3⟩,
  ⟨15,1,1054721,1055746,64,3⟩,
  ⟨5,1,1054721,1053696,64,3⟩,
  ⟨9,1,1054721,1053696,64,3⟩]

set_option maxHeartbeats 200000000 in
private def block25_5_0 : PLift (Path 1054721 es25_5 65536 143384 205) := ⟨segment_ok (by decide +kernel)⟩

private theorem path25_5 : Path 1054721 es25_5 65536 143384 205 :=
  block25_5_0.down

theorem leaf25_5 : Leaf.check ⟨10,5,5,3465,3,true⟩ (leaves25[5]'(by decide +kernel)) :=
  leaf_ok path25_5 (by decide +kernel)

theorem row25 : Row.check ⟨10,5,5,3465,3,true⟩ leaves25 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves25
  iterate 2 refine cons_checks (by decide +kernel) ?_
  refine cons leaf25_2 ?_
  iterate 2 refine cons_checks (by decide +kernel) ?_
  refine cons leaf25_5 ?_
  rfl

private def proofData111 : PLift (Row.check ⟨10,17,17,3465,3,true⟩ leaves26) := ⟨row_ok (by decide +kernel) (checks (by decide +kernel))⟩
theorem row26 : Row.check ⟨10,17,17,3465,3,true⟩ leaves26 := proofData111.down

private def es28_2 : List Pin := [
  ⟨3,1,16801793,16797696,128,3⟩,
  ⟨7,1,16801793,16797696,128,3⟩,
  ⟨21,1,16801793,16805890,128,3⟩,
  ⟨11,1,16801793,16797696,128,3⟩,
  ⟨15,1,16801793,16797696,128,3⟩,
  ⟨1,1,16801793,16805890,128,3⟩,
  ⟨9,1,16801793,16805890,128,3⟩,
  ⟨5,1,16801793,16805890,128,3⟩]

set_option maxHeartbeats 200000000 in
private def block28_2_0 : PLift (Path 16801793 es28_2 65536 9168040 880) := ⟨segment_ok (by decide +kernel)⟩

private theorem path28_2 : Path 16801793 es28_2 65536 9168040 880 :=
  block28_2_0.down

theorem leaf28_2 : Leaf.check ⟨11,7,11,3465,3,true⟩ (leaves28[2]'(by decide +kernel)) :=
  leaf_ok path28_2 (by decide +kernel)

private def es28_4 : List Pin := [
  ⟨3,1,16801793,16805890,128,3⟩,
  ⟨7,1,16801793,16805890,128,3⟩,
  ⟨11,1,16801793,16805890,128,3⟩,
  ⟨35,1,16801793,16805890,128,3⟩,
  ⟨15,1,16801793,16805890,128,3⟩,
  ⟨5,1,16801793,16797696,128,3⟩,
  ⟨1,1,16801793,16797696,128,3⟩,
  ⟨9,1,16801793,16797696,128,3⟩]

set_option maxHeartbeats 200000000 in
private def block28_4_0 : PLift (Path 16801793 es28_4 65536 9168040 880) := ⟨segment_ok (by decide +kernel)⟩

private theorem path28_4 : Path 16801793 es28_4 65536 9168040 880 :=
  block28_4_0.down

theorem leaf28_4 : Leaf.check ⟨11,7,11,3465,3,true⟩ (leaves28[4]'(by decide +kernel)) :=
  leaf_ok path28_4 (by decide +kernel)

theorem row28 : Row.check ⟨11,7,11,3465,3,true⟩ leaves28 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves28
  iterate 2 refine cons_checks (by decide +kernel) ?_
  refine cons leaf28_2 ?_
  refine cons_checks (by decide +kernel) ?_
  refine cons leaf28_4 ?_
  refine cons_checks (by decide +kernel) ?_
  rfl

private def es29_0 : List Pin := [
  ⟨3,1,4190207,4190208,1,39⟩,
  ⟨3,1,4190207,4190208,1,15⟩,
  ⟨5,1,4190207,4190208,1,13⟩,
  ⟨5,1,4190207,4190208,1,5⟩,
  ⟨1,1,4190207,4190208,1,5⟩,
  ⟨7,1,4190207,4190208,1,13⟩,
  ⟨1,1,4190207,4190208,1,13⟩,
  ⟨9,1,4190207,4190208,1,15⟩,
  ⟨7,1,4190207,4190208,1,5⟩,
  ⟨11,1,4190207,4190208,1,13⟩,
  ⟨9,1,4190207,4190208,1,39⟩,
  ⟨11,1,4190207,4190208,1,5⟩,
  ⟨33,1,4190207,4190208,1,39⟩,
  ⟨21,1,4190207,4190208,1,15⟩]

set_option maxHeartbeats 200000000 in
private def block29_0_0 : PLift (Path 4190207 es29_0 65536 256 419) := ⟨segment_ok (by decide +kernel)⟩

private theorem path29_0 : Path 4190207 es29_0 65536 256 419 :=
  block29_0_0.down

theorem leaf29_0 : Leaf.check ⟨11,11,22,3465,3,true⟩ (leaves29[0]'(by decide +kernel)) :=
  leaf_ok path29_0 (by decide +kernel)

theorem row29 : Row.check ⟨11,11,22,3465,3,true⟩ leaves29 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves29
  refine cons leaf29_0 ?_
  iterate 2 refine cons_checks (by decide +kernel) ?_
  rfl

/- Distinct leaves can use the same orbit when the pins and endpoints agree. -/
private def es0_4 : List Pin := [
  ⟨9,1,4127,4128,1,5⟩,
  ⟨5,1,4127,4128,1,5⟩,
  ⟨3,1,4127,4128,1,5⟩,
  ⟨11,1,4127,4128,1,5⟩,
  ⟨1,1,4127,4128,1,5⟩,
  ⟨7,1,4127,4128,1,5⟩,
  ⟨35,1,4127,4128,1,5⟩,
  ⟨15,1,4127,4128,1,5⟩,
  ⟨21,1,4127,4128,1,5⟩,
  ⟨55,1,4127,4128,1,5⟩]

set_option maxHeartbeats 200000000 in
private def block0_4_0 : PLift (Path 4127 es0_4 2523 3631 1030) := ⟨segment_ok (by decide +kernel)⟩

private theorem path0_4 : Path 4127 es0_4 2523 3631 1030 :=
  block0_4_0.down

theorem leaf0_4 : Leaf.check ⟨1,-12,-7,3465,4,false⟩ (leaves0[4]'(by decide +kernel)) :=
  leaf_ok path0_4 (by decide +kernel)

theorem row0 : Row.check ⟨1,-12,-7,3465,4,false⟩ leaves0 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves0
  iterate 4 refine cons_checks (by decide +kernel) ?_
  refine cons leaf0_4 ?_
  iterate 2 refine cons_checks (by decide +kernel) ?_
  rfl

theorem leaf8_4 : Leaf.check ⟨5,12,13,3465,4,false⟩ (leaves8[4]'(by decide +kernel)) :=
  leaf_ok path0_4 (by decide +kernel)

theorem row8 : Row.check ⟨5,12,13,3465,4,false⟩ leaves8 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves8
  iterate 4 refine cons_checks (by decide +kernel) ?_
  refine cons leaf8_4 ?_
  iterate 2 refine cons_checks (by decide +kernel) ?_
  rfl

private def es11_1 : List Pin := [
  ⟨3,1,2369665,2367488,1,29⟩,
  ⟨11,1,2369665,2367488,1,29⟩,
  ⟨7,1,2369665,2367488,1,29⟩,
  ⟨3,1,2369665,2367488,1,41⟩,
  ⟨21,1,2369665,2371842,1,47⟩,
  ⟨15,1,2369665,2367488,1,29⟩,
  ⟨1,1,2369665,2371842,1,23⟩,
  ⟨15,1,2369665,2367488,1,41⟩,
  ⟨7,1,2369665,2367488,1,41⟩,
  ⟨5,1,2369665,2371842,1,47⟩,
  ⟨1,1,2369665,2371842,1,47⟩,
  ⟨11,1,2369665,2367488,1,41⟩,
  ⟨33,1,2369665,2371842,1,23⟩,
  ⟨9,1,2369665,2371842,1,23⟩,
  ⟨21,1,2369665,2371842,1,23⟩,
  ⟨5,1,2369665,2371842,1,23⟩,
  ⟨33,1,2369665,2371842,1,47⟩,
  ⟨45,1,2369665,2371842,1,23⟩]

set_option maxHeartbeats 200000000 in
private def block11_1_0 : PLift (Path 2369665 es11_1 65536 65536 1200) := ⟨segment_ok (by decide +kernel)⟩

private theorem path11_1 : Path 2369665 es11_1 65536 65536 1200 :=
  block11_1_0.down

theorem leaf11_1 : Leaf.check ⟨4,-7,-7,3465,3,true⟩ (leaves11[1]'(by decide +kernel)) :=
  leaf_ok path11_1 (by decide +kernel)

private def es11_2 : List Pin := [
  ⟨3,1,2369665,2371842,1,23⟩,
  ⟨15,1,2369665,2371842,1,23⟩,
  ⟨15,1,2369665,2371842,1,47⟩,
  ⟨11,1,2369665,2371842,1,47⟩,
  ⟨3,1,2369665,2371842,1,47⟩,
  ⟨7,1,2369665,2371842,1,47⟩,
  ⟨35,1,2369665,2371842,1,47⟩,
  ⟨7,1,2369665,2371842,1,23⟩,
  ⟨35,1,2369665,2371842,1,23⟩,
  ⟨45,1,2369665,2367488,1,41⟩,
  ⟨1,1,2369665,2367488,1,29⟩,
  ⟨5,1,2369665,2367488,1,29⟩,
  ⟨1,1,2369665,2367488,1,41⟩,
  ⟨11,1,2369665,2371842,1,23⟩,
  ⟨21,1,2369665,2367488,1,29⟩,
  ⟨9,1,2369665,2367488,1,41⟩]

set_option maxHeartbeats 200000000 in
private def block11_2_0 : PLift (Path 2369665 es11_2 65536 65536 1200) := ⟨segment_ok (by decide +kernel)⟩

private theorem path11_2 : Path 2369665 es11_2 65536 65536 1200 :=
  block11_2_0.down

theorem leaf11_2 : Leaf.check ⟨4,-7,-7,3465,3,true⟩ (leaves11[2]'(by decide +kernel)) :=
  leaf_ok path11_2 (by decide +kernel)

theorem leaf11_3 : Leaf.check ⟨4,-7,-7,3465,3,true⟩ (leaves11[3]'(by decide +kernel)) :=
  leaf_ok path11_1 (by decide +kernel)

private def es11_4 : List Pin := [
  ⟨63,1,2365313,2363138,1,3⟩,
  ⟨3,1,2365313,2363138,1,3⟩,
  ⟨7,1,2365313,2363138,1,3⟩,
  ⟨15,1,2365313,2363138,1,3⟩,
  ⟨11,1,2365313,2363138,1,3⟩,
  ⟨55,1,2365313,2363138,1,3⟩,
  ⟨35,1,2365313,2363138,1,3⟩,
  ⟨9,1,2365313,2367488,1,3⟩,
  ⟨1,1,2365313,2367488,1,3⟩,
  ⟨21,1,2365313,2367488,1,3⟩,
  ⟨5,1,2365313,2367488,1,3⟩,
  ⟨45,1,2365313,2367488,1,3⟩,
  ⟨33,1,2365313,2367488,1,3⟩]

set_option maxHeartbeats 200000000 in
private def block11_4_0 : PLift (Path 2365313 es11_4 65536 65536 4344) := ⟨segment_ok (by decide +kernel)⟩

private theorem path11_4 : Path 2365313 es11_4 65536 65536 4344 :=
  block11_4_0.down

theorem leaf11_4 : Leaf.check ⟨4,-7,-7,3465,3,true⟩ (leaves11[4]'(by decide +kernel)) :=
  leaf_ok path11_4 (by decide +kernel)

theorem leaf11_5 : Leaf.check ⟨4,-7,-7,3465,3,true⟩ (leaves11[5]'(by decide +kernel)) :=
  leaf_ok path11_4 (by decide +kernel)

private def es11_6 : List Pin := [
  ⟨33,1,2365313,2363138,1,3⟩,
  ⟨9,1,2365313,2363138,1,3⟩,
  ⟨21,1,2365313,2363138,1,3⟩,
  ⟨5,1,2365313,2363138,1,3⟩,
  ⟨1,1,2365313,2363138,1,3⟩,
  ⟨11,1,2365313,2367488,1,3⟩,
  ⟨45,1,2365313,2363138,1,3⟩,
  ⟨7,1,2365313,2367488,1,3⟩,
  ⟨3,1,2365313,2367488,1,3⟩,
  ⟨35,1,2365313,2367488,1,3⟩,
  ⟨55,1,2365313,2367488,1,3⟩,
  ⟨15,1,2365313,2367488,1,3⟩,
  ⟨99,1,2365313,2367488,1,3⟩,
  ⟨63,1,2365313,2367488,1,3⟩]

set_option maxHeartbeats 200000000 in
private def block11_6_0 : PLift (Path 2365313 es11_6 65536 65536 4344) := ⟨segment_ok (by decide +kernel)⟩

private theorem path11_6 : Path 2365313 es11_6 65536 65536 4344 :=
  block11_6_0.down

theorem leaf11_6 : Leaf.check ⟨4,-7,-7,3465,3,true⟩ (leaves11[6]'(by decide +kernel)) :=
  leaf_ok path11_6 (by decide +kernel)

theorem leaf11_7 : Leaf.check ⟨4,-7,-7,3465,3,true⟩ (leaves11[7]'(by decide +kernel)) :=
  leaf_ok path11_2 (by decide +kernel)

theorem leaf11_8 : Leaf.check ⟨4,-7,-7,3465,3,true⟩ (leaves11[8]'(by decide +kernel)) :=
  leaf_ok path11_6 (by decide +kernel)

theorem row11 : Row.check ⟨4,-7,-7,3465,3,true⟩ leaves11 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves11
  refine cons_checks (by decide +kernel) ?_
  refine cons leaf11_1 ?_
  refine cons leaf11_2 ?_
  refine cons leaf11_3 ?_
  refine cons leaf11_4 ?_
  refine cons leaf11_5 ?_
  refine cons leaf11_6 ?_
  refine cons leaf11_7 ?_
  refine cons leaf11_8 ?_
  rfl

private def es13_1 : List Pin := [
  ⟨7,1,138494465,138486016,8192,3⟩,
  ⟨3,1,138494465,138486016,8192,3⟩,
  ⟨55,1,138494465,138486016,8192,3⟩,
  ⟨35,1,138494465,138486016,8192,3⟩,
  ⟨15,1,138494465,138486016,8192,3⟩,
  ⟨11,1,138494465,138486016,8192,3⟩,
  ⟨33,1,138494465,138502914,8192,6⟩,
  ⟨5,1,138494465,138502914,8192,6⟩,
  ⟨1,1,138494465,138502914,8192,6⟩,
  ⟨21,1,138494465,138502914,8192,6⟩,
  ⟨9,1,138494465,138502914,8192,6⟩]

set_option maxHeartbeats 200000000 in
private def block13_1_0 : PLift (Path 138494465 es13_1 65536 65536 4416) := ⟨segment_ok (by decide +kernel)⟩

private theorem path13_1 : Path 138494465 es13_1 65536 65536 4416 :=
  block13_1_0.down

theorem leaf13_1 : Leaf.check ⟨5,-8,5,3465,3,true⟩ (leaves13[1]'(by decide +kernel)) :=
  leaf_ok path13_1 (by decide +kernel)

private def es13_2 : List Pin := [
  ⟨35,1,138494465,138502914,8192,6⟩,
  ⟨3,1,138494465,138502914,8192,6⟩,
  ⟨7,1,138494465,138502914,8192,6⟩,
  ⟨15,1,138494465,138502914,8192,6⟩,
  ⟨9,1,138494465,138486016,8192,3⟩,
  ⟨5,1,138494465,138486016,8192,3⟩,
  ⟨11,1,138494465,138502914,8192,6⟩,
  ⟨1,1,138494465,138486016,8192,3⟩,
  ⟨33,1,138494465,138486016,8192,3⟩,
  ⟨45,1,138494465,138486016,8192,3⟩]

set_option maxHeartbeats 200000000 in
private def block13_2_0 : PLift (Path 138494465 es13_2 65536 65536 4416) := ⟨segment_ok (by decide +kernel)⟩

private theorem path13_2 : Path 138494465 es13_2 65536 65536 4416 :=
  block13_2_0.down

theorem leaf13_2 : Leaf.check ⟨5,-8,5,3465,3,true⟩ (leaves13[2]'(by decide +kernel)) :=
  leaf_ok path13_2 (by decide +kernel)

private def es13_3 : List Pin := [
  ⟨15,3,15388217,15385401,2731,2⟩,
  ⟨3,3,15388217,15385401,2731,2⟩,
  ⟨35,3,15388217,15385401,2731,1⟩,
  ⟨7,3,15388217,15385401,2731,2⟩,
  ⟨35,3,15388217,15385401,2731,2⟩,
  ⟨7,3,15388217,15385401,2731,1⟩,
  ⟨11,3,15388217,15385401,2731,1⟩,
  ⟨55,3,15388217,15385401,2731,2⟩,
  ⟨55,3,15388217,15385401,2731,1⟩,
  ⟨11,3,15388217,15385401,2731,2⟩,
  ⟨5,3,15388217,15391033,2731,2⟩,
  ⟨5,3,15388217,15391033,2731,1⟩,
  ⟨99,3,15388217,15385401,2731,2⟩,
  ⟨63,3,15388217,15385401,2731,2⟩,
  ⟨1,3,15388217,15391033,2731,2⟩,
  ⟨1,3,15388217,15391033,2731,1⟩,
  ⟨9,3,15388217,15391033,2731,1⟩,
  ⟨33,3,15388217,15391033,2731,1⟩,
  ⟨45,3,15388217,15391033,2731,1⟩,
  ⟨105,3,15388217,15391033,2731,1⟩,
  ⟨21,3,15388217,15391033,2731,1⟩]

set_option maxHeartbeats 200000000 in
private def block13_3_0 : PLift (Path 46164651 es13_3 65536 5158000 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_3_2 : PLift (Path 46164651 es13_3 5158000 16897078 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_3_4 : PLift (Path 46164651 es13_3 16897078 28555894 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_3_6 : PLift (Path 46164651 es13_3 28555894 43656304 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_3_8 : PLift (Path 46164651 es13_3 43656304 24538582 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_3_10 : PLift (Path 46164651 es13_3 24538582 14752312 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_3_12 : PLift (Path 46164651 es13_3 14752312 4260961 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_3_14 : PLift (Path 46164651 es13_3 4260961 15782809 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_3_16 : PLift (Path 46164651 es13_3 15782809 65536 3060) := ⟨segment_ok (by decide +kernel)⟩

private theorem path13_3 : Path 46164651 es13_3 65536 65536 49140 :=
  block13_3_0.down |>.join block13_3_2.down |>.join block13_3_4.down |>.join block13_3_6.down |>.join block13_3_8.down |>.join block13_3_10.down |>.join block13_3_12.down |>.join block13_3_14.down |>.join block13_3_16.down

theorem leaf13_3 : Leaf.check ⟨5,-8,5,3465,3,true⟩ (leaves13[3]'(by decide +kernel)) :=
  leaf_ok path13_3 (by decide +kernel)

private def es13_5 : List Pin := [
  ⟨7,1,138460673,138452226,8192,3⟩,
  ⟨7,1,138460673,138452226,8192,5⟩,
  ⟨3,1,138460673,138452226,8192,5⟩,
  ⟨15,1,138460673,138452226,8192,5⟩,
  ⟨55,1,138460673,138452226,8192,5⟩,
  ⟨11,1,138460673,138452226,8192,3⟩,
  ⟨11,1,138460673,138452226,8192,5⟩,
  ⟨1,1,138460673,138469120,8192,5⟩,
  ⟨63,1,138460673,138452226,8192,5⟩,
  ⟨55,1,138460673,138452226,8192,3⟩,
  ⟨35,1,138460673,138452226,8192,5⟩,
  ⟨35,1,138460673,138452226,8192,3⟩,
  ⟨5,1,138460673,138469120,8192,5⟩,
  ⟨5,1,138460673,138469120,8192,3⟩,
  ⟨105,1,138460673,138469120,8192,3⟩,
  ⟨1,1,138460673,138469120,8192,3⟩,
  ⟨9,1,138460673,138469120,8192,3⟩,
  ⟨45,1,138460673,138469120,8192,3⟩,
  ⟨33,1,138460673,138469120,8192,3⟩,
  ⟨21,1,138460673,138469120,8192,3⟩,
  ⟨77,1,138460673,138469120,8192,5⟩,
  ⟨165,1,138460673,138469120,8192,3⟩]

set_option maxHeartbeats 200000000 in
private def block13_5_0 : PLift (Path 138460673 es13_5 65536 95171703 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_2 : PLift (Path 138460673 es13_5 95171703 54751193 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_4 : PLift (Path 138460673 es13_5 54751193 35464250 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_6 : PLift (Path 138460673 es13_5 35464250 3951132 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_8 : PLift (Path 138460673 es13_5 3951132 13696621 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_10 : PLift (Path 138460673 es13_5 13696621 132122604 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_12 : PLift (Path 138460673 es13_5 132122604 2546157 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_14 : PLift (Path 138460673 es13_5 2546157 8872490 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_16 : PLift (Path 138460673 es13_5 8872490 2424841 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_18 : PLift (Path 138460673 es13_5 2424841 71316898 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_20 : PLift (Path 138460673 es13_5 71316898 54382604 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_22 : PLift (Path 138460673 es13_5 54382604 69570569 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_24 : PLift (Path 138460673 es13_5 69570569 94719433 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_26 : PLift (Path 138460673 es13_5 94719433 64718787 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_28 : PLift (Path 138460673 es13_5 64718787 88573696 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_30 : PLift (Path 138460673 es13_5 88573696 35338735 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_32 : PLift (Path 138460673 es13_5 35338735 84341676 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_34 : PLift (Path 138460673 es13_5 84341676 33790175 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_36 : PLift (Path 138460673 es13_5 33790175 63691020 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_38 : PLift (Path 138460673 es13_5 63691020 114460037 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_40 : PLift (Path 138460673 es13_5 114460037 88082530 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_42 : PLift (Path 138460673 es13_5 88082530 40329201 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_5_44 : PLift (Path 138460673 es13_5 40329201 65536 2484) := ⟨segment_ok (by decide +kernel)⟩

private theorem path13_5 : Path 138460673 es13_5 65536 65536 129204 :=
  block13_5_0.down |>.join block13_5_2.down |>.join block13_5_4.down |>.join block13_5_6.down |>.join block13_5_8.down |>.join block13_5_10.down |>.join block13_5_12.down |>.join block13_5_14.down |>.join block13_5_16.down |>.join block13_5_18.down |>.join block13_5_20.down |>.join block13_5_22.down |>.join block13_5_24.down |>.join block13_5_26.down |>.join block13_5_28.down |>.join block13_5_30.down |>.join block13_5_32.down |>.join block13_5_34.down |>.join block13_5_36.down |>.join block13_5_38.down |>.join block13_5_40.down |>.join block13_5_42.down |>.join block13_5_44.down

theorem leaf13_5 : Leaf.check ⟨5,-8,5,3465,3,true⟩ (leaves13[5]'(by decide +kernel)) :=
  leaf_ok path13_5 (by decide +kernel)

private def es13_6 : List Pin := [
  ⟨7,1,138460673,138469120,8192,3⟩,
  ⟨11,1,138460673,138469120,8192,3⟩,
  ⟨11,1,138460673,138469120,8192,5⟩,
  ⟨7,1,138460673,138469120,8192,5⟩,
  ⟨15,1,138460673,138469120,8192,3⟩,
  ⟨3,1,138460673,138469120,8192,3⟩,
  ⟨35,1,138460673,138469120,8192,3⟩,
  ⟨35,1,138460673,138469120,8192,5⟩,
  ⟨5,1,138460673,138452226,8192,3⟩,
  ⟨55,1,138460673,138469120,8192,5⟩,
  ⟨63,1,138460673,138469120,8192,3⟩,
  ⟨55,1,138460673,138469120,8192,3⟩,
  ⟨99,1,138460673,138469120,8192,3⟩,
  ⟨1,1,138460673,138452226,8192,5⟩,
  ⟨1,1,138460673,138452226,8192,3⟩,
  ⟨5,1,138460673,138452226,8192,5⟩,
  ⟨21,1,138460673,138452226,8192,5⟩,
  ⟨33,1,138460673,138452226,8192,5⟩,
  ⟨9,1,138460673,138452226,8192,5⟩,
  ⟨45,1,138460673,138452226,8192,5⟩,
  ⟨77,1,138460673,138452226,8192,3⟩,
  ⟨77,1,138460673,138452226,8192,5⟩,
  ⟨105,1,138460673,138452226,8192,5⟩,
  ⟨385,1,138460673,138452226,8192,5⟩,
  ⟨165,1,138460673,138452226,8192,5⟩]

set_option maxHeartbeats 200000000 in
private def block13_6_0 : PLift (Path 138460673 es13_6 65536 95171703 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_2 : PLift (Path 138460673 es13_6 95171703 54751193 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_4 : PLift (Path 138460673 es13_6 54751193 35464250 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_6 : PLift (Path 138460673 es13_6 35464250 3951132 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_8 : PLift (Path 138460673 es13_6 3951132 13696621 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_10 : PLift (Path 138460673 es13_6 13696621 132122604 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_12 : PLift (Path 138460673 es13_6 132122604 2546157 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_14 : PLift (Path 138460673 es13_6 2546157 8872490 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_16 : PLift (Path 138460673 es13_6 8872490 2424841 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_18 : PLift (Path 138460673 es13_6 2424841 71316898 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_20 : PLift (Path 138460673 es13_6 71316898 54382604 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_22 : PLift (Path 138460673 es13_6 54382604 69570569 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_24 : PLift (Path 138460673 es13_6 69570569 94719433 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_26 : PLift (Path 138460673 es13_6 94719433 64718787 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_28 : PLift (Path 138460673 es13_6 64718787 88573696 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_30 : PLift (Path 138460673 es13_6 88573696 35338735 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_32 : PLift (Path 138460673 es13_6 35338735 84341676 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_34 : PLift (Path 138460673 es13_6 84341676 33790175 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_36 : PLift (Path 138460673 es13_6 33790175 63691020 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_38 : PLift (Path 138460673 es13_6 63691020 114460037 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_40 : PLift (Path 138460673 es13_6 114460037 88082530 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_42 : PLift (Path 138460673 es13_6 88082530 40329201 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_6_44 : PLift (Path 138460673 es13_6 40329201 65536 2484) := ⟨segment_ok (by decide +kernel)⟩

private theorem path13_6 : Path 138460673 es13_6 65536 65536 129204 :=
  block13_6_0.down |>.join block13_6_2.down |>.join block13_6_4.down |>.join block13_6_6.down |>.join block13_6_8.down |>.join block13_6_10.down |>.join block13_6_12.down |>.join block13_6_14.down |>.join block13_6_16.down |>.join block13_6_18.down |>.join block13_6_20.down |>.join block13_6_22.down |>.join block13_6_24.down |>.join block13_6_26.down |>.join block13_6_28.down |>.join block13_6_30.down |>.join block13_6_32.down |>.join block13_6_34.down |>.join block13_6_36.down |>.join block13_6_38.down |>.join block13_6_40.down |>.join block13_6_42.down |>.join block13_6_44.down

theorem leaf13_6 : Leaf.check ⟨5,-8,5,3465,3,true⟩ (leaves13[6]'(by decide +kernel)) :=
  leaf_ok path13_6 (by decide +kernel)

private def es13_8 : List Pin := [
  ⟨5,3,15388217,15385401,2731,1⟩,
  ⟨1,3,15388217,15385401,2731,1⟩,
  ⟨5,3,15388217,15385401,2731,2⟩,
  ⟨9,3,15388217,15385401,2731,2⟩,
  ⟨1,3,15388217,15385401,2731,2⟩,
  ⟨21,3,15388217,15385401,2731,2⟩,
  ⟨33,3,15388217,15385401,2731,2⟩,
  ⟨7,3,15388217,15391033,2731,2⟩,
  ⟨77,3,15388217,15385401,2731,1⟩,
  ⟨105,3,15388217,15385401,2731,2⟩,
  ⟨3,3,15388217,15391033,2731,1⟩,
  ⟨45,3,15388217,15385401,2731,2⟩,
  ⟨77,3,15388217,15385401,2731,2⟩,
  ⟨11,3,15388217,15391033,2731,2⟩,
  ⟨7,3,15388217,15391033,2731,1⟩,
  ⟨35,3,15388217,15391033,2731,1⟩,
  ⟨15,3,15388217,15391033,2731,1⟩,
  ⟨11,3,15388217,15391033,2731,1⟩,
  ⟨63,3,15388217,15391033,2731,1⟩,
  ⟨55,3,15388217,15391033,2731,1⟩,
  ⟨35,3,15388217,15391033,2731,2⟩]

set_option maxHeartbeats 200000000 in
private def block13_8_0 : PLift (Path 46164651 es13_8 65536 5158000 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_8_2 : PLift (Path 46164651 es13_8 5158000 16897078 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_8_4 : PLift (Path 46164651 es13_8 16897078 28555894 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_8_6 : PLift (Path 46164651 es13_8 28555894 43656304 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_8_8 : PLift (Path 46164651 es13_8 43656304 24538582 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_8_10 : PLift (Path 46164651 es13_8 24538582 14752312 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_8_12 : PLift (Path 46164651 es13_8 14752312 4260961 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_8_14 : PLift (Path 46164651 es13_8 4260961 15782809 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block13_8_16 : PLift (Path 46164651 es13_8 15782809 65536 3060) := ⟨segment_ok (by decide +kernel)⟩

private theorem path13_8 : Path 46164651 es13_8 65536 65536 49140 :=
  block13_8_0.down |>.join block13_8_2.down |>.join block13_8_4.down |>.join block13_8_6.down |>.join block13_8_8.down |>.join block13_8_10.down |>.join block13_8_12.down |>.join block13_8_14.down |>.join block13_8_16.down

theorem leaf13_8 : Leaf.check ⟨5,-8,5,3465,3,true⟩ (leaves13[8]'(by decide +kernel)) :=
  leaf_ok path13_8 (by decide +kernel)

theorem row13 : Row.check ⟨5,-8,5,3465,3,true⟩ leaves13 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves13
  refine cons_checks (by decide +kernel) ?_
  refine cons leaf13_1 ?_
  refine cons leaf13_2 ?_
  refine cons leaf13_3 ?_
  refine cons_checks (by decide +kernel) ?_
  refine cons leaf13_5 ?_
  refine cons leaf13_6 ?_
  refine cons_checks (by decide +kernel) ?_
  refine cons leaf13_8 ?_
  rfl

private def es14_10 : List Pin := [
  ⟨11,1,3448961,3452659,65,3⟩,
  ⟨3,1,3448961,3452659,65,3⟩,
  ⟨1,1,2900576201,2900578050,928,23⟩,
  ⟨9,1,2900576201,2900578050,928,23⟩,
  ⟨11,1,3448961,3452659,65,23⟩,
  ⟨3,1,3448961,3452659,65,23⟩,
  ⟨15,1,3448961,3445263,65,23⟩,
  ⟨7,1,3448961,3445263,65,3⟩,
  ⟨21,1,2900576201,2900574352,928,6⟩,
  ⟨21,1,2900576201,2900574352,928,23⟩,
  ⟨5,1,2900576201,2900574352,928,6⟩]

set_option maxHeartbeats 200000000 in
private def block14_10_0 : PLift (Path 100019869 es14_10 65536 65536 2100) := ⟨segment_ok (by decide +kernel)⟩

private theorem path14_10 : Path 100019869 es14_10 65536 65536 2100 :=
  block14_10_0.down

theorem leaf14_10 : Leaf.check ⟨5,4,5,3465,3,true⟩ (leaves14[10]'(by decide +kernel)) :=
  leaf_ok path14_10 (by decide +kernel)

private def es14_11 : List Pin := [
  ⟨3,1,5611649,5606895,65,3⟩,
  ⟨9,1,7682347481,7682349858,1184,21⟩,
  ⟨35,1,5611649,5606895,65,3⟩,
  ⟨11,1,5611649,5606895,65,3⟩,
  ⟨5,1,7682347481,7682345104,1184,3⟩,
  ⟨1,1,7682347481,7682349858,1184,21⟩,
  ⟨33,1,7682347481,7682349858,1184,21⟩,
  ⟨21,1,7682347481,7682345104,1184,3⟩,
  ⟨7,1,5611649,5616403,65,15⟩,
  ⟨45,1,7682347481,7682345104,1184,3⟩,
  ⟨15,1,5611649,5616403,65,15⟩]

set_option maxHeartbeats 200000000 in
private def block14_11_0 : PLift (Path 207631013 es14_11 65536 65536 3036) := ⟨segment_ok (by decide +kernel)⟩

private theorem path14_11 : Path 207631013 es14_11 65536 65536 3036 :=
  block14_11_0.down

theorem leaf14_11 : Leaf.check ⟨5,4,5,3465,3,true⟩ (leaves14[11]'(by decide +kernel)) :=
  leaf_ok path14_11 (by decide +kernel)

private def es14_12 : List Pin := [
  ⟨11,1,7682347481,7682349858,1184,21⟩,
  ⟨3,1,7682347481,7682349858,1184,21⟩,
  ⟨35,1,7682347481,7682349858,1184,21⟩,
  ⟨1,1,5611649,5606895,65,3⟩,
  ⟨5,1,5611649,5616403,65,15⟩,
  ⟨9,1,5611649,5606895,65,3⟩,
  ⟨105,1,5611649,5606895,65,3⟩,
  ⟨33,1,5611649,5606895,65,3⟩,
  ⟨45,1,5611649,5616403,65,15⟩,
  ⟨15,1,7682347481,7682345104,1184,3⟩,
  ⟨21,1,5611649,5616403,65,15⟩,
  ⟨7,1,7682347481,7682345104,1184,3⟩]

set_option maxHeartbeats 200000000 in
private def block14_12_0 : PLift (Path 207631013 es14_12 65536 65536 3036) := ⟨segment_ok (by decide +kernel)⟩

private theorem path14_12 : Path 207631013 es14_12 65536 65536 3036 :=
  block14_12_0.down

theorem leaf14_12 : Leaf.check ⟨5,4,5,3465,3,true⟩ (leaves14[12]'(by decide +kernel)) :=
  leaf_ok path14_12 (by decide +kernel)

private def es14_13 : List Pin := [
  ⟨3,1,2900576201,2900578050,928,23⟩,
  ⟨11,1,2900576201,2900578050,928,23⟩,
  ⟨33,1,3448961,3452659,65,23⟩,
  ⟨1,1,3448961,3452659,65,3⟩,
  ⟨5,1,3448961,3445263,65,23⟩,
  ⟨1,1,3448961,3452659,65,23⟩,
  ⟨9,1,3448961,3452659,65,3⟩,
  ⟨9,1,3448961,3452659,65,23⟩,
  ⟨33,1,3448961,3452659,65,3⟩,
  ⟨7,1,2900576201,2900574352,928,23⟩,
  ⟨7,1,2900576201,2900574352,928,6⟩,
  ⟨15,1,2900576201,2900574352,928,6⟩,
  ⟨21,1,3448961,3445263,65,3⟩]

set_option maxHeartbeats 200000000 in
private def block14_13_0 : PLift (Path 100019869 es14_13 65536 65536 2100) := ⟨segment_ok (by decide +kernel)⟩

private theorem path14_13 : Path 100019869 es14_13 65536 65536 2100 :=
  block14_13_0.down

theorem leaf14_13 : Leaf.check ⟨5,4,5,3465,3,true⟩ (leaves14[13]'(by decide +kernel)) :=
  leaf_ok path14_13 (by decide +kernel)

private def es14_14 : List Pin := [
  ⟨3,1,3448961,3445263,65,3⟩,
  ⟨1,1,2900576201,2900574352,928,23⟩,
  ⟨11,1,3448961,3445263,65,3⟩,
  ⟨9,1,2900576201,2900574352,928,6⟩,
  ⟨1,1,2900576201,2900574352,928,6⟩,
  ⟨9,1,2900576201,2900574352,928,23⟩,
  ⟨15,1,3448961,3452659,65,23⟩,
  ⟨7,1,3448961,3452659,65,23⟩,
  ⟨7,1,3448961,3452659,65,3⟩,
  ⟨5,1,2900576201,2900578050,928,6⟩,
  ⟨21,1,2900576201,2900578050,928,23⟩]

set_option maxHeartbeats 200000000 in
private def block14_14_0 : PLift (Path 100019869 es14_14 65536 65536 2100) := ⟨segment_ok (by decide +kernel)⟩

private theorem path14_14 : Path 100019869 es14_14 65536 65536 2100 :=
  block14_14_0.down

theorem leaf14_14 : Leaf.check ⟨5,4,5,3465,3,true⟩ (leaves14[14]'(by decide +kernel)) :=
  leaf_ok path14_14 (by decide +kernel)

private def es14_15 : List Pin := [
  ⟨1,1,7682347481,7682345104,1184,3⟩,
  ⟨5,1,7682347481,7682349858,1184,21⟩,
  ⟨9,1,7682347481,7682345104,1184,3⟩,
  ⟨21,1,7682347481,7682349858,1184,21⟩,
  ⟨45,1,7682347481,7682349858,1184,21⟩,
  ⟨33,1,7682347481,7682345104,1184,3⟩,
  ⟨7,1,5611649,5606895,65,3⟩,
  ⟨35,1,5611649,5616403,65,15⟩,
  ⟨15,1,5611649,5606895,65,3⟩,
  ⟨11,1,5611649,5616403,65,15⟩,
  ⟨3,1,5611649,5616403,65,15⟩]

set_option maxHeartbeats 200000000 in
private def block14_15_0 : PLift (Path 207631013 es14_15 65536 65536 3036) := ⟨segment_ok (by decide +kernel)⟩

private theorem path14_15 : Path 207631013 es14_15 65536 65536 3036 :=
  block14_15_0.down

theorem leaf14_15 : Leaf.check ⟨5,4,5,3465,3,true⟩ (leaves14[15]'(by decide +kernel)) :=
  leaf_ok path14_15 (by decide +kernel)

private def es14_16 : List Pin := [
  ⟨1,1,5611649,5616403,65,15⟩,
  ⟨11,1,7682347481,7682345104,1184,3⟩,
  ⟨3,1,7682347481,7682345104,1184,3⟩,
  ⟨35,1,7682347481,7682345104,1184,3⟩,
  ⟨9,1,5611649,5616403,65,15⟩,
  ⟨33,1,5611649,5616403,65,15⟩,
  ⟨7,1,7682347481,7682349858,1184,21⟩,
  ⟨15,1,7682347481,7682349858,1184,21⟩,
  ⟨5,1,5611649,5606895,65,3⟩,
  ⟨21,1,5611649,5606895,65,3⟩,
  ⟨63,1,7682347481,7682349858,1184,21⟩,
  ⟨45,1,5611649,5606895,65,3⟩]

set_option maxHeartbeats 200000000 in
private def block14_16_0 : PLift (Path 207631013 es14_16 65536 65536 3036) := ⟨segment_ok (by decide +kernel)⟩

private theorem path14_16 : Path 207631013 es14_16 65536 65536 3036 :=
  block14_16_0.down

theorem leaf14_16 : Leaf.check ⟨5,4,5,3465,3,true⟩ (leaves14[16]'(by decide +kernel)) :=
  leaf_ok path14_16 (by decide +kernel)

private def es14_17 : List Pin := [
  ⟨21,1,3448961,3452659,65,3⟩,
  ⟨5,1,3448961,3452659,65,23⟩,
  ⟨21,1,3448961,3452659,65,23⟩,
  ⟨9,1,3448961,3445263,65,3⟩,
  ⟨33,1,3448961,3445263,65,3⟩,
  ⟨1,1,3448961,3445263,65,3⟩,
  ⟨35,1,2900576201,2900574352,928,6⟩,
  ⟨15,1,2900576201,2900578050,928,6⟩,
  ⟨3,1,2900576201,2900574352,928,23⟩,
  ⟨7,1,2900576201,2900578050,928,23⟩,
  ⟨11,1,2900576201,2900574352,928,6⟩]

set_option maxHeartbeats 200000000 in
private def block14_17_0 : PLift (Path 100019869 es14_17 65536 65536 2100) := ⟨segment_ok (by decide +kernel)⟩

private theorem path14_17 : Path 100019869 es14_17 65536 65536 2100 :=
  block14_17_0.down

theorem leaf14_17 : Leaf.check ⟨5,4,5,3465,3,true⟩ (leaves14[17]'(by decide +kernel)) :=
  leaf_ok path14_17 (by decide +kernel)

theorem row14 : Row.check ⟨5,4,5,3465,3,true⟩ leaves14 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves14
  iterate 10 refine cons_checks (by decide +kernel) ?_
  refine cons leaf14_10 ?_
  refine cons leaf14_11 ?_
  refine cons leaf14_12 ?_
  refine cons leaf14_13 ?_
  refine cons leaf14_14 ?_
  refine cons leaf14_15 ?_
  refine cons leaf14_16 ?_
  refine cons leaf14_17 ?_
  rfl

private def es20_1 : List Pin := [
  ⟨9,1,263167,263168,1,3⟩,
  ⟨1,1,263167,263168,1,3⟩,
  ⟨21,1,263167,263168,1,3⟩,
  ⟨11,1,263167,263168,1,3⟩,
  ⟨3,1,263167,263168,1,3⟩,
  ⟨5,1,263167,263168,1,3⟩,
  ⟨15,1,263167,263168,1,3⟩,
  ⟨45,1,263167,263168,1,3⟩,
  ⟨77,1,263167,263168,1,3⟩,
  ⟨7,1,263167,263168,1,3⟩,
  ⟨105,1,263167,263168,1,3⟩,
  ⟨35,1,263167,263168,1,3⟩,
  ⟨33,1,263167,263168,1,3⟩,
  ⟨99,1,263167,263168,1,3⟩]

set_option maxHeartbeats 200000000 in
private def block20_1_0 : PLift (Path 263167 es20_1 65536 163150 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block20_1_2 : PLift (Path 263167 es20_1 163150 43631 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block20_1_4 : PLift (Path 263167 es20_1 43631 249806 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block20_1_6 : PLift (Path 263167 es20_1 249806 256 3685) := ⟨segment_ok (by decide +kernel)⟩

private theorem path20_1 : Path 263167 es20_1 65536 256 20965 :=
  block20_1_0.down |>.join block20_1_2.down |>.join block20_1_4.down |>.join block20_1_6.down

theorem leaf20_1 : Leaf.check ⟨7,-10,7,3465,3,true⟩ (leaves20[1]'(by decide +kernel)) :=
  leaf_ok path20_1 (by decide +kernel)

theorem row20 : Row.check ⟨7,-10,7,3465,3,true⟩ leaves20 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves20
  refine cons_checks (by decide +kernel) ?_
  refine cons leaf20_1 ?_
  refine cons_checks (by decide +kernel) ?_
  rfl

private def es22_0 : List Pin := [
  ⟨3,1,16127,16128,1,5⟩,
  ⟨5,1,16127,16128,1,5⟩,
  ⟨21,1,16127,16128,1,5⟩,
  ⟨1,1,16127,16128,1,5⟩,
  ⟨15,1,16127,16128,1,5⟩,
  ⟨7,1,16127,16128,1,5⟩,
  ⟨9,1,16127,16128,1,5⟩,
  ⟨11,1,16127,16128,1,5⟩,
  ⟨33,1,16127,16128,1,5⟩,
  ⟨35,1,16127,16128,1,5⟩,
  ⟨77,1,16127,16128,1,5⟩]

set_option maxHeartbeats 200000000 in
private def block22_0_0 : PLift (Path 16127 es22_0 1028 256 1219) := ⟨segment_ok (by decide +kernel)⟩

private theorem path22_0 : Path 16127 es22_0 1028 256 1219 :=
  block22_0_0.down

theorem leaf22_0 : Leaf.check ⟨7,7,14,3465,3,true⟩ (leaves22[0]'(by decide +kernel)) :=
  leaf_ok path22_0 (by decide +kernel)

theorem row22 : Row.check ⟨7,7,14,3465,3,true⟩ leaves22 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves22
  refine cons leaf22_0 ?_
  iterate 2 refine cons_checks (by decide +kernel) ?_
  rfl

private def es24_2 : List Pin := [
  ⟨3,1,4198399,4198400,1,3⟩,
  ⟨3,1,4198399,4198400,1,7⟩,
  ⟨1,1,4198399,4198400,1,7⟩,
  ⟨1,1,4198399,4198400,1,3⟩,
  ⟨7,1,4198399,4198400,1,3⟩,
  ⟨5,1,4198399,4198400,1,3⟩,
  ⟨5,1,4198399,4198400,1,7⟩,
  ⟨7,1,4198399,4198400,1,7⟩,
  ⟨9,1,4198399,4198400,1,7⟩,
  ⟨15,1,4198399,4198400,1,3⟩,
  ⟨9,1,4198399,4198400,1,3⟩,
  ⟨15,1,4198399,4198400,1,7⟩,
  ⟨11,1,4198399,4198400,1,3⟩,
  ⟨21,1,4198399,4198400,1,3⟩,
  ⟨21,1,4198399,4198400,1,7⟩,
  ⟨11,1,4198399,4198400,1,7⟩,
  ⟨33,1,4198399,4198400,1,3⟩,
  ⟨33,1,4198399,4198400,1,7⟩,
  ⟨63,1,4198399,4198400,1,7⟩,
  ⟨35,1,4198399,4198400,1,7⟩,
  ⟨63,1,4198399,4198400,1,3⟩]

set_option maxHeartbeats 200000000 in
private def block24_2_0 : PLift (Path 4198399 es24_2 65536 256 2899) := ⟨segment_ok (by decide +kernel)⟩

private theorem path24_2 : Path 4198399 es24_2 65536 256 2899 :=
  block24_2_0.down

theorem leaf24_2 : Leaf.check ⟨10,-13,-13,3465,3,true⟩ (leaves24[2]'(by decide +kernel)) :=
  leaf_ok path24_2 (by decide +kernel)

theorem row24 : Row.check ⟨10,-13,-13,3465,3,true⟩ leaves24 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves24
  iterate 2 refine cons_checks (by decide +kernel) ?_
  refine cons leaf24_2 ?_
  rfl

private def es27_1 : List Pin := [
  ⟨9,1,67125247,67125248,1,71⟩,
  ⟨5,1,67125247,67125248,1,5⟩,
  ⟨9,1,67125247,67125248,1,37⟩,
  ⟨1,1,67125247,67125248,1,5⟩,
  ⟨5,1,67125247,67125248,1,3⟩,
  ⟨1,1,67125247,67125248,1,3⟩,
  ⟨3,1,67125247,67125248,1,71⟩,
  ⟨3,1,67125247,67125248,1,37⟩,
  ⟨15,1,67125247,67125248,1,71⟩,
  ⟨15,1,67125247,67125248,1,37⟩,
  ⟨11,1,67125247,67125248,1,3⟩,
  ⟨33,1,67125247,67125248,1,71⟩,
  ⟨7,1,67125247,67125248,1,3⟩,
  ⟨7,1,67125247,67125248,1,5⟩,
  ⟨21,1,67125247,67125248,1,71⟩,
  ⟨35,1,67125247,67125248,1,3⟩]

set_option maxHeartbeats 200000000 in
private def block27_1_0 : PLift (Path 9589321 es27_1 65536 256 3719) := ⟨segment_ok (by decide +kernel)⟩

private theorem path27_1 : Path 9589321 es27_1 65536 256 3719 :=
  block27_1_0.down

theorem leaf27_1 : Leaf.check ⟨11,-14,11,3465,3,true⟩ (leaves27[1]'(by decide +kernel)) :=
  leaf_ok path27_1 (by decide +kernel)

theorem row27 : Row.check ⟨11,-14,11,3465,3,true⟩ leaves27 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves27
  refine cons_checks (by decide +kernel) ?_
  refine cons leaf27_1 ?_
  refine cons_checks (by decide +kernel) ?_
  rfl

private def es30_2 : List Pin := [
  ⟨5,1,1046527,1046528,1,3⟩,
  ⟨1,1,1046527,1046528,1,3⟩,
  ⟨11,1,1046527,1046528,1,3⟩,
  ⟨3,1,1046527,1046528,1,3⟩,
  ⟨33,1,1046527,1046528,1,3⟩,
  ⟨9,1,1046527,1046528,1,3⟩,
  ⟨7,1,1046527,1046528,1,3⟩,
  ⟨77,1,1046527,1046528,1,3⟩,
  ⟨21,1,1046527,1046528,1,3⟩,
  ⟨55,1,1046527,1046528,1,3⟩,
  ⟨15,1,1046527,1046528,1,3⟩,
  ⟨105,1,1046527,1046528,1,3⟩,
  ⟨35,1,1046527,1046528,1,3⟩,
  ⟨63,1,1046527,1046528,1,3⟩]

set_option maxHeartbeats 200000000 in
private def block30_2_0 : PLift (Path 1046527 es30_2 65536 821756 5760) := ⟨segment_ok (by decide +kernel)⟩
set_option maxHeartbeats 200000000 in
private def block30_2_2 : PLift (Path 1046527 es30_2 821756 256 947) := ⟨segment_ok (by decide +kernel)⟩

private theorem path30_2 : Path 1046527 es30_2 65536 256 6707 :=
  block30_2_0.down |>.join block30_2_2.down

theorem leaf30_2 : Leaf.check ⟨11,19,19,3465,3,true⟩ (leaves30[2]'(by decide +kernel)) :=
  leaf_ok path30_2 (by decide +kernel)

theorem row30 : Row.check ⟨11,19,19,3465,3,true⟩ leaves30 := by
  refine row_ok (by decide +kernel) ?_
  unfold leaves30
  iterate 2 refine cons_checks (by decide +kernel) ?_
  refine cons leaf30_2 ?_
  rfl

end FourOnes.Character.Kernel
end

section
namespace FourOnes.Character

theorem data_check : data.all (fun r => r.1.check r.2) := by
  unfold data
  refine Kernel.cons Kernel.row0 ?_
  refine Kernel.cons Kernel.row1 ?_
  refine Kernel.cons Kernel.row2 ?_
  refine Kernel.cons Kernel.row3 ?_
  refine Kernel.cons Kernel.row4 ?_
  refine Kernel.cons Kernel.row5 ?_
  refine Kernel.cons Kernel.row6 ?_
  refine Kernel.cons Kernel.row7 ?_
  refine Kernel.cons Kernel.row8 ?_
  refine Kernel.cons Kernel.row9 ?_
  refine Kernel.cons Kernel.row10 ?_
  refine Kernel.cons Kernel.row11 ?_
  refine Kernel.cons Kernel.row12 ?_
  refine Kernel.cons Kernel.row13 ?_
  refine Kernel.cons Kernel.row14 ?_
  refine Kernel.cons Kernel.row15 ?_
  refine Kernel.cons Kernel.row16 ?_
  refine Kernel.cons Kernel.row17 ?_
  refine Kernel.cons Kernel.row18 ?_
  refine Kernel.cons Kernel.row19 ?_
  refine Kernel.cons Kernel.row20 ?_
  refine Kernel.cons Kernel.row21 ?_
  refine Kernel.cons Kernel.row22 ?_
  refine Kernel.cons Kernel.row23 ?_
  refine Kernel.cons Kernel.row24 ?_
  refine Kernel.cons Kernel.row25 ?_
  refine Kernel.cons Kernel.row26 ?_
  refine Kernel.cons Kernel.row27 ?_
  refine Kernel.cons Kernel.row28 ?_
  refine Kernel.cons Kernel.row29 ?_
  refine Kernel.cons Kernel.row30 ?_
  rfl

theorem rows_sound : ∀ s ∈ rows, s.Sound := by
  intro s hs
  obtain ⟨⟨r,fs⟩,hr,rfl⟩ := List.mem_map.mp hs
  exact Row.sound (List.all_eq_true.mp data_check _ hr)

end FourOnes.Character
end

/-! ## The three families modulo 5040 -/

section
namespace PairFast

abbrev M : Nat := 5040

end PairFast
end

section
namespace FamilyFast
open PairFast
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

end FamilyFast
end

section
namespace FamilyFast.Plain
open FamilyFast PairFast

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

end FamilyFast.Plain
end

section
namespace FamilyFast.Plain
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

end FamilyFast.Plain
end

/-! ## Checks for the six odd residues modulo 12 -/

section
namespace FamilyFast.Plain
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
end FamilyFast.Plain
end

section
namespace FamilyFast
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

end FamilyFast
end

section
namespace FourOnes
def FamilyInput : Prop := ∀ x a b c, Large x a b c → c%2 = 1 → a≠3 →
  8≤a ∧ a≠10 ∧ a≠11 ∧ Families a b c

end FourOnes
end

/-! ## Combining the sieve and the exceptional triples -/

section
namespace FamilyFast
open Plain PairFast ResidueFamilies.FourOnes

def CenterInput : Prop := ∀ x a b c, Large x a b c → c%2=1 → a≠3 →
    (norm 55440 a b c ∈ free55440 ∨ norm 720720 a b c ∈ free720720 ∨
      (a < 5040 ∧ norm 27720 a b c ∈ low)) → False

private theorem euler_eq (y p : ℕ) :
    euler y p = y^((p-1)/2) % p := by
  unfold euler
  dsimp only
  split
  · rfl
  · rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add,
      Nat.mod_add_div]

theorem square_ok {x a b c m : ℕ} (hs : x^2=1+2^a+2^b+2^c)
    (hm : m ∈ periods) :
    passes (1+2^(a%m)+2^(b%m)+2^(c%m)) (tests m) = true := by
  let N := 1+2^(a%m)+2^(b%m)+2^(c%m)
  suffices ∀ l : List ℕ, (∀ p ∈ l, p ∈ tests m) → passes N l = true from
    this _ (fun _ hp => hp)
  intro l
  induction l with
  | nil => intro; rfl
  | cons p t ih =>
    intro hl
    rw [passes,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,euler_eq]
    refine ⟨?_,ih (fun _ hp => hl _ (List.mem_cons_of_mem p hp))⟩
    obtain ⟨hprime,ho,hpow⟩ := valid m hm p (hl _ List.mem_cons_self)
    have : Fact p.Prime := ⟨hprime⟩
    have : Fact (1 < p) := ⟨hprime.one_lt⟩
    have he : (2:ZMod p)^m = 1 := by
      have hh := congrArg (fun n : ℕ => (n:ZMod p)) hpow
      simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hh
    have hN : (N:ZMod p) = (x:ZMod p)^2 := by
      rw [← Nat.cast_pow, hs]
      unfold N
      push_cast
      rw [pow_eq_pow_mod a he, pow_eq_pow_mod b he, pow_eq_pow_mod c he]
    by_cases hx : (x:ZMod p) = 0
    · left
      rw [← ZMod.val_natCast,hN,hx,sq,zero_mul,ZMod.val_zero]
    · right
      rw [← ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_mod,hN,← pow_mul,
        show 2*((p-1)/2) = p-1 by omega,ZMod.pow_card_sub_one_eq_one hx,ZMod.val_one]

theorem lift_eq (a m q : ℕ) (hm : 0< m) (hq : 0<q) :
    a%m+m*((a/m)%q) = a%(m*q) := by
  have ht := ((Nat.mod_modEq (a/m) q).mul_left' m).add_left (a%m)
  rw [Nat.mod_add_div] at ht
  apply Nat.mod_eq_of_lt (a:=a%m+m*((a/m)%q)) (b:=m*q) ?_ |>.symm.trans
  · exact ht
  · have hu := Nat.mul_le_mul_left m (Nat.mod_lt (a/m) hq)
    rw [Nat.mul_succ] at hu
    have := Nat.mod_lt a hm
    omega

theorem lift_ok {x a b c m q : ℕ} {next : Test} (hs : x^2=1+2^a+2^b+2^c)
    (hm : 0< m) (hq : 0<q) (hp : m*q ∈ periods)
    (h : step m q next (a%m) (b%m) (c%m) = true) :
    next (a%(m*q)) (b%(m*q)) (c%(m*q)) = true := by
  have hi := List.all_eq_true.mp h ((a/m)%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  have hj := List.all_eq_true.mp hi ((b/m)%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  have hk := List.all_eq_true.mp hj ((c/m)%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  dsimp only at hk
  rw [lift_eq a m q hm hq,lift_eq b m q hm hq,lift_eq c m q hm hq] at hk
  simpa only [square_ok hs hp,Bool.not_true,Bool.false_or] using hk

theorem base_ok {x a b c : ℕ} (hs : x^2=1+2^a+2^b+2^c) (ho : c%2=1) :
    atBase (a%M) (b%M) (c%M) = true := by
  have checked' := checked (a%12) (by omega) (c%12) (by omega) (by omega)
  have hb := List.all_eq_true.mp checked' (b%12) (List.mem_range.mpr (by omega))
  simp only [Plain.check,square_ok hs (show 12 ∈ periods by decide),Bool.not_true,Bool.false_or] at hb
  have h₁ := lift_ok hs (by decide) (by decide) (by decide) hb
  have h₂ := lift_ok hs (by decide) (by decide) (by decide) h₁
  have h₃ := lift_ok hs (by decide) (by decide) (by decide) h₂
  have h₄ := lift_ok hs (by decide) (by decide) (by decide) h₃
  exact lift_ok hs (by decide) (by decide) (by decide) h₄

theorem fam_ok {a b c : ℕ} (h : fam (a%M) (b%M) (c%M) = true) : Family a b c := by
  simp only [fam,M,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  unfold Family
  omega

theorem end_ok {x a b c : ℕ} (hs : x^2=1+2^a+2^b+2^c)
    (h : Plain.last (a%55440) (b%55440) (c%55440) = true) :
    norm 55440 a b c ∈ free55440 ∨ norm 720720 a b c ∈ free720720 := by
  unfold Plain.last at h
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with (h|h)|h
  · exact Or.inl h
  · have h' := lift_ok hs (by decide) (by decide) (by decide) h
    have h'' := lift_ok hs (by decide) (by decide) (by decide) h'
    exact False.elim (Bool.false_ne_true h'')
  · have h' := lift_ok hs (by decide) (by decide) (by decide) h
    exact Or.inr (List.contains_iff_mem.mp h')

theorem family_of_centers (centers : CenterInput) : FamilyInput := by
  intro x a b c h ho ha
  have hs := h.1.2.2.2
  have hh := base_ok hs ho
  unfold atBase at hh
  split at hh
  · rename_i hf
    have hf' : Families a b c := by
      simp only [Bool.or_eq_true] at hf
      rcases hf with (h' | h') | h'
      · exact Or.inl (fam_ok h')
      · exact Or.inr (Or.inl (fam_ok h'))
      · exact Or.inr (Or.inr (fam_ok h'))
    by_cases he : 8≤a ∧ a≠10 ∧ a≠11
    · exact ⟨he.1,he.2.1,he.2.2,hf'⟩
    have := h.1.1
    have hlt : a < 5040 := by omega
    rcases Bool.or_eq_true _ _ |>.mp hh with hsmall|hlift
    · simp [small,M,Nat.mod_eq_of_lt hlt] at hsmall
      omega
    have ht := lift_ok hs (by decide) (by decide) (by decide) hlift
    apply False.elim (centers x a b c h ho ha (Or.inr (Or.inr ⟨hlt,?_⟩)))
    have hz : a%(M*11) = a%M := by unfold M; omega
    simpa only [hz,bne_self_eq_false,Bool.false_or,List.contains_iff_mem,norm,
        Nat.mod_mod_of_dvd _ (by decide : 27720 ∣ M*11),
        show a%M%27720=a%27720 by unfold M; omega] using ht
  · simp only [Bool.or_eq_true] at hh
    rcases hh with ((h'|h')|h')|h'
    · have h1 := lift_ok hs (by decide) (by decide) (by decide) h'
      have h2 := lift_ok hs (by decide) (by decide) (by decide) h1
      exact False.elim (Bool.false_ne_true h2)
    · have h1 := lift_ok hs (by decide) (by decide) (by decide) h'
      exact False.elim (Bool.false_ne_true h1)
    · have h1 := lift_ok hs (by decide) (by decide) (by decide) h'
      exact False.elim (Bool.false_ne_true h1)
    · have h1 := lift_ok hs (by decide) (by decide) (by decide) h'
      rcases end_ok hs h1 with hl | hr
      · exact (centers x a b c h ho ha (Or.inl hl)).elim
      · exact (centers x a b c h ho ha (Or.inr (Or.inl hr))).elim

end FamilyFast
end

section
namespace FourOnes.Character

theorem transfer_power {a d D k e h w : ℕ} {A : ℤ}
    (_hd : 0 < d) (hD : d ∣ D) (hh : h ∣ 4)
    (hw : 0 ≤ A + w)
    (ha : (a:ℤ) ≡ A + (D*2^k:ℕ)*(e:ℤ) [ZMOD ↑(D*2^k*8)])
    : let m := (2^(d*2^k))^h+1
      (2:ZMod m)^w * 2^a = 2^(A+w).toNat * (2^(d*2^k))^(D/d*e) := by
  intro m
  have hm : (2:ZMod m)^(d*2^k*h*2) = 1 := by
    have he : ((2:ZMod m)^(d*2^k))^h + 1 = 0 := by
      simpa only [m,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self m
    rw [pow_mul,pow_mul,eq_neg_of_add_eq_zero_left he]
    ring
  rw [← pow_add,← pow_mul,← pow_add]
  apply pow_eq_pow_of_modEq _ hm
  rw [show d*2^k*(D/d*e)=D*2^k*e by
    calc
      _ = d*(D/d)*2^k*e := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hD]]
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [Int.toNat_of_nonneg hw]
  have ht := ha.add_left (w:ℤ)
  push_cast at ht
  rw [show (w:ℤ)+(A+D*2^k*(e:ℤ)) = A+w+D*2^k*e by ring] at ht
  apply ht.of_dvd
  obtain ⟨j,hj⟩ := hD
  obtain ⟨i,hi⟩ := hh
  have he : (8:ℤ) = (h:ℤ)*i*2 := by exact_mod_cast (show 8=h*i*2 by omega)
  exact ⟨(i:ℤ)*j,by rw [he,hj]; push_cast; ring⟩

theorem no_scaled {x a b c m w : ℕ} {y : ℤ} (hm : m%8=1)
    (hs : x^2=1+2^a+2^b+2^c)
    (he : (y:ZMod m)=2^w*(1+2^a+2^b+2^c))
    (hj : jacobiSym y m = -1) : False := by
  have hz : jacobiSym y m = jacobiSym (2^w*(x:ℤ)^2) m := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    push_cast
    rw [← Nat.cast_pow,hs,he]
    push_cast
    rfl
  rw [hz,jacobiSym.mul_left,jacobiSym.pow_left,two_symbol (by omega),hm,
    show twoSign 1 = 1 from rfl,one_pow,one_mul,jacobiSym.pow_left] at hj
  have := sq_nonneg (jacobiSym (x:ℤ) m)
  omega

theorem step2 {a e m : ℕ} {A : ℤ} (he : e%2=0)
    (ha : (a:ℤ) ≡ A + (m:ℤ)*(e:ℤ) [ZMOD ↑(m*8)]) :
    (a:ℤ) ≡ A [ZMOD ↑(m*2)] := by
  apply Int.ModEq.trans (ha.of_dvd (by exact_mod_cast (show m*2 ∣ m*8 from
    Nat.mul_dvd_mul_left m (by decide))))
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero he
  exact ⟨(j:ℤ),by rw [hj];push_cast; ring⟩

theorem nextDigits {a m : ℕ} {A : ℤ} {f : Bool}
    (ha : (a:ℤ) ≡ A [ZMOD ↑m]) (hf : f → (a:ℤ)=A) :
    ∃ e : ℕ, (f → e=0) ∧ (a:ℤ) ≡ A+(m:ℤ)*(e:ℤ) [ZMOD ↑(m*8)] := by
  by_cases h : f
  · exact ⟨0,fun _ => rfl,by rw [hf h];simp⟩
  obtain ⟨e,_,he⟩ := lift_digit (by decide : 0<8) ha
  exact ⟨e,fun h' => (h h').elim,he⟩

theorem modulus_one {k h d : ℕ} (hk : 2≤k) (hd : 0<d) (hh : h ∣ 4) :
    ((2^(d*2^k))^h+1)%8=1 := by
  have hhp : 0<h := Nat.pos_of_dvd_of_pos hh (by decide)
  have he : 3 ≤ d*2^k*h := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have h2 := Nat.le_mul_of_pos_left (2^k) hd
    have h3 := Nat.le_mul_of_pos_right (d*2^k) hhp
    omega
  rw [← pow_mul]
  have ha : 8 ∣ 2^(d*2^k*h) := pow_dvd_pow 2 he
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd ha]

end FourOnes.Character
end

section
namespace FourOnes.Character

def Row.At (s : Row) (a b c k : ℕ) :=
  (a:ℤ) ≡ s.a [ZMOD ↑(s.D*2^k)] ∧ (b:ℤ) ≡ s.b [ZMOD ↑(s.D*2^k)] ∧
  (c:ℤ) ≡ s.c [ZMOD ↑(s.D*2^k)]

theorem Row.Sound.lift {s : Row} (hs : s.Sound) {x a b c k : ℕ}
    (he : x^2=1+2^a+2^b+2^c) (hf : s.fixed → (a:ℤ)=s.a)
    (hk : s.k₀ ≤ k) (hk' : 2 ≤ k) (h : s.At a b c k) : s.At a b c (k+1) := by
  obtain ⟨i,hi,ha⟩ := nextDigits h.1 hf
  obtain ⟨j,_,hb⟩ := lift_digit (by decide : 0 < 8) h.2.1
  obtain ⟨l,_,hc⟩ := lift_digit (by decide : 0 < 8) h.2.2
  by_cases ho : i%2=1 ∨ j%2=1 ∨ l%2=1
  · obtain ⟨v,d,hv,hd,hD,hj⟩ := hs k hk ⟨i,j,l⟩ hi ho
    let w := (-s.r).toNat
    have hw : (w:ℤ) = -s.r := Int.toNat_of_nonneg (by unfold Row.r; omega)
    have ha' := transfer_power (w:=w) hd hD hv (by rw [hw]; unfold Row.r; omega) ha
    have hb' := transfer_power (w:=w) hd hD hv (by rw [hw]; unfold Row.r; omega) hb
    have hc' := transfer_power (w:=w) hd hD hv (by rw [hw]; unfold Row.r; omega) hc
    exfalso
    refine no_scaled (w:=w) (modulus_one hk' hd hv) he ?_ hj
    have hr := eval_num s ⟨i,j,l⟩ v d (2^(d*2^k))
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hr
    rw [hr,mul_add,mul_add,mul_add,mul_one,ha',hb',hc',hw]
    simp only [sub_eq_add_neg,w]
  unfold At
  rw [pow_succ,← mul_assoc]
  exact ⟨step2 (by omega) ha,step2 (by omega) hb,step2 (by omega) hc⟩

def Row.Valid (s : Row) : Prop :=
  0 < s.D ∧ 2 ≤ s.k₀ ∧ s.a < 2048 ∧ s.b < 2048 ∧ s.c < 2048

instance (s : Row) : Decidable s.Valid := by unfold Row.Valid; infer_instance

theorem Row.Sound.reject {s : Row} (hs : s.Sound) (hv : s.Valid) {x a b c : ℕ}
    (he : x^2=1+2^a+2^b+2^c) (hf : s.fixed → (a:ℤ)=s.a)
    (hl : 2048 ≤ a ∨ 2048 ≤ b ∨ 2048 ≤ c) (h : s.At a b c s.k₀) : False := by
  have hall (k : ℕ) : s.At a b c (s.k₀+k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact hs.lift (k:=s.k₀+k) he hf (by omega) (by have := hv.2.1; omega) ih
  have h0 : 0 < s.D*2^s.k₀ := Nat.mul_pos hv.1 (by positivity)
  have hall' (k : ℕ) := hall k
  simp only [At,pow_add,← mul_assoc] at hall'
  have ha := limit_eq h0 (by decide : 1<2) (fun k => (hall' k).1)
  have hb := limit_eq h0 (by decide : 1<2) (fun k => (hall' k).2.1)
  have hc := limit_eq h0 (by decide : 1<2) (fun k => (hall' k).2.2)
  unfold Valid at hv
  omega

end FourOnes.Character
end

section
namespace FourOnes.Character
open FamilyFast ResidueFamilies.FourOnes

abbrev Row.fit (s : Row) (m : ℕ) (fixed : Bool) (a b c : ℕ) : Prop :=
    s.Valid ∧ s.D*2^s.k₀=m ∧
    (s.fixed → fixed ∧ (a:ℤ)=s.a) ∧
    (a:ℤ)%m=s.a%m ∧ (b:ℤ)%m=s.b%m ∧ (c:ℤ)%m=s.c%m

abbrev Row.fits (s : Row) (m : ℕ) (f : Bool) (t : Triple) : Prop :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  s.fit m f a b c ∨ s.fit m f a c b ∨ s.fit m false b a c ∨
    s.fit m false b c a ∨ s.fit m false c a b ∨ s.fit m false c b a

def covers (rows : List Row) (m : ℕ) (f : Bool) (ts : List Triple) : Bool :=
  ts.all fun t => rows.any fun s => decide (s.fits m f t)

abbrev Coverage (ss : List Row) : Prop :=
  covers ss 55440 false free55440 ∧ covers ss 720720 false free720720 ∧ covers ss 27720 true low

theorem from_mod {a m : ℕ} {A : ℤ} (h : ((a%m:ℕ):ℤ)%m=A%m) :
    (a:ℤ) ≡ A [ZMOD ↑m] := by
  simpa only [Int.ModEq,Int.natCast_emod,Int.emod_emod] using h

theorem Row.Sound.fit_false {s : Row} (hs : s.Sound) {x a b c m : ℕ} {f : Bool}
    (he : x^2=1+2^a+2^b+2^c) (hl : 2048 ≤ a ∨ 2048 ≤ b ∨ 2048 ≤ c) (hf : f → a< m)
    (h : s.fit m f (a%m) (b%m) (c%m)) : False := by
  obtain ⟨hv,rfl,hf',ha,hb,hc⟩ := h
  apply hs.reject hv he _ hl ⟨from_mod ha,from_mod hb,from_mod hc⟩
  intro hs'
  simpa only [Nat.mod_eq_of_lt (hf (hf' hs').1)] using (hf' hs').2

theorem covered_false {ss : List Row} {ts : List Triple} {m : ℕ} {f : Bool}
    (h : ∀ s ∈ ss, s.Sound) (hc : covers ss m f ts) {x a b c : ℕ} (hl : Large x a b c)
    (hf : f → a< m) (ht : norm m a b c ∈ ts) : False := by
  obtain ⟨s,hs,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ ht)
  have hs' := h s hs
  have he := hl.1.2.2.2
  have hu := hl.2
  have h0 {i : ℕ} : false = true → i< m := by simp
  have ht' := of_decide_eq_true hh
  simp only [Row.fits,FamilyFast.norm] at ht'
  rcases ht' with ha | ha | ha | ha | ha | ha
  · exact hs'.fit_false he (by omega) hf ha
  · exact hs'.fit_false (x:=x) (a:=a) (b:=c) (c:=b) (by omega) (by omega) hf ha
  · exact hs'.fit_false (x:=x) (a:=b) (b:=a) (c:=c) (by omega) (by omega) h0 ha
  · exact hs'.fit_false (x:=x) (a:=b) (b:=c) (c:=a) (by omega) (by omega) h0 ha
  · exact hs'.fit_false (x:=x) (a:=c) (b:=a) (c:=b) (by omega) (by omega) h0 ha
  · exact hs'.fit_false (x:=x) (a:=c) (b:=b) (c:=a) (by omega) (by omega) h0 ha

theorem centers_of_coverage {ss : List Row} (h : ∀ s ∈ ss, s.Sound) (hc : Coverage ss) :
    CenterInput := by
  intro x a b c hl _ _ ht
  rcases ht with ht|ht|⟨ha,ht⟩
  · exact covered_false h hc.1 hl (by simp) ht
  · exact covered_false h hc.2.1 hl (by simp) ht
  · exact covered_false h hc.2.2 hl (by intro;omega) ht

end FourOnes.Character
end

section
namespace FourOnes.Character

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private def proofData81 : PLift (Coverage rows) := ⟨by decide +kernel⟩
theorem orderedCoverage : Coverage rows := proofData81.down

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem centers : FamilyFast.CenterInput := centers_of_coverage rows_sound orderedCoverage

end FourOnes.Character
namespace FourOnes

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem familyInput : FamilyInput := FamilyFast.family_of_centers Character.centers

end FourOnes
end

open ResidueFamilies.FourOnes

theorem result : _root_.FourOnes.Reduction.ResidueClassification := by
  intro x a b c ha hab hbc hl hc hs
  have he : Expansion x a b c := ⟨by omega,hab,hbc,hs⟩
  have h : Large x a b c := ⟨he, hl⟩
  exact familyInput x a b c h hc (by omega)

end ResidueFamilies
