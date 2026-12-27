import BBM.BinaryDigits
import BBM.Squares.Lifting

/-!
# Reductions for odd squares with four binary ones

The digit count determines three positive exponents. After the initial cases,
the residue sieve forces two of the exponents to agree modulo 5040. Lifting
the residues gives two lower bounds, which simultaneous approximation excludes.

See also [Aloui et al., Conjecture 2](https://arxiv.org/abs/2203.05451).
-/

namespace BBM.Squares.Reduction

theorem mod8_square {x : ℕ} (hx : Odd x) : x^2 % 8 = 1 := by
  have hx' := Nat.odd_iff.mp hx
  rw [sq, Nat.mul_mod]
  rcases (by omega : x%8=1 ∨ x%8=3 ∨ x%8=5 ∨ x%8=7) with h|h|h|h <;>
    rw [h]

/-! ## The cases in the proof -/

/-- The ordered positions of the three positive powers in an odd square. -/
def Expansion (x a b c : ℕ) : Prop :=
  3 ≤ a ∧ a < b ∧ b < c ∧ x^2 = 1 + 2^a + 2^b + 2^c

def Large (x a b c : ℕ) : Prop := Expansion x a b c ∧ 2048 ≤ c

/-- A repeated residue together with one of the three possible linear relations. -/
def Family (e f g : ℕ) : Prop :=
  e % 5040 = f % 5040 ∧
    ((2 * e) % 5040 = g % 5040 ∨ (e + 3) % 5040 = (2 * g) % 5040 ∨
      ((e + g + 3) % 5040 = 0 ∧ g % 2 = 0))

/-- The pair of repeated residues can occupy any two positions. -/
def Families (a b c : ℕ) : Prop :=
  Family a b c ∨ Family a c b ∨ Family b c a

def InitialCases : Prop :=
  ∀ x a b c : ℕ, 3 ≤ a → a < b → b < c → x^2 = 1 + 2^a + 2^b + 2^c →
    (c < 2048 ∨ c % 2 = 0 ∨ a = 3) → x = 13 ∨ x = 15 ∨ x = 47 ∨ x = 111

def AnalyticExclusion : Prop :=
  ∀ x a b c : ℕ, 16 ≤ a → a < b → b < c → 28 * 10^23 ≤ c → c % 2 = 1 →
    x^2 ≠ 1 + 2^a + 2^b + 2^c

def ResidueClassification : Prop :=
  ∀ x a b c : ℕ, 4 ≤ a → a < b → b < c → 2048 ≤ c → c % 2 = 1 →
    x^2 = 1 + 2^a + 2^b + 2^c →
    8 ≤ a ∧ a ≠ 10 ∧ a ≠ 11 ∧ Families a b c

/-- Both lifting arguments start with precisely these hypotheses. -/
def BoundOnFamilies (bound : ℕ → ℕ → Prop) : Prop :=
  ∀ x a b c : ℕ, 4 ≤ a → a < b → b < c → 2048 ≤ c → c % 2 = 1 →
    x^2 = 1 + 2^a + 2^b + 2^c →
    8 ≤ a → a ≠ 10 → a ≠ 11 → Families a b c → bound a c

def LargestExponentBound : Prop := BoundOnFamilies fun _ c => 28 * 10^23 ≤ c

def SmallestExponentBound : Prop := BoundOnFamilies fun a _ => 16 ≤ a

/-! ## Tests at the remaining small exponents -/

/-- A nontrivial ternary digit gives a quadratic nonresidue. -/
def TernaryTests : Prop :=
  ∀ (a : ℕ) (B C : ℤ) (i j k : ℕ), 4≤k → i<3 → j<3 → (i≠0 ∨ j≠0) →
    ((a=8 ∧ B=C ∧ i+j≠3 ∧ (B=13 ∨ (B= -11 ∧ i≠0 ∧ j≠0))) ∨
       (a=13 ∧ B=13 ∧ (C=8 ∨ (C= -16 ∧ i≠0 ∧ j≠0 ∧ i≠j)))) →
    let t := (Lifting.period a B C).toNat * 3^k
    let N := t * 3
    ∃ q : ℕ, (2 : ZMod q)^N = 1 ∧
      jacobiSym ((1+2^a+2^((B+t*i)%N).toNat+2^((C+t*j)%N).toNat : ℕ) : ℤ) q = -1

/-- Three exceptional cases and the binary tests at the remaining centers. -/
def BinaryTests : Prop :=
  (∀ x b c : ℕ, Int.ModEq 1149129604657548554040 b 15 →
    Int.ModEq 1149129604657548554040 c 9 → x^2=1+2^15+2^b+2^c → b=15 ∧ c=9) ∧
    (∀ x b c : ℕ, b%5040=9 → c%5040=5028 → x^2 ≠ 1+2^9+2^b+2^c) ∧
    (∀ x b c : ℕ, b%5040=21 → c%5040=21 → x^2=1+2^12+2^b+2^c → b=21 ∧ c=21) ∧
    (∀ (a : ℕ) (B C : ℤ), ((a=9 ∧ B=15 ∧ C=15) ∨ (a=13 ∧ B=23 ∧ C=23) ∨ (a=15 ∧ B=27 ∧ C=27)) →
    ∀ k i j : ℕ, i<2 → j<2 → (i≠0 ∨ j≠0) →
    let t : ℕ := 27720 * 2^k
    let N := t * 2
    ∃ q : ℕ, (2 : ZMod q)^N = 1 ∧
      jacobiSym ((1+2^a+2^((B+t*i)%N).toNat+2^((C+t*j)%N).toNat : ℕ) : ℤ) q = -1)

def SmallExponentReduction : Prop :=
  TernaryTests → BinaryTests → SmallestExponentBound

/-! ## Assembling the forward implication -/

/-- Outside the initial cases, the two lower bounds contradict the analytic estimate. -/
theorem assemble (initial : InitialCases) (sieve : ResidueClassification)
    (high : LargestExponentBound) (low : SmallestExponentBound) (exclude : AnalyticExclusion)
    {x a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^c) :
    x = 13 ∨ x = 15 ∨ x = 47 ∨ x = 111 := by
  have ho : Odd x := by
    rw [← Nat.odd_pow_iff (e := 2) (by decide), hsq]
    exact ((BBM.odd_weight_four_iff _).mpr ⟨a, b, c, ha, hab, hbc, rfl⟩).1
  have ha : 3 ≤ a := BBM.le_first_position (l := 3) ha hab hbc (by
    rw [← hsq]
    exact mod8_square ho)
  by_cases early : c < 2048 ∨ c % 2 = 0 ∨ a = 3
  · exact initial x a b c ha hab hbc hsq early
  have ha' : 4 ≤ a := by omega
  have hc : 2048 ≤ c := by omega
  have hodd : c % 2 = 1 := by omega
  obtain ⟨h8, h10, h11, hf⟩ := sieve x a b c ha' hab hbc hc hodd hsq
  have hmin : 16 ≤ a := low x a b c ha' hab hbc hc hodd hsq h8 h10 h11 hf
  have hmax : 28 * 10^23 ≤ c := high x a b c ha' hab hbc hc hodd hsq h8 h10 h11 hf
  exact (exclude x a b c hmin hab hbc hmax hodd hsq).elim

end BBM.Squares.Reduction
