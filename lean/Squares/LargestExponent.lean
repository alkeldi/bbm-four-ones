import Squares.Reductions
import Squares.QuadraticCharacters

/-!
# A lower bound on the largest exponent

Lift a repeated pair of residues to many moduli. In the exceptional case
the matching pair can change with the prime, so use two quadratic invariants.
-/

namespace LargestExponent

open FourOnes.Reduction (Expansion Family Families)
open QuadraticCharacters (cancellation checkSign sign_ok)

/-! ## Residue tests for a fixed pair -/

namespace PairTree

abbrev Plan := List (Nat × List Nat)
abbrev Leaves := List (Nat × Nat × Nat × Nat × Nat)

def residue (q p u i j k : Nat) : Nat :=
  let a := Nat.mod (Nat.pow 2 (Nat.mul q u)) p
  let z := Nat.mod (Nat.pow 2 5040) p
  Nat.mod (Nat.add 1 (Nat.mul (Nat.mul 8 a)
    (Nat.add (Nat.mul a (Nat.add (Nat.pow z i) (Nat.pow z j))) (Nat.pow z k)))) p

def exp (s e p : Nat) : Nat :=
  if Nat.ble p 2048 then Nat.mod (Nat.pow s e) p else
  Nat.mod (Nat.mul (Nat.pow (Nat.mod (Nat.pow s (Nat.div e 256)) p) 256)
    (Nat.pow s (Nat.mod e 256))) p

def exclude (q u i j k p : Nat) : Bool :=
  Nat.ble 2 (exp (residue q p u i j k) (Nat.div p 2) p)

def skip (q d u : Nat) : Bool :=
  (Nat.beq (Nat.mod d 4) 0 && Nat.beq (Nat.mod (Nat.add 3 (Nat.mul q u)) 4) 2) ||
  (Nat.beq (Nat.mod d 2520) 0 && Nat.beq (Nat.mod u 2520) 0)

def loop (f : Nat → Bool) : Nat → Bool := Nat.rec true (fun i a => f i && a)

def visit (q : Nat) (leaves : Leaves) : Plan → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, u, i, j, k => leaves.contains (q,u,i,j,k)
  | (n,ps)::tail, d, u, i, j, k =>
    loop (fun r =>
      let v := Nat.add u (Nat.mul d r)
      let m := Nat.mul d n
      skip q m v || ps.any (exclude q v i j k) || visit q leaves tail m v i j k) n

def test (q : Nat) (ls : Leaves) (plan : Plan) := visit q ls plan 1 0

def batch (q : Nat) (f : Nat → Nat → Nat → Bool) (lo len : Nat) : Bool :=
  loop (fun a => let i := Nat.add a lo
                 loop (fun j => loop (f i j) q) i) len

def Verified (q : Nat) (f : Nat → Nat → Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ j, j < i → ∀ k, k < q → f i j k = true

theorem loop_ok {f : Nat → Bool} {n : Nat} (h : loop f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intros; omega
  | succ n ih =>
    change (f n && loop f n) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = n
    · exact he ▸ h.1
    · exact ih h.2 i (by omega)

theorem block {q : Nat} {f : Nat → Nat → Nat → Bool} (lo len : Nat)
    (h : batch q f lo len = true) : Verified q f lo (lo+len) := by
  intro i hi hi' j hj k hk
  have step := loop_ok h (i-lo) (by omega)
  change loop (fun j => loop (f (i-lo+lo) j) q) (i-lo+lo) = true at step
  rw [Nat.sub_add_cancel hi] at step
  exact loop_ok (loop_ok step j hj) k hk

theorem glue {q : Nat} {f : Nat → Nat → Nat → Bool} {lo mid hi : Nat}
    (a : Verified q f lo mid) (b : Verified q f mid hi) : Verified q f lo hi := by
  intro i h₁ h₂
  by_cases h : i < mid
  · exact a i h₁ h
  · exact b i (by omega) h₂

def valid (q : ℕ) : Plan → ℕ → Bool
  | [], d => d == 5040
  | (n,ps)::tail, d => decide (0<n) &&
      (ps.all fun p => decide p.Prime && (2^(q*(d*n))%p==1)) && valid q tail (d*n)

end PairTree

namespace PairLift

theorem cancel {x e f g : ℕ} (hs : x^2 = 1+2^e+2^f+2^g)
    (hne : e ≠ f) (hmod : e%4 = f%4) : g%4 ≠ 2 := by
  rcases lt_or_gt_of_ne hne with hef | hfe
  · exact cancellation x e f g hef hmod hs
  · rw [add_right_comm 1 (2^e) (2^f)] at hs
    exact cancellation x f e g hfe hmod.symm hs

end PairLift

/-! ## Bounds from simultaneous congruences -/

namespace FourOnesEarly

def firstPrimes : List ℕ :=
  [11,13,17,19,23,29,31,37,41,43,47,53,59,61]

def morePrimes : List ℕ :=
  firstPrimes ++ [67,71,73,79,83,89,97,101,103,107,109,113]

def P : ℤ := 2814921152625767303598480
def Q : ℤ := 150524069716274322800691458531160297587022319

theorem lcm_bound (l : List ℕ) (z : ℤ) (h : ∀ d ∈ l, (d : ℤ) ∣ z) :
    ((l.foldr Nat.lcm 1 : ℕ) : ℤ) ∣ z := by
  apply Int.dvd_natAbs.mp
  rw [Int.natCast_dvd_natCast]
  induction l with
  | nil => exact one_dvd _
  | cons n l ih =>
    apply Nat.lcm_dvd
    · exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (h n (by simp)))
    · exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem pairProduct :
    (((firstPrimes.map (5040 * ·)).foldr Nat.lcm 1 : ℕ) : ℤ) = P := by
  decide +kernel

theorem tripleProduct : ((morePrimes.foldr Nat.lcm 1 : ℕ) : ℤ) = Q := by
  decide +kernel

theorem fixedPair {e f c : ℤ} (he : 0 < e) (hef : e < f) (hf : f ≤ c)
    (sieve : ∀ q ∈ firstPrimes, e ≡ f [ZMOD 5040 * (q : ℤ)]) : P < c := by
  have hp : P ∣ f-e := by
    rw [← pairProduct]
    apply lcm_bound
    intro n hn
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hn
    simpa using Int.modEq_iff_dvd.mp (sieve q hq)
  have := Int.le_of_dvd (sub_pos.mpr hef) hp
  omega

def switched (q A B C : ℤ) : Prop :=
  ∃ t : ℤ,
    (A ≡ t [ZMOD q] ∧ B ≡ 2*t [ZMOD q] ∧ C ≡ 2*t [ZMOD q]) ∨
    (A ≡ 2*t [ZMOD q] ∧ B ≡ t [ZMOD q] ∧ C ≡ 2*t [ZMOD q]) ∨
    (A ≡ 2*t [ZMOD q] ∧ B ≡ 2*t [ZMOD q] ∧ C ≡ t [ZMOD q])

theorem switched.swap {q A B C : ℤ} (h : switched q A B C) : switched q A C B := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  rcases ht with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact .inl ⟨ha,hc,hb⟩
  · exact .inr (.inr ⟨ha,hc,hb⟩)
  · exact .inr (.inl ⟨ha,hc,hb⟩)

def invariant (A B C : ℤ) := (A-B)*(2*A+2*B-3*C)

theorem switched.dvd {q A B C : ℤ} (h : switched q A B C) : q ∣ invariant A B C := by
  obtain ⟨t,ht⟩ := h
  rcases ht with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,_⟩
  · apply dvd_mul_of_dvd_right
    apply Int.modEq_iff_dvd.mp
    exact (hc.mul_left 3).trans (by
      rw [show (3:ℤ)*(2*t) = 2*t+2*(2*t) by ring]
      exact ((ha.mul_left 2).add (hb.mul_left 2)).symm)
  · apply dvd_mul_of_dvd_right
    apply Int.modEq_iff_dvd.mp
    exact (hc.mul_left 3).trans (by
      rw [show (3:ℤ)*(2*t) = 2*(2*t)+2*t by ring]
      exact ((ha.mul_left 2).add (hb.mul_left 2)).symm)
  · exact dvd_mul_of_dvd_left (Int.modEq_iff_dvd.mp (hb.trans ha.symm)) _

theorem switchedProduct {A B C : ℤ} (h : ∀ q ∈ morePrimes, switched q A B C) :
    Q ∣ invariant A B C := by
  rw [← tripleProduct]
  exact lcm_bound _ _ (fun q hq => (h q hq).dvd)

theorem switchedLower {A B C : ℤ} (ha : 0 ≤ A) (hab : A < B) (hbc : B < C)
    (sieve : ∀ q ∈ morePrimes, switched q A B C) : Q ≤ 3*C^2 := by
  have aux : ∀ X Y : ℤ, A < X → X ≤ C → |2*A+2*X-3*Y| ≤ 3*C →
      Q ∣ invariant A X Y → 2*A+2*X-3*Y ≠ 0 → Q ≤ 3*C^2 := by
    intro X Y hax hxc hbound hd hn
    have hn' : invariant A X Y ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hax.ne) hn
    calc
      Q ≤ |invariant A X Y| := by
        apply Int.le_of_dvd (abs_pos.mpr hn')
        rw [← Int.natCast_natAbs,Int.dvd_natAbs]
        exact hd
      _ ≤ C*(3*C) := by
        rw [invariant, abs_mul]
        exact mul_le_mul (abs_le.mpr (by constructor <;> omega)) hbound
          (abs_nonneg _) (by omega)
      _ = 3*C^2 := by ring
  by_cases h : 2*A+2*B-3*C = 0
  · exact aux C B (by omega) le_rfl (abs_le.mpr (by constructor <;> omega))
      (switchedProduct (fun q hq => (sieve q hq).swap)) (by omega)
  · exact aux B C hab hbc.le (abs_le.mpr (by constructor <;> omega)) (switchedProduct sieve) h

theorem switchingPair {A B C : ℤ} (ha : 0 ≤ A) (hab : A < B) (hbc : B < C)
    (sieve : ∀ q ∈ morePrimes, switched q A B C) : P < 3 + 2520*C := by
  have h := switchedLower ha hab hbc sieve
  unfold Q at h
  unfold P
  by_contra hf
  have hc : C ≤ 1117032203422923533173 := by omega
  nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 1117032203422923533173 + C by omega)]

end FourOnesEarly

namespace FourOnes
open FourOnesEarly

def PairInput : Prop :=
  ∀ x e f g : ℕ, x^2=1+2^e+2^f+2^g → Family e f g → e%2=1 →
  e%2520 ≠ g%2520 → ∀ q ∈ firstPrimes, (e:ℤ) ≡ f [ZMOD 5040*(q:ℤ)]

def Special (a b c : ℕ) : Prop :=
  (a%5040=3 ∧ b%5040=3 ∧ (c%5040=3 ∨ c%5040=2523)) ∨
  (a%5040=3 ∧ c%5040=3 ∧ b%5040=2523) ∨
  (b%5040=3 ∧ c%5040=3 ∧ a%5040=2523)

def SwitchInput : Prop :=
  ∀ x a b c : ℕ, x^2=1+2^a+2^b+2^c → Special a b c →
  ∀ q ∈ morePrimes, switched q (((a:ℤ)-3)/2520) (((b:ℤ)-3)/2520) (((c:ℤ)-3)/2520)

lemma splitPair {x e f g c : ℕ} (pair : PairInput) (hs : x^2=1+2^e+2^f+2^g)
    (he : 0<e) (hef : e<f) (hfc : f≤c) (odd : e%2=1 ∨ f%2=1 ∨ g%2=1)
    (hf : Family e f g) :
    FourOnesEarly.P < (c:ℤ) ∨ (e%5040=3 ∧ f%5040=3 ∧ (g%5040=3 ∨ g%5040=2523)) := by
  by_cases h : e%2520 = g%2520
  · right
    unfold Family at hf
    omega
  · left
    have ho : e%2=1 := by unfold Family at hf; omega
    exact fixedPair (by exact_mod_cast he) (by exact_mod_cast hef) (by exact_mod_cast hfc)
      (pair x e f g hs hf ho h)

theorem highest (pair : PairInput) (switches : SwitchInput) {x a b c : ℕ}
    (hex : Expansion x a b c) (hc : c%2=1) (hf : Families a b c) : FourOnesEarly.P < (c:ℤ) := by
  obtain ⟨ha,hab,hbc,hs⟩ := hex
  have h : FourOnesEarly.P < (c:ℤ) ∨ Special a b c := by
    rcases hf with hf|hf|hf
    · exact (splitPair pair hs (by omega) hab hbc.le (by omega) hf).imp_right Or.inl
    · rw [add_right_comm (1+2^a)] at hs
      rcases splitPair pair hs (by omega) (lt_trans hab hbc) (le_refl c) (by omega) hf with h|h
      · exact Or.inl h
      · right; unfold Special; omega
    · rw [show 1+2^a+2^b+2^c = 1+2^b+2^c+2^a by omega] at hs
      rcases splitPair pair hs (by omega) hbc (le_refl c) (by omega) hf with h|h
      · exact Or.inl h
      · right; unfold Special; omega
  rcases h with h|h
  · exact h
  · have sieve := switches x a b c hs h
    unfold Special at h
    have h' := switchingPair (by omega) (by omega) (by omega) sieve
    omega

end FourOnes

/-! ## Lifting the two equal residues -/

namespace PairLift

def Covers (q : ℕ) : Prop :=
  ∀ u i j k : ℕ, u<5040 → u%2520≠0 → (3+q*u)%4≠2 →
    i<q → j < i → k<q →
    ∃ p : ℕ, (2:ZMod p)^(5040*q)=1 ∧
      ¬IsSquare (1 + (2:ZMod p)^(3+2*q*u+5040*i) +
        2^(3+2*q*u+5040*j) + 2^(3+q*u+5040*k))

private theorem lift {e r q : ℕ} (h : e%5040=r%5040) (hq : 0<q) :
    ∃ i<q, e ≡ r + 5040*i [MOD 5040*q] := by
  let y := r/5040
  let z := e/5040
  let t := z+q-y%q
  have ht : y%q+t=z+q := Nat.add_sub_of_le ((Nat.mod_lt y hq).le.trans (Nat.le_add_left q z))
  have he : z ≡ y+t%q [MOD q] := by
    have he' := (Nat.mod_modEq y q).add (Nat.mod_modEq t q).symm
    rw [ht] at he'
    exact Nat.add_modEq_right.symm.trans he'
  have H := (he.mul_left' 5040).add_left (e%5040)
  unfold y z at H
  rw [Nat.mod_add_div, h, mul_add, ←add_assoc, Nat.mod_add_div] at H
  exact ⟨t%q,Nat.mod_lt _ hq,H⟩

private def LocalSquare (q e f g : ℕ) : Prop :=
  ∀ p : ℕ, (2:ZMod p)^(5040*q)=1 →
    IsSquare (1+(2:ZMod p)^e+2^f+2^g)

private theorem cover_lift {q u i j k e f g : ℕ} (c : Covers q)
    (hu : u<5040) (hu' : u%2520≠0) (hw : (3+q*u)%4≠2)
    (hi : i<q) (hj : j < i) (hk : k<q)
    (he : e ≡ 3+2*q*u+5040*i [MOD 5040*q])
    (hf : f ≡ 3+2*q*u+5040*j [MOD 5040*q])
    (hg : g ≡ 3+q*u+5040*k [MOD 5040*q])
    (hs : LocalSquare q e f g) : False := by
  obtain ⟨p,hp,hbad⟩ := c u i j k hu hu' hw hi hj hk
  exact hbad (by rw [←pow_eq_pow_of_modEq he hp,←pow_eq_pow_of_modEq hf hp,
    ←pow_eq_pow_of_modEq hg hp]; exact hs p hp)

private theorem normalized {q e f g : ℕ} (c : Covers q)
    (hq : 0<q) (hc : q.Coprime 5040)
    (hef : e%5040=f%5040) (hd : e%2520≠g%2520)
    (he : (e+3)%5040=(2*g)%5040) (hg : g%4≠2)
    (hs : LocalSquare q e f g) : e ≡ f [MOD 5040*q] := by
  obtain ⟨u,hu,hm⟩ := Nat.exists_mul_mod_eq_of_coprime (g+5037) hc (by decide)
  have hu' : u%2520≠0 := by
    intro hz
    have hx : (q*u)%2520=0 := by rw [Nat.mul_mod,hz,mul_zero, Nat.zero_mod]
    omega
  have hw : (3+q*u)%4≠2 := by omega
  have hr : e%5040=(3+2*q*u)%5040 := by rw [mul_assoc]; omega
  have hw' : g%5040=(3+q*u)%5040 := by omega
  obtain ⟨i,hi,ei⟩ := lift hr hq
  obtain ⟨j,hj,fj⟩ := lift (hef.symm.trans hr) hq
  obtain ⟨k,hk,gk⟩ := lift hw' hq
  rcases lt_trichotomy i j with h|h|h
  · apply False.elim
    apply cover_lift c hu hu' hw hj h hk fj ei gk
    intro p hp
    rw [add_right_comm 1]
    exact hs p hp
  · subst j
    exact ei.trans fj.symm
  · exact (cover_lift c hu hu' hw hi h hk ei fj gk hs).elim

private theorem translated {x e f g q t : ℕ}
    (hs : x^2=1+2^e+2^f+2^g) (ht : t%2=0) (hg : g+t ≡ 0 [MOD 5040*q]) :
    LocalSquare q (e+t) (f+t) t := by
  intro p hp
  have hz := pow_eq_pow_of_modEq hg hp
  rw [pow_zero,pow_add] at hz
  refine ⟨(x:ZMod p)*2^(t/2),?_⟩
  rw [←sq,mul_pow, ←pow_mul,show t/2*2=t by omega,← Nat.cast_pow,hs]
  push_cast
  rw [pow_add,pow_add]
  linear_combination -hz

theorem pair (h : ∀ q ∈ FourOnesEarly.firstPrimes, Covers q) :
    FourOnes.PairInput := by
  intro x e f g hs hf ho hd q hq
  have hq' : 0<q ∧ q.Coprime 5040 :=
    (by decide +kernel : ∀ z ∈ FourOnesEarly.firstPrimes, 0<z ∧ z.Coprime 5040) q hq
  suffices e ≡ f [MOD 5040*q] by simpa using Int.natCast_modEq_iff.mpr this
  by_cases he : e=f
  · exact he ▸ Nat.ModEq.refl _
  obtain ⟨hef,hfam⟩ := hf
  have hx := cancel hs he (by omega)
  rcases hfam with h1|h2|⟨h3,hev⟩
  · omega
  · apply normalized (h q hq) hq'.1 hq'.2 hef hd h2 hx
    intro p _
    refine ⟨(x:ZMod p),?_⟩
    rw [←sq,←Nat.cast_pow,hs]
    push_cast
    rfl
  · let t := 5040*q - g%(5040*q)
    have ht : g+t ≡ 0 [MOD 5040*q] := by
      have hu := (Nat.mod_modEq g (5040*q)).add_right t
      rw [show g%(5040*q)+t = 5040*q by
        exact Nat.add_sub_of_le (Nat.mod_lt g (Nat.mul_pos (by decide) hq'.1)).le] at hu
      exact hu.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    have hr : (g+t)%5040=0 := ht.of_dvd (dvd_mul_right _ _)
    have ht2 : t%2=0 := by omega
    have H := normalized (h q hq) hq'.1 hq'.2 (e:=e+t) (f:=f+t) (g:=t)
      (by omega) (by omega) (by omega) (by omega) (translated hs ht2 ht)
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) H

end PairLift

namespace PairTree

def Bad (q u i j k : ℕ) : Prop :=
  ∃ p : ℕ, (2:ZMod p)^(5040*q)=1 ∧
    ¬IsSquare (1 + (2:ZMod p)^(3+2*q*u+5040*i) +
      2^(3+2*q*u+5040*j) + 2^(3+q*u+5040*k))

private theorem exp_eq (s e p : ℕ) : exp s e p = s^e % p := by
  unfold exp
  split
  · rfl
  change ((s^(e/256)%p)^256*s^(e%256))%p = s^e%p
  rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add,
    Nat.mul_comm (e/256),Nat.div_add_mod]

set_option exponentiation.threshold 5040 in
private theorem residue_eq {q p v u m i j k : ℕ}
    (hpow : (2:ZMod p)^(q*m)=1) (hu : u ≡ v [MOD m]) :
    (residue q p v i j k : ZMod p) =
      1 + 2^(3+2*q*u+5040*i) + 2^(3+2*q*u+5040*j) + 2^(3+q*u+5040*k) := by
  change (((1 + 8 * (2^(q*v)%p) *
    ((2^(q*v)%p) * ((2^5040%p)^i + (2^5040%p)^j) + (2^5040%p)^k))%p : ℕ) : ZMod p) = _
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rw [← pow_eq_pow_of_modEq (hu.mul_left' q) hpow, mul_assoc 2 q u, two_mul]
  simp only [pow_add, pow_mul (2:ZMod p) 5040]
  ring

theorem eliminated {q p v u m i j k : ℕ} (hp : p.Prime)
    (hper : 2^(q*m)%p=1) (hd : m ∣ 5040) (hu : u ≡ v [MOD m])
    (h : exclude q v i j k p=true) : Bad q u i j k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpow : (2:ZMod p)^(q*m) = 1 := by
    have ht := congrArg (fun n : ℕ => (n:ZMod p)) hper
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using ht
  refine ⟨p, ?_, ?_⟩
  · obtain ⟨z,hz⟩ := hd
    rw [mul_comm 5040 q,hz,← mul_assoc,pow_mul,hpow,one_pow]
  rw [← residue_eq hpow hu]
  intro hsq
  let s := residue q p v i j k
  rw [exclude,Nat.ble_eq,exp_eq] at h
  change 2 ≤ s^(p/2)%p at h
  have h₂ := hp.two_le
  have he : (s:ZMod p)^(p/2) = 0 ∨ (s:ZMod p)^(p/2) = 1 := by
    by_cases hz : (s:ZMod p) = 0
    · exact .inl (by rw [hz, zero_pow (by omega : p/2 ≠ 0)])
    · exact .inr ((ZMod.euler_criterion p hz).mp hsq)
  rw [← Nat.cast_pow] at he
  rcases he with he|he
  · have ht := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_zero] at ht
    omega
  · have ht := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_one] at ht
    omega

private theorem valid_dvd {q d : ℕ} {plan : Plan} (h : valid q plan d = true) :
    d ∣ 5040 := by
  induction plan generalizing d with
  | nil =>
    have : d = 5040 := by simpa only [valid,beq_iff_eq] using h
    exact this ▸ dvd_refl _
  | cons head tail ih =>
    rcases head with ⟨n,ps⟩
    rw [valid,Bool.and_eq_true] at h
    exact (dvd_mul_right d n).trans (ih h.2)

private theorem no_skip {u v m q : ℕ} (hc : u ≡ v [MOD m])
    (hu : u%2520 ≠ 0) (hw : (3+q*u)%4 ≠ 2) : skip q m v ≠ true := by
  intro hs
  simp only [skip,Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hs
  change (m%4 = 0 ∧ (3+q*v)%4 = 2) ∨ (m%2520 = 0 ∧ v%2520 = 0) at hs
  rcases hs with ⟨h,h'⟩|⟨h,h'⟩
  · have he := ((hc.of_dvd (Nat.dvd_of_mod_eq_zero h)).mul_left q).add_left 3
    exact hw (Eq.trans he h')
  · exact hu (Eq.trans (hc.of_dvd (Nat.dvd_of_mod_eq_zero h)) h')

private theorem refine_mod {u v d n : ℕ} (hv : v < d) (hc : u ≡ v [MOD d])
    (hn : 0 < n) : ∃ r < n, v + d*r < d*n ∧ u ≡ v + d*r [MOD d*n] := by
  have hr := Nat.mod_lt (u/d) hn
  refine ⟨_,hr,?_,?_⟩
  · calc
      v + d*(u/d%n) < d + d*(u/d%n) := Nat.add_lt_add_right hv _
      _ = d*(u/d%n+1) := by ring
      _ ≤ d*n := Nat.mul_le_mul_left _ hr
  · have he : u%d=v := Eq.trans hc (Nat.mod_eq_of_lt hv)
    have ht := ((Nat.mod_modEq (u/d) n).mul_left' d).add_left v
    rw [←he,Nat.mod_add_div,he] at ht
    exact ht.symm

private theorem visit_ok {q u i j k d v : ℕ} {ls : Leaves} {plan : Plan}
    (hvalid : valid q plan d = true)
    (hvisit : visit q ls plan d v i j k = true)
    (hls : ∀ a b c e, (q,a,b,c,e) ∈ ls → Bad q a b c e)
    (hlt : u<5040) (hu : u%2520 ≠ 0) (hw : (3+q*u)%4 ≠ 2)
    (hv : v<d) (hc : u ≡ v [MOD d]) : Bad q u i j k := by
  induction plan generalizing d v with
  | nil =>
    have he : d = 5040 := by simpa only [valid,beq_iff_eq] using hvalid
    subst d
    have he' : u=v := by
      simpa only [Nat.ModEq,Nat.mod_eq_of_lt hv,Nat.mod_eq_of_lt hlt] using hc
    subst v
    rw [visit,List.contains_iff_mem] at hvisit
    exact hls _ _ _ _ hvisit
  | cons head tail ih =>
    rcases head with ⟨n,ps⟩
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hvalid
    obtain ⟨⟨hn,hprimes⟩,htail⟩ := hvalid
    obtain ⟨r,hr,hrv,hrc⟩ := refine_mod hv hc hn
    rw [visit] at hvisit
    have h := loop_ok hvisit r hr
    change (skip q (d*n) (v+d*r) || ps.any (exclude q (v+d*r) i j k) ||
      visit q ls tail (d*n) (v+d*r) i j k) = true at h
    rw [Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with (hs|hp)|ht
    · exact (no_skip hrc hu hw hs).elim
    · obtain ⟨p,hp,hfail⟩ := List.any_eq_true.mp hp
      have hh := hprimes p hp
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
      exact eliminated hh.1 hh.2 (valid_dvd htail) hrc hfail
    · exact ih htail ht hrv hrc

theorem certify {q : ℕ} {plan : Plan} {ls : Leaves}
    (hvalid : valid q plan 1 = true) (hverified : Verified q (test q ls plan) 0 q)
    (hls : ∀ u i j k, (q,u,i,j,k) ∈ ls → Bad q u i j k) : PairLift.Covers q := by
  intro u i j k hlt hu hw hi hj hk
  exact visit_ok hvalid (hverified i (Nat.zero_le _) hi j hj k hk) hls hlt hu hw
    (by decide) (show u ≡ 0 [MOD 1] by unfold Nat.ModEq; omega)

end PairTree

/-! ## Certificates for primes from 11 to 61 -/

namespace PairTree
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan11 : Plan := [(1, [23, 89]), (2, [683]), (2, [397, 2113]), (2, [353]), (3, [67, 7393, 20857]), (5, [661, 881, 2971, 3191, 3301, 8581, 109121, 148721]), (3, [199, 991, 5347, 153649]), (7, [463, 617, 2311, 3697, 4621, 8317, 9241, 14323]), (2, [3169, 29569])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left11 : Leaves := [(11, 1680, 6, 1, 1), (11, 1680, 8, 5, 5)]
private def checked11part0 : PLift (Verified 11 (test 11 left11 plan11) 0 11) :=
  ⟨(block 0 11 (by decide +kernel))⟩
theorem checked11 : Verified 11 (test 11 left11 plan11) 0 11 :=
  checked11part0.down

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan13 : Plan := [(1, [8191]), (2, [2731]), (2, [53, 157, 1613]), (3, [79, 313, 1249, 3121, 21841, 121369]), (3, [937, 6553, 7489, 21061, 86113]), (7, [547, 911, 1093, 4733, 11467, 224771]), (2, [1873, 26209]), (5, [131, 521, 1171, 2341, 11701, 16381, 24571, 42641, 196561]), (2, [])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left13 : Leaves := []
private def checked13part0 : PLift (Verified 13 (test 13 left13 plan13) 0 13) :=
  ⟨(block 0 13 (by decide +kernel))⟩
theorem checked13 : Verified 13 (test 13 left13 plan13) 0 13 :=
  checked13part0.down

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan17 : Plan := [(1, [131071]), (2, [43691]), (2, [137, 953, 26317]), (3, [103, 307, 409, 2143, 2857, 3061, 6529, 11119, 13669]), (5, [1021, 4421, 12241, 51001, 106591]), (7, [239, 2381, 3571, 4999, 9521, 12853, 14281, 20231]), (6, [613, 919, 1361, 1531, 6121, 6427, 8161]), (2, [24481, 88129])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left17 : Leaves := [(17, 1260, 2, 1, 2), (17, 1260, 12, 6, 12), (17, 1260, 14, 7, 14)]
private def checked17part0 : PLift (Verified 17 (test 17 left17 plan17) 0 17) :=
  ⟨(block 0 17 (by decide +kernel))⟩
theorem checked17 : Verified 17 (test 17 left17 plan17) 0 17 :=
  checked17part0.down

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan19 : Plan := [(2, [174763]), (2, [229, 457]), (2, [1217, 148961]), (3, [571, 32377, 90289, 131101, 160969]), (5, [191, 761, 2281, 4561, 54721, 185821]), (3, [6841, 13681, 25309]), (7, [1597, 2129, 4523, 4789, 11971, 47881, 63841, 185137]), (2, [3041, 109441])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left19 : Leaves := [(19, 1680, 2, 1, 2)]
private def checked19part0 : PLift (Verified 19 (test 19 left19 plan19) 0 19) :=
  ⟨(block 0 19 (by decide +kernel))⟩
theorem checked19 : Verified 19 (test 19 left19 plan19) 0 19 :=
  checked19part0.down

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan23 : Plan := [(1, [47, 178481]), (4, [277, 1013, 1657, 30269]), (5, [461, 691, 5981, 14951]), (3, [139, 1381]), (2, [5521, 16561]), (3, [829, 3313, 12421, 18217, 45541, 79903]), (7, [967, 1289, 1933, 3221, 4831, 9661, 51521]), (2, [])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left23 : Leaves := []
private def checked23part0 : PLift (Verified 23 (test 23 left23 plan23) 0 23) :=
  ⟨(glue (block 0 18 (by decide +kernel))
    (block 18 5 (by decide +kernel)))⟩
theorem checked23 : Verified 23 (test 23 left23 plan23) 0 23 :=
  checked23part0.down

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan29 : Plan := [(1, [233, 1103, 2089]), (2, [59]), (3, [4177]), (2, [349, 29581]), (2, [59393, 82129]), (2, [929, 5569, 8353, 75169]), (5, [1741, 6961, 9281, 13921, 17401, 168781]), (7, [2437, 6091, 19489, 36541, 97441, 136417]), (3, [523, 7309, 41761, 51157, 87697, 109621, 146161])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left29 : Leaves := []
private def checked29part0 : PLift (Verified 29 (test 29 left29 plan29) 0 29) :=
  ⟨(glue (block 0 16 (by decide +kernel))
    (glue (block 16 6 (by decide +kernel))
    (glue (block 22 5 (by decide +kernel))
    (block 27 2 (by decide +kernel)))))⟩
theorem checked29 : Verified 29 (test 29 left29 plan29) 0 29 :=
  checked29part0.down

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan31 : Plan := [(4, [5581, 8681, 49477]), (5, [311, 11161, 11471, 37201, 73471, 87421]), (3, [373, 1861, 2791, 26041, 102301, 103231]), (3, [1117, 16183, 16741, 26227, 34039, 78121, 140617]), (7, [1303, 3907, 5209, 19531, 31249, 34721, 52081, 62497, 156241]), (2, [1489, 29761]), (2, [8929, 44641])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left31 : Leaves := [(31, 1260, 2, 1, 2), (31, 1260, 10, 5, 10), (31, 1260, 18, 5, 5), (31, 1260, 26, 21, 21), (31, 1260, 27, 23, 23), (31, 3780, 21, 11, 11), (31, 3780, 27, 23, 23)]
private def checked31part0 : PLift (Verified 31 (test 31 left31 plan31) 0 30) :=
  ⟨(glue (block 0 15 (by decide +kernel))
    (glue (block 15 6 (by decide +kernel))
    (glue (block 21 5 (by decide +kernel))
    (block 26 4 (by decide +kernel)))))⟩
private def checked31part30 : PLift (Verified 31 (test 31 left31 plan31) 30 31) :=
  ⟨(block 30 1 (by decide +kernel))⟩
theorem checked31 : Verified 31 (test 31 left31 plan31) 0 31 :=
  (glue checked31part0.down
    checked31part30.down)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan37 : Plan := [(1, [223]), (2, [1777]), (2, [149, 593]), (3, [3109, 3331, 17539]), (2, [92353, 126097]), (3, [1999, 10657, 169831]), (2, [21313, 80513, 127873]), (5, [1481, 2221, 4441, 6661, 17761, 26641, 27751, 31081, 53281, 93241]), (7, [2591, 4663, 6217, 12433, 15541, 21757, 136753, 139861, 174049])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left37 : Leaves := []
private def checked37part0 : PLift (Verified 37 (test 37 left37 plan37) 0 27) :=
  ⟨(glue (block 0 14 (by decide +kernel))
    (glue (block 14 6 (by decide +kernel))
    (glue (block 20 4 (by decide +kernel))
    (block 24 3 (by decide +kernel)))))⟩
private def checked37part27 : PLift (Verified 37 (test 37 left37 plan37) 27 37) :=
  ⟨(glue (block 27 3 (by decide +kernel))
    (glue (block 30 3 (by decide +kernel))
    (glue (block 33 2 (by decide +kernel))
    (block 35 2 (by decide +kernel)))))⟩
theorem checked37 : Verified 37 (test 37 left37 plan37) 0 37 :=
  (glue checked37part0.down
    checked37part27.down)

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan41 : Plan := [(1, [13367]), (2, [83]), (2, [10169, 181549]), (3, [739, 2953, 165313]), (5, [821, 1231, 49201]), (2, [13121, 141041]), (2, [19681, 32801]), (3, [3691, 18451, 174907]), (7, [1723, 2297, 5167, 5741, 10333, 16073, 22961, 44773, 68881, 82657, 91841, 203771, 216973])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left41 : Leaves := [(41, 504, 34, 27, 27), (41, 1680, 40, 39, 39), (41, 3360, 23, 5, 5), (41, 3360, 24, 7, 7), (41, 3360, 28, 14, 28), (41, 3360, 36, 31, 31), (41, 3360, 37, 33, 33), (41, 3360, 38, 19, 38)]
private def checked41part0 : PLift (Verified 41 (test 41 left41 plan41) 0 25) :=
  ⟨(glue (block 0 13 (by decide +kernel))
    (glue (block 13 5 (by decide +kernel))
    (glue (block 18 4 (by decide +kernel))
    (block 22 3 (by decide +kernel)))))⟩
private def checked41part25 : PLift (Verified 41 (test 41 left41 plan41) 25 35) :=
  ⟨(glue (block 25 3 (by decide +kernel))
    (glue (block 28 3 (by decide +kernel))
    (glue (block 31 2 (by decide +kernel))
    (block 33 2 (by decide +kernel)))))⟩
private def checked41part35 : PLift (Verified 41 (test 41 left41 plan41) 35 41) :=
  ⟨(glue (block 35 2 (by decide +kernel))
    (glue (block 37 2 (by decide +kernel))
    (block 39 2 (by decide +kernel))))⟩
theorem checked41 : Verified 41 (test 41 left41 plan41) 0 41 :=
  (glue checked41part0.down
    (glue checked41part25.down
    checked41part35.down))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan43 : Plan := [(1, [431, 9719]), (4, [173, 101653]), (3, [1033, 17029, 46957]), (5, [1291, 1721, 7741, 46441, 129001]), (2, [10321, 20641]), (7, [3011, 3613, 4817, 12041, 18061, 126421]), (3, [1549, 10837, 21673, 27091, 54181]), (2, [4129, 57793, 86689, 231169])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left43 : Leaves := [(43, 1260, 42, 21, 42), (43, 3360, 18, 9, 18)]
private def checked43part0 : PLift (Verified 43 (test 43 left43 plan43) 0 25) :=
  ⟨(glue (block 0 13 (by decide +kernel))
    (glue (block 13 5 (by decide +kernel))
    (glue (block 18 4 (by decide +kernel))
    (block 22 3 (by decide +kernel)))))⟩
private def checked43part25 : PLift (Verified 43 (test 43 left43 plan43) 25 34) :=
  ⟨(glue (block 25 3 (by decide +kernel))
    (glue (block 28 2 (by decide +kernel))
    (glue (block 30 2 (by decide +kernel))
    (block 32 2 (by decide +kernel)))))⟩
private def checked43part34 : PLift (Verified 43 (test 43 left43 plan43) 34 42) :=
  ⟨(glue (block 34 2 (by decide +kernel))
    (glue (block 36 2 (by decide +kernel))
    (glue (block 38 2 (by decide +kernel))
    (block 40 2 (by decide +kernel)))))⟩
private def checked43part42 : PLift (Verified 43 (test 43 left43 plan43) 42 43) :=
  ⟨(block 42 1 (by decide +kernel))⟩
theorem checked43 : Verified 43 (test 43 left43 plan43) 0 43 :=
  (glue checked43part0.down
    (glue checked43part25.down
    (glue checked43part34.down
    checked43part42.down)))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan47 : Plan := [(1, [2351, 4513]), (2, [283]), (2, [3761]), (3, [1129, 5641]), (3, [1693, 8461]), (5, [941, 4231, 16921, 29611]), (2, [236881]), (2, [13537, 27073, 108289]), (7, [659, 2633, 5923, 6581, 9871, 10529, 12503, 16451, 23689, 26321, 59221, 200033])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left47 : Leaves := [(47, 1358, 34, 21, 21), (47, 3780, 29, 11, 11)]
private def checked47part0 : PLift (Verified 47 (test 47 left47 plan47) 0 25) :=
  ⟨(glue (block 0 13 (by decide +kernel))
    (glue (block 13 5 (by decide +kernel))
    (glue (block 18 4 (by decide +kernel))
    (block 22 3 (by decide +kernel)))))⟩
private def checked47part25 : PLift (Verified 47 (test 47 left47 plan47) 25 34) :=
  ⟨(glue (block 25 3 (by decide +kernel))
    (glue (block 28 2 (by decide +kernel))
    (glue (block 30 2 (by decide +kernel))
    (block 32 2 (by decide +kernel)))))⟩
private def checked47part34 : PLift (Verified 47 (test 47 left47 plan47) 34 41) :=
  ⟨(glue (block 34 2 (by decide +kernel))
    (glue (block 36 2 (by decide +kernel))
    (glue (block 38 2 (by decide +kernel))
    (block 40 1 (by decide +kernel)))))⟩
private def checked47part41 : PLift (Verified 47 (test 47 left47 plan47) 41 45) :=
  ⟨(glue (block 41 1 (by decide +kernel))
    (glue (block 42 1 (by decide +kernel))
    (glue (block 43 1 (by decide +kernel))
    (block 44 1 (by decide +kernel)))))⟩
private def checked47part45 : PLift (Verified 47 (test 47 left47 plan47) 45 47) :=
  ⟨(glue (block 45 1 (by decide +kernel))
    (block 46 1 (by decide +kernel)))⟩
theorem checked47 : Verified 47 (test 47 left47 plan47) 0 47 :=
  (glue checked47part0.down
    (glue checked47part25.down
    (glue checked47part34.down
    (glue checked47part41.down
    checked47part45.down))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan53 : Plan := [(1, [6361, 69431]), (2, [107]), (3, [6043, 6679]), (2, [10177, 207973]), (2, [12721]), (2, [1697, 20353]), (3, [28621, 30529, 94447, 228961]), (5, [1061, 3181, 4241, 19081, 33391, 51941, 152641, 184441]), (7, [743, 2969, 11131, 15583, 26713, 35617, 51199, 71233, 89041])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left53 : Leaves := [(53, 3360, 40, 20, 40), (53, 3360, 52, 51, 51)]
private def checked53part0 : PLift (Verified 53 (test 53 left53 plan53) 0 22) :=
  ⟨(glue (block 0 12 (by decide +kernel))
    (glue (block 12 4 (by decide +kernel))
    (glue (block 16 3 (by decide +kernel))
    (block 19 3 (by decide +kernel)))))⟩
private def checked53part22 : PLift (Verified 53 (test 53 left53 plan53) 22 31) :=
  ⟨(glue (block 22 3 (by decide +kernel))
    (glue (block 25 2 (by decide +kernel))
    (glue (block 27 2 (by decide +kernel))
    (block 29 2 (by decide +kernel)))))⟩
private def checked53part31 : PLift (Verified 53 (test 53 left53 plan53) 31 37) :=
  ⟨(glue (block 31 2 (by decide +kernel))
    (glue (block 33 2 (by decide +kernel))
    (glue (block 35 1 (by decide +kernel))
    (block 36 1 (by decide +kernel)))))⟩
private def checked53part37 : PLift (Verified 53 (test 53 left53 plan53) 37 41) :=
  ⟨(glue (block 37 1 (by decide +kernel))
    (glue (block 38 1 (by decide +kernel))
    (glue (block 39 1 (by decide +kernel))
    (block 40 1 (by decide +kernel)))))⟩
private def checked53part41 : PLift (Verified 53 (test 53 left53 plan53) 41 45) :=
  ⟨(glue (block 41 1 (by decide +kernel))
    (glue (block 42 1 (by decide +kernel))
    (glue (block 43 1 (by decide +kernel))
    (block 44 1 (by decide +kernel)))))⟩
private def checked53part45 : PLift (Verified 53 (test 53 left53 plan53) 45 49) :=
  ⟨(glue (block 45 1 (by decide +kernel))
    (glue (block 46 1 (by decide +kernel))
    (glue (block 47 1 (by decide +kernel))
    (block 48 1 (by decide +kernel)))))⟩
private def checked53part49 : PLift (Verified 53 (test 53 left53 plan53) 49 53) :=
  ⟨(glue (block 49 1 (by decide +kernel))
    (glue (block 50 1 (by decide +kernel))
    (glue (block 51 1 (by decide +kernel))
    (block 52 1 (by decide +kernel)))))⟩
theorem checked53 : Verified 53 (test 53 left53 plan53) 0 53 :=
  (glue checked53part0.down
    (glue checked53part22.down
    (glue checked53part31.down
    (glue checked53part37.down
    (glue checked53part41.down
    (glue checked53part45.down
    checked53part49.down))))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan59 : Plan := [(1, [179951]), (2, [2833, 37171]), (2, [1181, 3541, 157649, 174877]), (2, [1889, 11329, 84961]), (3, [709, 12037, 13099, 31153, 184081]), (5, [4721, 89681, 132751, 141601]), (3, [1063, 47791, 180541]), (7, [827, 4957, 12391, 13217, 14869, 24781, 59473, 161071]), (2, [16993, 96289, 198241])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left59 : Leaves := [(59, 1440, 50, 41, 41), (59, 3360, 40, 21, 21), (59, 4200, 49, 39, 39)]
private def checked59part0 : PLift (Verified 59 (test 59 left59 plan59) 0 21) :=
  ⟨(glue (block 0 11 (by decide +kernel))
    (glue (block 11 4 (by decide +kernel))
    (glue (block 15 3 (by decide +kernel))
    (block 18 3 (by decide +kernel)))))⟩
private def checked59part21 : PLift (Verified 59 (test 59 left59 plan59) 21 29) :=
  ⟨(glue (block 21 2 (by decide +kernel))
    (glue (block 23 2 (by decide +kernel))
    (glue (block 25 2 (by decide +kernel))
    (block 27 2 (by decide +kernel)))))⟩
private def checked59part29 : PLift (Verified 59 (test 59 left59 plan59) 29 34) :=
  ⟨(glue (block 29 2 (by decide +kernel))
    (glue (block 31 1 (by decide +kernel))
    (glue (block 32 1 (by decide +kernel))
    (block 33 1 (by decide +kernel)))))⟩
private def checked59part34 : PLift (Verified 59 (test 59 left59 plan59) 34 38) :=
  ⟨(glue (block 34 1 (by decide +kernel))
    (glue (block 35 1 (by decide +kernel))
    (glue (block 36 1 (by decide +kernel))
    (block 37 1 (by decide +kernel)))))⟩
private def checked59part38 : PLift (Verified 59 (test 59 left59 plan59) 38 42) :=
  ⟨(glue (block 38 1 (by decide +kernel))
    (glue (block 39 1 (by decide +kernel))
    (glue (block 40 1 (by decide +kernel))
    (block 41 1 (by decide +kernel)))))⟩
private def checked59part42 : PLift (Verified 59 (test 59 left59 plan59) 42 46) :=
  ⟨(glue (block 42 1 (by decide +kernel))
    (glue (block 43 1 (by decide +kernel))
    (glue (block 44 1 (by decide +kernel))
    (block 45 1 (by decide +kernel)))))⟩
private def checked59part46 : PLift (Verified 59 (test 59 left59 plan59) 46 50) :=
  ⟨(glue (block 46 1 (by decide +kernel))
    (glue (block 47 1 (by decide +kernel))
    (glue (block 48 1 (by decide +kernel))
    (block 49 1 (by decide +kernel)))))⟩
private def checked59part50 : PLift (Verified 59 (test 59 left59 plan59) 50 54) :=
  ⟨(glue (block 50 1 (by decide +kernel))
    (glue (block 51 1 (by decide +kernel))
    (glue (block 52 1 (by decide +kernel))
    (block 53 1 (by decide +kernel)))))⟩
private def checked59part54 : PLift (Verified 59 (test 59 left59 plan59) 54 58) :=
  ⟨(glue (block 54 1 (by decide +kernel))
    (glue (block 55 1 (by decide +kernel))
    (glue (block 56 1 (by decide +kernel))
    (block 57 1 (by decide +kernel)))))⟩
private def checked59part58 : PLift (Verified 59 (test 59 left59 plan59) 58 59) :=
  ⟨(block 58 1 (by decide +kernel))⟩
theorem checked59 : Verified 59 (test 59 left59 plan59) 0 59 :=
  (glue checked59part0.down
    (glue checked59part21.down
    (glue checked59part29.down
    (glue checked59part34.down
    (glue checked59part38.down
    (glue checked59part42.down
    (glue checked59part46.down
    (glue checked59part50.down
    (glue checked59part54.down
    checked59part58.down)))))))))

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def plan61 : Plan := [(4, [733, 1709]), (5, [1831, 2441, 4271, 7321, 42701, 211061]), (3, [367, 55633]), (3, [13177, 21961, 38431, 72469]), (2, [977]), (2, [5857, 17569, 158113]), (7, [6833, 7687, 15373, 23059, 25621, 27329, 40993, 51241, 102481])]
set_option maxHeartbeats 500000000 in
set_option maxRecDepth 20000 in
def left61 : Leaves := [(61, 150, 22, 13, 23), (61, 504, 48, 15, 21), (61, 1008, 30, 15, 30), (61, 1197, 44, 35, 12), (61, 2016, 38, 19, 38), (61, 2465, 48, 36, 17), (61, 2670, 22, 13, 23)]
private def checked61part0 : PLift (Verified 61 (test 61 left61 plan61) 0 21) :=
  ⟨(glue (block 0 11 (by decide +kernel))
    (glue (block 11 4 (by decide +kernel))
    (glue (block 15 3 (by decide +kernel))
    (block 18 3 (by decide +kernel)))))⟩
private def checked61part21 : PLift (Verified 61 (test 61 left61 plan61) 21 29) :=
  ⟨(glue (block 21 2 (by decide +kernel))
    (glue (block 23 2 (by decide +kernel))
    (glue (block 25 2 (by decide +kernel))
    (block 27 2 (by decide +kernel)))))⟩
private def checked61part29 : PLift (Verified 61 (test 61 left61 plan61) 29 34) :=
  ⟨(glue (block 29 2 (by decide +kernel))
    (glue (block 31 1 (by decide +kernel))
    (glue (block 32 1 (by decide +kernel))
    (block 33 1 (by decide +kernel)))))⟩
private def checked61part34 : PLift (Verified 61 (test 61 left61 plan61) 34 38) :=
  ⟨(glue (block 34 1 (by decide +kernel))
    (glue (block 35 1 (by decide +kernel))
    (glue (block 36 1 (by decide +kernel))
    (block 37 1 (by decide +kernel)))))⟩
private def checked61part38 : PLift (Verified 61 (test 61 left61 plan61) 38 42) :=
  ⟨(glue (block 38 1 (by decide +kernel))
    (glue (block 39 1 (by decide +kernel))
    (glue (block 40 1 (by decide +kernel))
    (block 41 1 (by decide +kernel)))))⟩
private def checked61part42 : PLift (Verified 61 (test 61 left61 plan61) 42 46) :=
  ⟨(glue (block 42 1 (by decide +kernel))
    (glue (block 43 1 (by decide +kernel))
    (glue (block 44 1 (by decide +kernel))
    (block 45 1 (by decide +kernel)))))⟩
private def checked61part46 : PLift (Verified 61 (test 61 left61 plan61) 46 50) :=
  ⟨(glue (block 46 1 (by decide +kernel))
    (glue (block 47 1 (by decide +kernel))
    (glue (block 48 1 (by decide +kernel))
    (block 49 1 (by decide +kernel)))))⟩
private def checked61part50 : PLift (Verified 61 (test 61 left61 plan61) 50 54) :=
  ⟨(glue (block 50 1 (by decide +kernel))
    (glue (block 51 1 (by decide +kernel))
    (glue (block 52 1 (by decide +kernel))
    (block 53 1 (by decide +kernel)))))⟩
private def checked61part54 : PLift (Verified 61 (test 61 left61 plan61) 54 58) :=
  ⟨(glue (block 54 1 (by decide +kernel))
    (glue (block 55 1 (by decide +kernel))
    (glue (block 56 1 (by decide +kernel))
    (block 57 1 (by decide +kernel)))))⟩
private def checked61part58 : PLift (Verified 61 (test 61 left61 plan61) 58 61) :=
  ⟨(glue (block 58 1 (by decide +kernel))
    (glue (block 59 1 (by decide +kernel))
    (block 60 1 (by decide +kernel))))⟩
theorem checked61 : Verified 61 (test 61 left61 plan61) 0 61 :=
  (glue checked61part0.down
    (glue checked61part21.down
    (glue checked61part29.down
    (glue checked61part34.down
    (glue checked61part38.down
    (glue checked61part42.down
    (glue checked61part46.down
    (glue checked61part50.down
    (glue checked61part54.down
    checked61part58.down)))))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem valid_cons {q n d : ℕ} {ps : List ℕ} {tail : Plan}
    (hn : 0 < n) (hp : ∀ p ∈ ps, Nat.Prime p)
    (ht : (ps.all fun p => 2^(q*(d*n)) % p == 1) = true)
    (hv : valid q tail (d*n) = true) :
    valid q ((n,ps)::tail) d = true := by
  rw [valid, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨decide_eq_true hn, ?_⟩, hv⟩
  rw [List.all_eq_true] at ht ⊢
  intro p h
  rw [Bool.and_eq_true]
  exact ⟨decide_eq_true (hp p h), ht p h⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok11 : valid 11 plan11 1 = true := by
  unfold plan11
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok13 : valid 13 plan13 1 = true := by
  unfold plan13
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              <;> norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok17 : valid 17 plan17 1 = true := by
  unfold plan17
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok19 : valid 19 plan19 1 = true := by
  unfold plan19
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok23 : valid 23 plan23 1 = true := by
  unfold plan23
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              <;> norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok29 : valid 29 plan29 1 = true := by
  unfold plan29
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok31 : valid 31 plan31 1 = true := by
  unfold plan31
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok37 : valid 37 plan37 1 = true := by
  unfold plan37
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok41 : valid 41 plan41 1 = true := by
  unfold plan41
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok43 : valid 43 plan43 1 = true := by
  unfold plan43
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok47 : valid 47 plan47 1 = true := by
  unfold plan47
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok53 : valid 53 plan53 1 = true := by
  unfold plan53
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok59 : valid 59 plan59 1 = true := by
  unfold plan59
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
theorem plan_ok61 : valid 61 plan61 1 = true := by
  unfold plan61
  (repeat' (refine valid_cons (by decide +kernel) ?_ (by decide +kernel) ?_
            · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
              norm_num)
   decide +kernel)

end PairTree

/-! ## Jacobi tests for the remaining leaves -/

namespace PairLift

private def casesWithP : List ((ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) := [
  ((11, 1680, 6, 1, 1), 388081),
  ((11, 1680, 8, 5, 5), 388081),
  ((17, 1260, 2, 1, 2), 354689),
  ((17, 1260, 12, 6, 12), 354689),
  ((17, 1260, 14, 7, 14), 354689),
  ((19, 1680, 2, 1, 2), 4598533),
  ((31, 1260, 2, 1, 2), 290657),
  ((31, 1260, 10, 5, 10), 290657),
  ((31, 1260, 18, 5, 5), 1093681),
  ((31, 1260, 26, 21, 21), 290657),
  ((31, 1260, 27, 23, 23), 290657),
  ((31, 3780, 21, 11, 11), 1093681),
  ((31, 3780, 27, 23, 23), 290657),
  ((41, 504, 34, 27, 27), 2940521),
  ((41, 1680, 40, 39, 39), 12623491),
  ((41, 3360, 23, 5, 5), 6819121),
  ((41, 3360, 24, 7, 7), 6819121),
  ((41, 3360, 28, 14, 28), 35069761),
  ((41, 3360, 36, 31, 31), 12623491),
  ((41, 3360, 37, 33, 33), 6819121),
  ((41, 3360, 38, 19, 38), 6819121),
  ((43, 1260, 42, 21, 42), 328177),
  ((43, 3360, 18, 9, 18), 1455121),
  ((47, 1358, 34, 21, 21), 297793),
  ((47, 3780, 29, 11, 11), 13885681),
  ((53, 3360, 40, 20, 40), 814717),
  ((53, 3360, 52, 51, 51), 4879711),
  ((59, 1440, 50, 41, 41), 5704357),
  ((59, 3360, 40, 21, 21), 812431),
  ((59, 4200, 49, 39, 39), 339841),
  ((61, 150, 22, 13, 23), 270841),
  ((61, 504, 48, 15, 21), 270841),
  ((61, 1008, 30, 15, 30), 358681),
  ((61, 1197, 44, 35, 12), 270841),
  ((61, 2016, 38, 19, 38), 270841),
  ((61, 2465, 48, 36, 17), 270841),
  ((61, 2670, 22, 13, 23), 270841)]

def exceptions : List (ℕ × ℕ × ℕ × ℕ × ℕ) := casesWithP.map Prod.fst

private def endNat (q u i j k p : ℕ) : ℕ :=
  (1 + 2^(3+2*q*u+5040*i) + 2^(3+2*q*u+5040*j) + 2^(3+q*u+5040*k))%p

private def acceptable (t : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) : Bool :=
  let ((q,u,i,j,k),p) := t
  decide (p%2=1) && decide (2^(5040*q)%p=1) &&
    checkSign 100 (endNat q u i j k p) p false

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 30000 in
private theorem final_tests : casesWithP.all acceptable = true := by decide +kernel

theorem exceptions_ok (q u i j k : ℕ) (h : (q,u,i,j,k) ∈ exceptions) :
    ∃ p : ℕ, (2:ZMod p)^(5040*q)=1 ∧
      ¬IsSquare (1 + (2:ZMod p)^(3+2*q*u+5040*i) +
        2^(3+2*q*u+5040*j) + 2^(3+q*u+5040*k)) := by
  obtain ⟨⟨w,p⟩,hm,he⟩ := List.mem_map.mp h
  change w = _ at he
  subst w
  have ht := List.all_eq_true.mp final_tests _ hm
  let y := 1 + (2:ZMod p)^(3+2*q*u+5040*i) +
        2^(3+2*q*u+5040*j) + 2^(3+q*u+5040*k)
  change (decide (p%2=1) && decide (2^(5040*q)%p=1) &&
    checkSign 100 (endNat q u i j k p) p false) = true at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
  have hz : (2:ZMod p)^(5040*q) = 1 := by
    have h' := congrArg (fun z : ℕ => (z:ZMod p)) ht.1.2
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h'
  refine ⟨p,hz,?_⟩
  have hp : p%2=1 := ht.1.1
  have hp0 : NeZero p := ⟨by omega⟩
  have hy : y.val = endNat q u i j k p := by
    unfold endNat y
    rw [← ZMod.val_natCast]
    simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  have hj : jacobiSym (y.val:ℤ) p = -1 := by rw [hy]; exact sign_ok hp ht.2
  have hn := ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
  rw [Int.cast_natCast,ZMod.natCast_zmod_val] at hn
  exact hn

end PairLift

namespace PairTree

private theorem use_leaves {q : ℕ} {ls : Leaves}
    (h : ∀ t ∈ ls, t ∈ PairLift.exceptions) :
    ∀ u i j k, (q,u,i,j,k) ∈ ls → Bad q u i j k :=
  fun u i j k ht => PairLift.exceptions_ok q u i j k (h _ ht)

theorem all_covers : ∀ q ∈ FourOnesEarly.firstPrimes, PairLift.Covers q := by
  intro q hq
  simp only [FourOnesEarly.firstPrimes,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact certify plan_ok11 checked11 (use_leaves (by decide +kernel))
  · exact certify plan_ok13 checked13 (use_leaves (by decide +kernel))
  · exact certify plan_ok17 checked17 (use_leaves (by decide +kernel))
  · exact certify plan_ok19 checked19 (use_leaves (by decide +kernel))
  · exact certify plan_ok23 checked23 (use_leaves (by decide +kernel))
  · exact certify plan_ok29 checked29 (use_leaves (by decide +kernel))
  · exact certify plan_ok31 checked31 (use_leaves (by decide +kernel))
  · exact certify plan_ok37 checked37 (use_leaves (by decide +kernel))
  · exact certify plan_ok41 checked41 (use_leaves (by decide +kernel))
  · exact certify plan_ok43 checked43 (use_leaves (by decide +kernel))
  · exact certify plan_ok47 checked47 (use_leaves (by decide +kernel))
  · exact certify plan_ok53 checked53 (use_leaves (by decide +kernel))
  · exact certify plan_ok59 checked59 (use_leaves (by decide +kernel))
  · exact certify plan_ok61 checked61 (use_leaves (by decide +kernel))

theorem done : FourOnes.PairInput := PairLift.pair all_covers

end PairTree

/-! ## Residues where the equal pair can change -/

namespace SwitchTests
open PairTree (exp loop loop_ok)

def power (p i : Nat) : Nat :=
  Nat.mod (Nat.mul 8 (Nat.pow (Nat.mod (Nat.pow 2 2520) p) i)) p

def residue (p i j k : Nat) : Nat :=
  Nat.mod (Nat.add (Nat.add (Nat.add 1 (power p i)) (power p j)) (power p k)) p

def fail (p i j k : Nat) : Bool :=
  Nat.ble 2 (exp (residue p i j k) (Nat.div p 2) p)

def sym (q i j k : Nat) : Bool :=
  (i == j && i == 2*k%q) || (j == k && j == 2*i%q)

def trials (q : Nat) (ps : List Nat) : Nat → Nat → Nat → Bool :=
  ps.foldr (fun p f i j k => fail p i j k || f i j k) (sym q)

def run (test : Nat → Nat → Nat → Bool) (lo len : Nat) : Bool :=
  loop (fun a => let i := Nat.add a lo
                 loop (fun j => loop (test i j) j.succ) i.succ) len

def Verified (f : Nat → Nat → Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ j, j ≤ i → ∀ k, k ≤ j → f i j k = true

theorem block {f : Nat → Nat → Nat → Bool} (lo len : Nat)
    (h : run f lo len = true) : Verified f lo (lo+len) := by
  intro i hi hi' j hj k hk
  have step := loop_ok h (i-lo) (by omega)
  change loop (fun j => loop (f (i-lo+lo) j) j.succ) (i-lo+lo).succ = true at step
  rw [Nat.sub_add_cancel hi] at step
  exact loop_ok (loop_ok step j (by omega)) k (by omega)

theorem glue {f : Nat → Nat → Nat → Bool} {lo mid hi : Nat}
    (a : Verified f lo mid) (b : Verified f mid hi) : Verified f lo hi := by
  intro i h₁ h₂
  by_cases h : i < mid
  · exact a i h₁ h
  · exact b i (by omega) h₂

end SwitchTests

/-! ## Certificates for the exceptional residues -/

namespace SwitchTests
set_option maxHeartbeats 200000000
set_option maxRecDepth 32000

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p113 : List Nat := [227, 1583, 2713, 3391, 6329, 6781, 9041, 16273, 19211, 20341, 23279, 28477, 48817, 54919, 58309, 63281, 65993, 71191, 122041]
private def ok113part0 : PLift (Verified (trials 113 p113) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok113part67 : PLift (Verified (trials 113 p113) 67 84) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (glue (block 76 4 (by decide +kernel))
    (block 80 4 (by decide +kernel)))))⟩
private def ok113part84 : PLift (Verified (trials 113 p113) 84 96) :=
  ⟨(glue (block 84 3 (by decide +kernel))
    (glue (block 87 3 (by decide +kernel))
    (glue (block 90 3 (by decide +kernel))
    (block 93 3 (by decide +kernel)))))⟩
private def ok113part96 : PLift (Verified (trials 113 p113) 96 104) :=
  ⟨(glue (block 96 2 (by decide +kernel))
    (glue (block 98 2 (by decide +kernel))
    (glue (block 100 2 (by decide +kernel))
    (block 102 2 (by decide +kernel)))))⟩
private def ok113part104 : PLift (Verified (trials 113 p113) 104 112) :=
  ⟨(glue (block 104 2 (by decide +kernel))
    (glue (block 106 2 (by decide +kernel))
    (glue (block 108 2 (by decide +kernel))
    (block 110 2 (by decide +kernel)))))⟩
private def ok113part112 : PLift (Verified (trials 113 p113) 112 113) :=
  ⟨(block 112 1 (by decide +kernel))⟩
theorem ok113 : Verified (trials 113 p113) 0 113 :=
  (glue ok113part0.down
    (glue ok113part67.down
    (glue ok113part84.down
    (glue ok113part96.down
    (glue ok113part104.down
    ok113part112.down)))))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p109 : List Nat := [1091, 2617, 3271, 5233, 5669, 9157, 9811, 17659, 18313, 26161, 31393, 39241, 41203, 52321, 109873, 114451, 137341, 167861]
private def ok109part0 : PLift (Verified (trials 109 p109) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok109part67 : PLift (Verified (trials 109 p109) 67 84) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (glue (block 76 4 (by decide +kernel))
    (block 80 4 (by decide +kernel)))))⟩
private def ok109part84 : PLift (Verified (trials 109 p109) 84 96) :=
  ⟨(glue (block 84 3 (by decide +kernel))
    (glue (block 87 3 (by decide +kernel))
    (glue (block 90 3 (by decide +kernel))
    (block 93 3 (by decide +kernel)))))⟩
private def ok109part96 : PLift (Verified (trials 109 p109) 96 104) :=
  ⟨(glue (block 96 2 (by decide +kernel))
    (glue (block 98 2 (by decide +kernel))
    (glue (block 100 2 (by decide +kernel))
    (block 102 2 (by decide +kernel)))))⟩
private def ok109part104 : PLift (Verified (trials 109 p109) 104 109) :=
  ⟨(glue (block 104 2 (by decide +kernel))
    (glue (block 106 2 (by decide +kernel))
    (block 108 1 (by decide +kernel))))⟩
theorem ok109 : Verified (trials 109 p109) 0 109 :=
  (glue ok109part0.down
    (glue ok109part67.down
    (glue ok109part84.down
    (glue ok109part96.down
    ok109part104.down))))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p107 : List Nat := [643, 857, 1499, 2141, 3853, 6421, 9631, 12841, 17977, 21401, 30817, 32957, 46439, 51361, 57781, 59921, 67411, 95231]
private def ok107part0 : PLift (Verified (trials 107 p107) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok107part67 : PLift (Verified (trials 107 p107) 67 84) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (glue (block 76 4 (by decide +kernel))
    (block 80 4 (by decide +kernel)))))⟩
private def ok107part84 : PLift (Verified (trials 107 p107) 84 96) :=
  ⟨(glue (block 84 3 (by decide +kernel))
    (glue (block 87 3 (by decide +kernel))
    (glue (block 90 3 (by decide +kernel))
    (block 93 3 (by decide +kernel)))))⟩
private def ok107part96 : PLift (Verified (trials 107 p107) 96 104) :=
  ⟨(glue (block 96 2 (by decide +kernel))
    (glue (block 98 2 (by decide +kernel))
    (glue (block 100 2 (by decide +kernel))
    (block 102 2 (by decide +kernel)))))⟩
private def ok107part104 : PLift (Verified (trials 107 p107) 104 107) :=
  ⟨(glue (block 104 2 (by decide +kernel))
    (block 106 1 (by decide +kernel)))⟩
theorem ok107 : Verified (trials 107 p107) 0 107 :=
  (glue ok107part0.down
    (glue ok107part67.down
    (glue ok107part84.down
    (glue ok107part96.down
    ok107part104.down))))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p103 : List Nat := [619, 1031, 1237, 2473, 3709, 4327, 7211, 7417, 12979, 15451, 18541, 41201, 43261, 46351, 51913, 64891, 74161, 115361]
private def ok103part0 : PLift (Verified (trials 103 p103) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok103part67 : PLift (Verified (trials 103 p103) 67 84) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (glue (block 76 4 (by decide +kernel))
    (block 80 4 (by decide +kernel)))))⟩
private def ok103part84 : PLift (Verified (trials 103 p103) 84 96) :=
  ⟨(glue (block 84 3 (by decide +kernel))
    (glue (block 87 3 (by decide +kernel))
    (glue (block 90 3 (by decide +kernel))
    (block 93 3 (by decide +kernel)))))⟩
private def ok103part96 : PLift (Verified (trials 103 p103) 96 103) :=
  ⟨(glue (block 96 2 (by decide +kernel))
    (glue (block 98 2 (by decide +kernel))
    (glue (block 100 2 (by decide +kernel))
    (block 102 1 (by decide +kernel)))))⟩
theorem ok103 : Verified (trials 103 p103) 0 103 :=
  (glue ok103part0.down
    (glue ok103part67.down
    (glue ok103part84.down
    ok103part96.down)))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p101 : List Nat := [607, 809, 1213, 3637, 4243, 5657, 8081, 9091, 9697, 18181, 21211, 25453, 32321, 33937, 98981, 127261, 938089]
private def ok101part0 : PLift (Verified (trials 101 p101) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok101part67 : PLift (Verified (trials 101 p101) 67 84) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (glue (block 76 4 (by decide +kernel))
    (block 80 4 (by decide +kernel)))))⟩
private def ok101part84 : PLift (Verified (trials 101 p101) 84 96) :=
  ⟨(glue (block 84 3 (by decide +kernel))
    (glue (block 87 3 (by decide +kernel))
    (glue (block 90 3 (by decide +kernel))
    (block 93 3 (by decide +kernel)))))⟩
private def ok101part96 : PLift (Verified (trials 101 p101) 96 101) :=
  ⟨(glue (block 96 2 (by decide +kernel))
    (glue (block 98 2 (by decide +kernel))
    (block 100 1 (by decide +kernel))))⟩
theorem ok101 : Verified (trials 101 p101) 0 101 :=
  (glue ok101part0.down
    (glue ok101part67.down
    (glue ok101part84.down
    ok101part96.down)))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p97 : List Nat := [389, 971, 1553, 1747, 3881, 4657, 5821, 6791, 8731, 11447, 22699, 25609, 31817, 48889, 59753, 67901, 97777]
private def ok97part0 : PLift (Verified (trials 97 p97) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok97part67 : PLift (Verified (trials 97 p97) 67 84) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (glue (block 76 4 (by decide +kernel))
    (block 80 4 (by decide +kernel)))))⟩
private def ok97part84 : PLift (Verified (trials 97 p97) 84 96) :=
  ⟨(glue (block 84 3 (by decide +kernel))
    (glue (block 87 3 (by decide +kernel))
    (glue (block 90 3 (by decide +kernel))
    (block 93 3 (by decide +kernel)))))⟩
private def ok97part96 : PLift (Verified (trials 97 p97) 96 97) :=
  ⟨(block 96 1 (by decide +kernel))⟩
theorem ok97 : Verified (trials 97 p97) 0 97 :=
  (glue ok97part0.down
    (glue ok97part67.down
    (glue ok97part84.down
    ok97part96.down)))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p89 : List Nat := [179, 1069, 2137, 2671, 3739, 4273, 7121, 7477, 8011, 18691, 25633, 59809, 64081, 72269, 74761, 87221, 264331]
private def ok89part0 : PLift (Verified (trials 89 p89) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok89part67 : PLift (Verified (trials 89 p89) 67 84) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (glue (block 76 4 (by decide +kernel))
    (block 80 4 (by decide +kernel)))))⟩
private def ok89part84 : PLift (Verified (trials 89 p89) 84 89) :=
  ⟨(glue (block 84 3 (by decide +kernel))
    (block 87 2 (by decide +kernel)))⟩
theorem ok89 : Verified (trials 89 p89) 0 89 :=
  (glue ok89part0.down
    (glue ok89part67.down
    ok89part84.down))

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p83 : List Nat := [167, 499, 997, 1163, 1993, 2657, 4649, 10459, 11621, 11953, 17431, 18593, 26561, 29881, 39509, 39841]
private def ok83part0 : PLift (Verified (trials 83 p83) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok83part67 : PLift (Verified (trials 83 p83) 67 83) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (glue (block 76 4 (by decide +kernel))
    (block 80 3 (by decide +kernel)))))⟩
theorem ok83 : Verified (trials 83 p83) 0 83 :=
  (glue ok83part0.down
    ok83part67.down)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p79 : List Nat := [317, 1423, 2213, 2371, 2687, 3319, 3793, 5531, 5689, 6637, 8849, 12641, 14221, 29863, 33181, 38711, 49297]
private def ok79part0 : PLift (Verified (trials 79 p79) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok79part67 : PLift (Verified (trials 79 p79) 67 79) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (glue (block 72 4 (by decide +kernel))
    (block 76 3 (by decide +kernel))))⟩
theorem ok79 : Verified (trials 79 p79) 0 79 :=
  (glue ok79part0.down
    ok79part67.down)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p73 : List Nat := [293, 439, 877, 1753, 3067, 3943, 6133, 6571, 8761, 9199, 9929, 10513, 15331, 16061, 18397, 30661]
private def ok73part0 : PLift (Verified (trials 73 p73) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok73part67 : PLift (Verified (trials 73 p73) 67 73) :=
  ⟨(glue (block 67 5 (by decide +kernel))
    (block 72 1 (by decide +kernel)))⟩
theorem ok73 : Verified (trials 73 p73) 0 73 :=
  (glue ok73part0.down
    ok73part67.down)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p71 : List Nat := [569, 853, 1279, 2131, 2273, 2557, 4261, 5113, 6959, 8521, 9941, 12781, 13633, 17041, 17467, 25561]
private def ok71part0 : PLift (Verified (trials 71 p71) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
private def ok71part67 : PLift (Verified (trials 71 p71) 67 71) :=
  ⟨(block 67 4 (by decide +kernel))⟩
theorem ok71 : Verified (trials 71 p71) 0 71 :=
  (glue ok71part0.down
    ok71part67.down)

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p67 : List Nat := [269, 1609, 1877, 2011, 3217, 4021, 4691, 8443, 9649, 10453, 11257, 14071, 22111, 24121, 33769, 46901]
private def ok67part0 : PLift (Verified (trials 67 p67) 0 67) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (glue (block 53 8 (by decide +kernel))
    (block 61 6 (by decide +kernel)))))⟩
theorem ok67 : Verified (trials 67 p67) 0 67 :=
  ok67part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p61 : List Nat := [367, 733, 977, 1709, 1831, 2441, 4271, 6833, 7321, 7687, 13177, 15373, 21961, 23059, 25621, 40993]
private def ok61part0 : PLift (Verified (trials 61 p61) 0 61) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (block 53 8 (by decide +kernel))))⟩
theorem ok61 : Verified (trials 61 p61) 0 61 :=
  ok61part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p59 : List Nat := [709, 827, 1063, 1181, 1889, 2833, 3541, 4721, 4957, 11329, 12037, 12391, 13099, 13217, 14869, 24781, 59473]
private def ok59part0 : PLift (Verified (trials 59 p59) 0 59) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (glue (block 42 11 (by decide +kernel))
    (block 53 6 (by decide +kernel))))⟩
theorem ok59 : Verified (trials 59 p59) 0 59 :=
  ok59part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p53 : List Nat := [107, 743, 1061, 2969, 3181, 4241, 6043, 6361, 6679, 10177, 11131, 12721, 15583, 19081]
private def ok53part0 : PLift (Verified (trials 53 p53) 0 53) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (block 42 11 (by decide +kernel)))⟩
theorem ok53 : Verified (trials 53 p53) 0 53 :=
  ok53part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p47 : List Nat := [283, 659, 941, 1129, 1693, 2351, 2633, 3761, 4231, 4513, 5641, 5923, 6581]
private def ok47part0 : PLift (Verified (trials 47 p47) 0 47) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (block 42 5 (by decide +kernel)))⟩
theorem ok47 : Verified (trials 47 p47) 0 47 :=
  ok47part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p43 : List Nat := [173, 431, 1033, 1291, 1549, 1721, 3011, 3613, 4817, 7741, 9719, 10321, 18061, 20641]
private def ok43part0 : PLift (Verified (trials 43 p43) 0 43) :=
  ⟨(glue (block 0 42 (by decide +kernel))
    (block 42 1 (by decide +kernel)))⟩
theorem ok43 : Verified (trials 43 p43) 0 43 :=
  ok43part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p41 : List Nat := [83, 739, 821, 1231, 1723, 2297, 2953, 3691, 5167, 5741, 10169, 10333, 13121, 13367]
private def ok41part0 : PLift (Verified (trials 41 p41) 0 41) :=
  ⟨(block 0 41 (by decide +kernel))⟩
theorem ok41 : Verified (trials 41 p41) 0 41 :=
  ok41part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p37 : List Nat := [149, 223, 593, 1481, 1777, 1999, 2221, 2591, 3109, 3331, 4441, 4663, 10657]
private def ok37part0 : PLift (Verified (trials 37 p37) 0 37) :=
  ⟨(block 0 37 (by decide +kernel))⟩
theorem ok37 : Verified (trials 37 p37) 0 37 :=
  ok37part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p31 : List Nat := [311, 373, 1117, 1303, 1489, 1861, 2791, 3907, 5209, 5581, 8681]
private def ok31part0 : PLift (Verified (trials 31 p31) 0 31) :=
  ⟨(block 0 31 (by decide +kernel))⟩
theorem ok31 : Verified (trials 31 p31) 0 31 :=
  ok31part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p29 : List Nat := [59, 233, 349, 523, 1103, 1741, 2089, 2437, 4177, 6091, 6961, 7309, 9281]
private def ok29part0 : PLift (Verified (trials 29 p29) 0 29) :=
  ⟨(block 0 29 (by decide +kernel))⟩
theorem ok29 : Verified (trials 29 p29) 0 29 :=
  ok29part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p23 : List Nat := [47, 139, 277, 461, 691, 829, 967, 1013, 1289, 1381, 1657]
private def ok23part0 : PLift (Verified (trials 23 p23) 0 23) :=
  ⟨(block 0 23 (by decide +kernel))⟩
theorem ok23 : Verified (trials 23 p23) 0 23 :=
  ok23part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p19 : List Nat := [191, 229, 457, 571, 761, 1217, 1597, 2129, 2281, 4523, 4789, 11971]
private def ok19part0 : PLift (Verified (trials 19 p19) 0 19) :=
  ⟨(block 0 19 (by decide +kernel))⟩
theorem ok19 : Verified (trials 19 p19) 0 19 :=
  ok19part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p17 : List Nat := [103, 137, 239, 307, 409, 613, 919, 953, 1021, 1531]
private def ok17part0 : PLift (Verified (trials 17 p17) 0 17) :=
  ⟨(block 0 17 (by decide +kernel))⟩
theorem ok17 : Verified (trials 17 p17) 0 17 :=
  ok17part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p13 : List Nat := [53, 79, 131, 157, 313, 521, 547, 911, 937]
private def ok13part0 : PLift (Verified (trials 13 p13) 0 13) :=
  ⟨(block 0 13 (by decide +kernel))⟩
theorem ok13 : Verified (trials 13 p13) 0 13 :=
  ok13part0.down

set_option maxHeartbeats 1000000000 in
set_option maxRecDepth 40000 in
def p11 : List Nat := [23, 67, 89, 199, 353, 397, 463, 617, 661]
private def ok11part0 : PLift (Verified (trials 11 p11) 0 11) :=
  ⟨(block 0 11 (by decide +kernel))⟩
theorem ok11 : Verified (trials 11 p11) 0 11 :=
  ok11part0.down

end SwitchTests

/-! ## Combining the two quadratic invariants -/

namespace FourOnesSwitch
open FourOnesEarly SwitchTests

private def Sound (q : ℕ) : Prop :=
  ∀ x A B C : ℕ, x^2 = 1+2^(3+2520*A)+2^(3+2520*B)+2^(3+2520*C) →
    switched q A B C

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

set_option exponentiation.threshold 2520 in
private theorem power_mod (A p q : ℕ) (h : 2^(2520*q)%p=1) :
    (power p (A%q) : ZMod p) = 2^(3+2520*A) := by
  have hpow : (2:ZMod p)^(2520*q) = 1 := by
    have ht := congrArg (fun n : ℕ => (n:ZMod p)) h
    simpa only [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using ht
  change (((8 * (2^2520 % p)^(A%q))%p : ℕ) : ZMod p) = _
  rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_mod,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_ofNat,←pow_mul,pow_add]
  rw [pow_eq_pow_of_modEq ((Nat.mod_modEq A q).mul_left' 2520) hpow]
  rw [show (8:ZMod p) = 2^3 by norm_num]

private theorem not_fail {A B C x p q : ℕ}
    (h : x^2 = 1+2^(3+2520*A)+2^(3+2520*B)+2^(3+2520*C))
    (hp : p.Prime) (hpow : 2^(2520*q)%p=1) :
    fail p (A%q) (B%q) (C%q) ≠ true := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := residue p (A%q) (B%q) (C%q)
  have hsq : IsSquare (s:ZMod p) := by
    refine ⟨(x:ZMod p),?_⟩
    rw [← sq, ← Nat.cast_pow, h]
    change (((1+power p (A%q)+power p (B%q)+power p (C%q))%p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod]
    push_cast
    rw [power_mod A p q hpow,power_mod B p q hpow,power_mod C p q hpow]
  intro hf
  rw [fail,Nat.ble_eq,PairTree.exp_eq] at hf
  change 2 ≤ s^(p/2)%p at hf
  have h₂ := hp.two_le
  have he : (s:ZMod p)^(p/2) = 0 ∨ (s:ZMod p)^(p/2) = 1 := by
    by_cases hz : (s:ZMod p) = 0
    · exact .inl (by rw [hz, zero_pow (by omega : p/2 ≠ 0)])
    · exact .inr ((ZMod.euler_criterion p hz).mp hsq)
  rw [← Nat.cast_pow] at he
  rcases he with he|he
  · have ht := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_zero] at ht
    omega
  · have ht := congrArg ZMod.val he
    rw [ZMod.val_natCast,ZMod.val_one] at ht
    omega

private theorem pattern {q i j k : ℕ} (l : List ℕ) (h : trials q l i j k = true)
    (hh : ∀ p ∈ l, fail p i j k ≠ true) : sym q i j k = true := by
  induction l with
  | nil => exact h
  | cons p ps ih =>
    change (fail p i j k || trials q ps i j k) = true at h
    rw [Bool.or_eq_true] at h
    exact ih (h.resolve_left (hh p (by simp))) (fun r hr => hh r (by simp [hr]))

private theorem swap12 {q A B C : ℤ} (h : switched q A B C) :
    switched q B A C := by
  obtain ⟨t,ht⟩ := h
  refine ⟨t,?_⟩
  rcases ht with ⟨s,v,w⟩|⟨s,v,w⟩|⟨s,v,w⟩
  · exact .inr (.inl ⟨v,s,w⟩)
  · exact .inl ⟨v,s,w⟩
  · exact .inr (.inr ⟨v,s,w⟩)

private theorem sorted {q x A B C : ℕ} (l : List ℕ)
    (hp : ∀ p ∈ l, p.Prime) (hm : ∀ p ∈ l, 2^(2520*q)%p=1)
    (verified : Verified (trials q l) 0 q)
    (hq : 0<q) (hab : B%q ≤ A%q) (hbc : C%q ≤ B%q)
    (hs : x^2 = 1+2^(3+2520*A)+2^(3+2520*B)+2^(3+2520*C)) :
    switched q A B C := by
  have hg := verified (A%q) (Nat.zero_le _) (Nat.mod_lt A hq) (B%q) hab (C%q) hbc
  have ht := pattern l hg (fun p h => not_fail hs (hp p h) (hm p h))
  have dbl (X Y : ℕ) (he : X%q = 2*(Y%q)%q) : (X:ℤ) ≡ 2*(Y:ℤ) [ZMOD ↑q] := by
    have hh : X ≡ 2 * Y [MOD q] := he.trans (Nat.mul_mod_mod 2 Y q)
    simpa using Int.natCast_modEq_iff.mpr hh
  simp only [sym,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ht
  rcases ht with ⟨hab',hac⟩|⟨hbc',hba⟩
  · exact ⟨C,.inr (.inr ⟨dbl A C hac,dbl B C (hab'.symm.trans hac),.refl _⟩)⟩
  · exact ⟨A,.inl ⟨.refl _,dbl B A hba,dbl C A (hbc'.symm.trans hba)⟩⟩

private theorem sound {q : ℕ} (l : List ℕ)
    (hp : ∀ p ∈ l, p.Prime) (hm : ∀ p ∈ l, 2^(2520*q)%p=1)
    (verified : Verified (trials q l) 0 q) (hq : 0<q) : Sound q := by
  intro x A B C hs
  have top (a b c : ℕ) (h : x^2 = 1+2^(3+2520*a)+2^(3+2520*b)+2^(3+2520*c))
      (hb : b%q ≤ a%q) (hc : c%q ≤ a%q) : switched q a b c := by
    rcases le_total (c%q) (b%q) with hcb|hbc
    · exact sorted l hp hm verified hq hb hcb h
    · rw [add_right_comm (1+2^(3+2520*a))] at h
      exact (sorted l hp hm verified hq hc hbc h).swap
  by_cases hba : B%q ≤ A%q
  · by_cases hca : C%q ≤ A%q
    · exact top A B C hs hba hca
    · rw [add_right_comm (1+2^(3+2520*A)),add_right_comm 1] at hs
      exact (swap12 (top C A B hs (by omega) (by omega))).swap
  · by_cases hcb : C%q ≤ B%q
    · rw [add_right_comm 1] at hs
      exact swap12 (top B A C hs (by omega) hcb)
    · rw [add_right_comm (1+2^(3+2520*A)),add_right_comm 1] at hs
      exact (swap12 (top C A B hs (by omega) (by omega))).swap

private theorem sound11 : Sound 11 :=
  sound p11 (by norm_num [p11]) (by decide +kernel) ok11 (by decide)

private theorem sound13 : Sound 13 :=
  sound p13 (by norm_num [p13]) (by decide +kernel) ok13 (by decide)

private theorem sound17 : Sound 17 :=
  sound p17 (by norm_num [p17]) (by decide +kernel) ok17 (by decide)

private theorem sound19 : Sound 19 :=
  sound p19 (by norm_num [p19]) (by decide +kernel) ok19 (by decide)

private theorem sound23 : Sound 23 :=
  sound p23 (by norm_num [p23]) (by decide +kernel) ok23 (by decide)

private theorem sound29 : Sound 29 :=
  sound p29 (by norm_num [p29]) (by decide +kernel) ok29 (by decide)

private theorem sound31 : Sound 31 :=
  sound p31 (by norm_num [p31]) (by decide +kernel) ok31 (by decide)

private theorem sound37 : Sound 37 :=
  sound p37 (by norm_num [p37]) (by decide +kernel) ok37 (by decide)

private theorem sound41 : Sound 41 :=
  sound p41 (by norm_num [p41]) (by decide +kernel) ok41 (by decide)

private theorem sound43 : Sound 43 :=
  sound p43 (by norm_num [p43]) (by decide +kernel) ok43 (by decide)

private theorem sound47 : Sound 47 :=
  sound p47 (by norm_num [p47]) (by decide +kernel) ok47 (by decide)

private theorem sound53 : Sound 53 :=
  sound p53 (by norm_num [p53]) (by decide +kernel) ok53 (by decide)

private theorem sound59 : Sound 59 :=
  sound p59 (by norm_num [p59]) (by decide +kernel) ok59 (by decide)

private theorem sound61 : Sound 61 :=
  sound p61 (by norm_num [p61]) (by decide +kernel) ok61 (by decide)

private theorem sound67 : Sound 67 :=
  sound p67 (by norm_num [p67]) (by decide +kernel) ok67 (by decide)

private theorem sound71 : Sound 71 :=
  sound p71 (by norm_num [p71]) (by decide +kernel) ok71 (by decide)

private theorem sound73 : Sound 73 :=
  sound p73 (by norm_num [p73]) (by decide +kernel) ok73 (by decide)

private theorem sound79 : Sound 79 :=
  sound p79 (by norm_num [p79]) (by decide +kernel) ok79 (by decide)

private theorem sound83 : Sound 83 :=
  sound p83 (by norm_num [p83]) (by decide +kernel) ok83 (by decide)

private theorem sound89 : Sound 89 :=
  sound p89 (by norm_num [p89]) (by decide +kernel) ok89 (by decide)

private theorem sound97 : Sound 97 :=
  sound p97 (by norm_num [p97]) (by decide +kernel) ok97 (by decide)

private theorem sound101 : Sound 101 :=
  sound p101 (by norm_num [p101]) (by decide +kernel) ok101 (by decide)

private theorem sound103 : Sound 103 :=
  sound p103 (by norm_num [p103]) (by decide +kernel) ok103 (by decide)

private theorem sound107 : Sound 107 :=
  sound p107 (by norm_num [p107]) (by decide +kernel) ok107 (by decide)

private theorem sound109 : Sound 109 :=
  sound p109 (by norm_num [p109]) (by decide +kernel) ok109 (by decide)

private theorem sound113 : Sound 113 :=
  sound p113 (by norm_num [p113]) (by decide +kernel) ok113 (by decide)

private theorem all_sound {q : ℕ} (hq : q ∈ morePrimes) : Sound q := by
  simp only [morePrimes,firstPrimes,List.mem_append,List.mem_cons,List.not_mem_nil,
    or_false,or_assoc] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sound11
  · exact sound13
  · exact sound17
  · exact sound19
  · exact sound23
  · exact sound29
  · exact sound31
  · exact sound37
  · exact sound41
  · exact sound43
  · exact sound47
  · exact sound53
  · exact sound59
  · exact sound61
  · exact sound67
  · exact sound71
  · exact sound73
  · exact sound79
  · exact sound83
  · exact sound89
  · exact sound97
  · exact sound101
  · exact sound103
  · exact sound107
  · exact sound109
  · exact sound113

theorem exceptionalSieve2520 {x a b c q : ℕ} (hs : x^2 = 1+2^a+2^b+2^c)
    (ha : a%2520 = 3) (hb : b%2520 = 3) (hc : c%2520 = 3) (hq : q ∈ morePrimes) :
    switched q (((a:ℤ)-3)/2520) (((b:ℤ)-3)/2520) (((c:ℤ)-3)/2520) := by
  rw [show ((a:ℤ)-3)/2520 = (↑(a/2520):ℤ) by omega,
      show ((b:ℤ)-3)/2520 = (↑(b/2520):ℤ) by omega,
      show ((c:ℤ)-3)/2520 = (↑(c/2520):ℤ) by omega]
  apply all_sound hq x
  rwa [show 3+2520*(a/2520)=a by omega, show 3+2520*(b/2520)=b by omega,
    show 3+2520*(c/2520)=c by omega]

theorem exceptionalSieve : FourOnes.SwitchInput := by
  intro x a b c hs h q hq
  obtain ⟨ha,hb,hc⟩ : a%2520 = 3 ∧ b%2520 = 3 ∧ c%2520 = 3 := by
    rcases h with ⟨_,_,_⟩|⟨_,_,_⟩|⟨_,_,_⟩ <;> omega
  exact exceptionalSieve2520 hs ha hb hc hq

end FourOnesSwitch

open LargestExponent.FourOnes

theorem result : _root_.FourOnes.Reduction.LargestExponentBound := by
  intro x a b c ha hab hbc hl hc hs h8 h10 h11 hf
  have he : Expansion x a b c := ⟨by omega,hab,hbc,hs⟩
  have high := highest PairTree.done FourOnesSwitch.exceptionalSieve he hc hf
  unfold FourOnesEarly.P at high
  omega

end LargestExponent
