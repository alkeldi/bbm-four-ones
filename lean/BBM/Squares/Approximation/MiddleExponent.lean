import BBM.Squares.Approximation.FloorSums
import BBM.Squares.Approximation.Series

/-!
# A bound on the middle exponent
-/

namespace BBM.Squares

open Reduction (Large Expansion)

section
namespace Pade.Bounds
open Real Approximation.Series

private theorem entropy_const (a b l u : ℕ) (ha : 0<a) (hb : 0<b)
    (hl : 2^l*(a^a*b^b)^100 ≤ ((a+b)^(a+b))^100)
    (hu : ((a+b)^(a+b))^100 ≤ 2^u*(a^a*b^b)^100) :
    (l:ℝ)/100 ≤ entE (a+b:ℕ) a ∧ entE (a+b:ℕ) a ≤ (u:ℝ)/100 := by
  have hl' := (Nat.cast_le (α:=ℝ)).mpr hl
  have hu' := (Nat.cast_le (α:=ℝ)).mpr hu
  push_cast at hl' hu'
  have x := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hl'
  have y := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hu'
  simp (disch := positivity) only [Real.logb_mul,Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at x y
  rw [entE,← Nat.cast_sub (by omega : a ≤ a+b),Nat.add_sub_cancel_left]
  simp only [entH,Rat.cast_natCast,Real.logb_abs]
  push_cast at x y ⊢
  constructor <;> linarith only [x,y]

private theorem scaled_entropy (a b n : ℕ) {L U : ℝ}
    (h : L ≤ entE (a+b:ℕ) a ∧ entE (a+b:ℕ) a ≤ U) :
    L*n - logb 2 ((a+b:ℕ)* (n:ℝ)+1) ≤ logb 2 (((a+b)*n).choose (a*n):ℝ) ∧
    logb 2 (((a+b)*n).choose (a*n):ℝ) ≤ U*n := by
  have hp := Nat.cast_nonneg (α:=ℝ) n
  obtain ⟨hu,hl⟩ := choose_entropy (Nat.mul_le_mul_right n (Nat.le_add_right a b))
  cases n with
  | zero => simp
  | succ n =>
    have he := Escale ((n+1:ℕ):ℚ) ((a+b:ℕ):ℚ) (a:ℚ) (by positivity)
    rw [← Nat.cast_mul,← Nat.cast_mul,mul_comm (n+1) (a+b),mul_comm (n+1) a] at he
    rw [he] at hu hl
    rw [Nat.cast_mul] at hl
    rw [Rat.cast_natCast] at hu hl
    constructor <;> linarith only [hu,hl,mul_le_mul_of_nonneg_left h.1 hp,
      mul_le_mul_of_nonneg_left h.2 hp]

theorem choose5_17 (n : ℕ) :
    17.01*n - logb 2 (22*(n:ℝ)+1) ≤ logb 2 ((22*n).choose (5*n):ℝ) ∧
    logb 2 ((22*n).choose (5*n):ℝ) ≤ 17.02*n := by
  have e := entropy_const 5 17 1701 1702 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  have g := scaled_entropy 5 17 n e
  norm_num at g
  constructor <;> linarith only [g.1,g.2]

end Pade.Bounds

end

section
namespace Pade.Bounds
open Pade.Polynomials Real

def Mass : Prop :=
  ∀ n : ℕ, 10^20 ≤ n → ∃ Ω : ℕ, 0 < Ω ∧
    4.14*(n:ℝ) ≤ Real.logb 2 Ω ∧
    (∀ j, (Ω:ℤ) ∣ (P (5*n) (17*n)).coeff j) ∧
    ∀ j, (Ω:ℤ) ∣ (Q (5*n) (17*n)).coeff j

theorem logsmall {n : ℕ} (hn : 10^20 ≤ n) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 34*n+1) :
    logb 2 x ≤ 0.001*(n:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x/2^20 by positivity)
  rw [Real.log_div hx.ne' (by positivity),Real.log_pow] at h
  have h₂ := Real.log_two_gt_d9
  have h₃ := Real.log_two_lt_d9
  have hn' : (10:ℝ)^20 ≤ n := by exact_mod_cast hn
  rw [Real.logb,div_le_iff₀ (by linarith : 0 < Real.log 2)]
  norm_num at h
  linarith only [h,hx',hn',h₃,mul_le_mul_of_nonneg_right h₂.le (Nat.cast_nonneg (α:=ℝ) n)]

/-! ## A bound on the middle exponent -/

theorem strong_aux {x b d m n Ω : ℕ}
    (hn : 10^20 ≤ n) (hm : 204*n ≤ m) (hm' : m < 204*n+204)
    (hd : 0 < d) (hdb : d < 2^(b+1)) (hx : x^2=2^(2*m+15)+d)
    (ho : 0 < Ω) (hl : 4.14*(n:ℝ) ≤ Real.logb 2 Ω)
    (hp : ∀ j, (Ω:ℤ) ∣ (P (5*n) (17*n)).coeff j)
    (hq : ∀ j, (Ω:ℤ) ∣ (Q (5*n) (17*n)).coeff j) :
    13*(2*m+15) < 50*(b+1) := by
  have h := log_bound (by omega : 0 < 5*n) (by omega : 5*n ≤ 17*n) (by omega) hd hdb hx ho hp hq
  dsimp only at h
  rw [show 5*n+17*n=22*n by omega] at h
  push_cast at h
  have hm₀ : 204*(n:ℝ) ≤ m := by exact_mod_cast hm
  have hm₁ : (m:ℝ) < 204*n+204 := by exact_mod_cast hm'
  have hn₀ : (10:ℝ)^20 ≤ n := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := choose5_17 n
  have hx₁ := logsmall hn (by positivity : 0 < 22*(n:ℝ)+1) (by linarith)
  have hx₂ := logsmall hn (by positivity : 0 < 2*(17*(n:ℝ))+1) (by linarith)
  by_contra! h'
  have hb : 50*((b:ℝ)+1) ≤ 13*(2*m+15) := by exact_mod_cast h'
  rcases h with h|h
  · linarith only [hb,h,h₂,hl,hm₀,hn₀]
  · linarith only [h,h₁,hl,hm₁,hn₀,hx₁,hx₂]

theorem strong (mass : Mass) {x a b c : ℕ} (hex : Expansion x a b c)
    (hodd : c%2=1) (hc : 28*10^23 ≤ c) : 13*c < 50*(b+1) := by
  obtain ⟨ha,hab,hbc,hs⟩ := hex
  obtain ⟨m,hm⟩ : ∃ m, c = 2*m+15 := ⟨(c-15)/2,by omega⟩
  let n := m/204
  have hn : 10^20 ≤ n := by unfold n; omega
  obtain ⟨Ω,ho,hl,hp,hq⟩ := mass n hn
  have h₁ := Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 0 < a)
  rw [pow_zero] at h₁
  have h₂ := Nat.pow_le_pow_right (by decide : 0<2) hab
  rw [pow_succ] at h₂
  have hdb : 1+2^a+2^b < 2^(b+1) := by rw [pow_succ]; omega
  rw [hm] at hs ⊢
  exact strong_aux (x:=x) hn (by unfold n; omega) (by unfold n; omega)
    (by positivity) hdb (by omega) ho hl hp hq

end Pade.Bounds
end

section
namespace Pade.Bounds

open Approximation Approximation.LogSums Finset

theorem mass_of_data {k : ℕ} (hk : 10 ≤ k) (hk' : k ≤ 1000000)
    (l : List (ℚ × ℚ)) (hl : ∀ s ∈ l, (1:ℚ)/(2*k) ≤ s.1 ∧ s.1 ≤ 10)
    (hs : LogSums.norm l ≤ 100000) (hb : LogSums.balance l = 0)
    (hm : (2.885:ℝ) + 1.39*(LogSums.loss l:ℝ)/k ≤ LogSums.mass l)
    (hw : ∀ n : ℕ, 10^20 ≤ n → ∀ p ∈ bbPrimes n k, 0 < LogSums.W l (p/n) →
      LogSums.W l (p/n) ≤ 1 ∧ (p+1)/2 ≤ (5*n)%p ∧ (p+1)/2 ≤ (17*n)%p) : Mass := by
  intro n hn
  let S := (bbPrimes n k).filter (fun p : ℕ => 0 < W l (p/n))
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := (mem_filter.mp (mem_filter.mp h).1).2.1
  have ho (p : ℕ) (h : p ∈ S) : Odd p := by
    apply (hp p h).odd_of_ne_two
    have ht := (mem_filter.mp (mem_filter.mp h).1).2.2
    intro he
    rw [he] at ht
    omega
  have hd (z : ℤ) (h : ∀ p ∈ S, (p:ℤ) ∣ z) : ((∏ p ∈ S, p : ℕ):ℤ) ∣ z :=
    Int.natCast_dvd.mpr (prod_primes_dvd _
      (fun p h' => Nat.prime_iff.mp (hp p h')) (fun p h' => Int.natCast_dvd.mp (h p h')))
  refine ⟨∏ p ∈ S, p, prod_pos (fun p h => (hp p h).pos), ?_, ?_, ?_⟩
  · have he (p : ℕ) (h : p ∈ S) : (p:ℝ) ≠ 0 := by exact_mod_cast (hp p h).ne_zero
    rw [Real.logb,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),Nat.cast_prod,
      Real.log_prod he]
    refine le_trans ?_ (le_trans (bb_prime_lower n k hn hk hk' l hl hs hb) ?_)
    · have h₁ := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n)
      have h₂ := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (Nat.cast_nonneg n)
      linarith only [h₁,h₂,Nat.cast_nonneg (α:=ℝ) n]
    unfold S
    rw [sum_filter]
    apply sum_le_sum
    intro p h
    split
    next hpos =>
      have hx : (W l (p/n):ℝ) ≤ 1 := by exact_mod_cast (hw n hn p h hpos).1
      simpa using mul_le_mul_of_nonneg_right hx (Real.log_natCast_nonneg p)
    next hneg =>
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_gt hneg)
        (Real.log_natCast_nonneg p)
  · intro j
    apply hd
    intro p h
    obtain ⟨_,ht,hr⟩ := hw n hn p (mem_filter.mp h).1 (mem_filter.mp h).2
    exact prime_coeff_P (hp p h) (ho p h) ht hr j
  · intro j
    apply hd
    intro p h
    obtain ⟨_,ht,hr⟩ := hw n hn p (mem_filter.mp h).1 (mem_filter.mp h).2
    exact prime_coeff_Q (hp p h) (ho p h) ht hr j

end Pade.Bounds
end

section
namespace Pade.Bounds
open Approximation Approximation.LogSums Approximation.Divisors Real

theorem proved_mass : Mass := by
  obtain ⟨hl,hs,hb,hm⟩ := checks5
  refine mass_of_data (k:=3000) (by decide) (by decide) l5 hl hs hb ?_ ?_
  · have hu := Rat.cast_mono (K:=ℝ) hm
    push_cast at hu
    have hh := lb_le l5 (fun v h => lt_of_lt_of_le (by norm_num) (hl v h).1)
    have hn := (bb_loss l5).1
    have hp : (0:ℝ) ≤ loss l5 := by exact_mod_cast hn
    have hq : (0:ℝ) ≤ lb l5 := by linarith only [hu,hp]
    exact hu.trans ((mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) hq).trans hh)
  · intro n hn p hp hw
    exact test_ok test5 (by decide) (by omega) (Finset.mem_filter.mp hp).2.2 hw

end Pade.Bounds
end

end BBM.Squares
