import Squares.Reductions
import Squares.Pade

/-!
# The initial range and two boundary cases

Treat the cases where the largest exponent is below 2048 or even, or where
the smallest positive exponent is 3. The finite sieve is in `FourInitial.SmallCase`.
-/

namespace InitialCases

open FourOnes (twoRoots)
open FourOnes.Pade (fallingBinom falling_choose)

namespace FourInitial

def SmallTop : Prop := ∀ x a b c : ℕ, 3 ≤ a → a < b → b < c → c < 2048 →
    x^2 = 1+2^a+2^b+2^c → x=13 ∨ x=15 ∨ x=47 ∨ x=111

def EvenTop : Prop := ∀ x a b c : ℕ, 3 ≤ a → a < b → b < c → 2048 ≤ c →
    c%2=0 → x^2 ≠ 1+2^a+2^b+2^c

def LowestThree : Prop := ∀ x b c : ℕ, 3 < b → b < c → 2048 ≤ c →
    c%2=1 → x^2 ≠ 9+2^b+2^c

end FourInitial

/-! ## Even largest exponent -/

section
namespace FourInitial
namespace EvenProof
namespace FourOnesEarly

theorem evenMargins {m a b T R : ℤ} (hm : 1024 ≤ m) (ha : 26 ≤ a)
    (hgap : 2*a < m+4) (hb : 5*m+6 < 3*b)
    (ht : 6*m ≤ 5*a*T) (ht' : 5*a*T < 6*m+5*a)
    (hr : m ≤ 4*a*R) (hr' : 4*a*R < m+4*a) :
    let p := 100*a*T + 101*(R+1)
    let q := 100*(m+1+a*R)+101*(T+1)
    p < 100*(b-2) ∧ q < 100*(b-2) ∧
    p+200 < 100*(a-2)*(T+R) ∧ q+200 < 100*(a-2)*(T+R) := by
  have hT : 5*a*T ≤ 8*m := by
    by_cases ht0 : 5*a ≤ 2*m
    · linarith
    have hT' : T ≤ 3 := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ T-4 by omega) (show 0 ≤ a by omega)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hT') (show 0 ≤ a by omega)]
  have hR : 100*a*R ≤ 51*m := by
    by_cases hr0 : 4*a ≤ m
    · linarith
    have hR' : R ≤ 1 := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ R-2 by omega) (show 0 ≤ a by omega)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR') (show 0 ≤ a by omega)]
  have hTpos : 0 ≤ T := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) h.le]
  have hRpos : 0 ≤ R := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ a by omega) h.le]
  have hTl : 26*T ≤ a*T := mul_le_mul_of_nonneg_right ha hTpos
  have hRl : 26*R ≤ a*R := mul_le_mul_of_nonneg_right ha hRpos
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

end FourOnesEarly

namespace FourOnesEven
open FourOnesEarly

private theorem mono {a b : ℕ} (h : a ≤ b) : (2:ℤ)^a ≤ 2^b :=
  pow_le_pow_right₀ (by decide) h

private theorem twice {a b : ℕ} (h : a < b) : 2*(2:ℤ)^a ≤ 2^b := by
  rw [← pow_succ']
  exact mono h

private theorem ev {a : ℕ} (h : 0 < a) : (2:ℤ) ∣ 2^a := by
  simpa using pow_dvd_pow (2:ℤ) (show 1 ≤ a by omega)

private theorem middle {a b : ℕ} (h1 : (2:ℤ)^a < 2^b)
    (h2 : (2:ℤ)^b < 2*2^a) : False := by
  rcases le_or_gt b a with h | h
  · exact (not_lt_of_ge (mono h)) h1
  · exact (not_lt_of_ge (twice h)) h2

private theorem apart {a y : ℤ} (hy : 0 < y) (hd : y ∣ a)
    (h : -y < a) (h' : a < y) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)

set_option maxHeartbeats 900000 in
theorem lowerGap {x : ℤ} {a b m : ℕ} (hx : 0 < x) (hm : 1024 ≤ m)
    (ha : 3 ≤ a) (hab : a < b) (hb : b < 2*m)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^(2*m)) :
    (2:ℤ)^m < x ∧ 2*x+4 < 3*2^m ∧ a ≤ m ∧ m+2 ≤ b ∧ 2*a < m+4 := by
  have hp : 32 ≤ (2:ℤ)^m := mono (a:=5) (by omega)
  have hap : 8 ≤ (2:ℤ)^a := mono (a:=3) ha
  have hab' := twice hab
  have hb' := twice hb
  rw [mul_comm 2 m,pow_mul] at hsq hb'
  have hlo : (2:ℤ)^m < x := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hx.le h]
  have hhi : 2*x+4 < 3*2^m := by
    by_contra! h
    nlinarith [mul_self_le_mul_self (show 0 ≤ 3*(2:ℤ)^m-4 by omega)
      (show 3*(2:ℤ)^m-4 ≤ 2*x by omega),sq_nonneg ((2:ℤ)^m-24)]
  have hb1 : m+1 ≤ b := by
    by_contra! h
    have h' := mono (a:=b) (b:=m) (by omega)
    nlinarith [mul_self_le_mul_self (show 0 ≤ (2:ℤ)^m+1 by omega) (show (2:ℤ)^m+1 ≤ x by omega)]
  have hx' : x ≠ (2:ℤ)^m+1 := by
    intro h
    have := mono hb1
    rw [pow_succ] at this
    rw [h] at hsq
    nlinarith
  have ham : a ≤ m := by
    by_contra! h
    have d : (2:ℤ)^(m+1) ∣ (1-x)*(1+x) := by
      rw [show (1-x)*(1+x) = -(2^a+2^b+2^(m*2)) by rw [pow_mul]; nlinarith]
      exact dvd_neg.mpr (dvd_add (dvd_add (pow_dvd_pow _ h) (pow_dvd_pow _ hb1))
        (pow_dvd_pow _ (by omega)))
    rcases twoRoots (by decide : (1:ℤ)%2=1) d with hd | hd
    · have dd := dvd_add hd (dvd_refl ((2:ℤ)^m))
      have := apart (by omega : 0 < (2:ℤ)^m) dd (by omega) (by omega)
      omega
    · have dd := dvd_sub hd (dvd_refl ((2:ℤ)^m))
      have := apart (by omega : 0 < (2:ℤ)^m) dd (by omega) (by omega)
      omega
  have hap' := mono ham
  have hb2 : m+2 ≤ b := by
    by_contra! h
    rw [show b=m+1 by omega,pow_succ (2:ℤ) m] at hsq
    nlinarith [mul_self_le_mul_self (show 0 ≤ (2:ℤ)^m+2 by omega) (show (2:ℤ)^m+2 ≤ x by omega)]
  refine ⟨hlo,hhi,ham,hb2,?_⟩
  by_contra! h
  let F : ℤ := 1+2^(a-1)
  have hf : F%2=1 := by
    have := ev (a:=a-1) (by omega)
    unfold F
    omega
  have he : 2*F=2+(2:ℤ)^a := by
    unfold F
    rw [mul_add,← pow_succ',show a-1+1=a by omega]
    ring
  have hd : (2:ℤ)^((m+1)+1) ∣ (F-x)*(F+x) := by
    rw [show (F-x)*(F+x) = (2:ℤ)^((a-1)*2)-(2^b+2^(m*2)) by
      unfold F at *
      rw [pow_mul,pow_mul]
      nlinarith]
    exact dvd_sub (pow_dvd_pow _ (by omega)) (dvd_add (pow_dvd_pow _ hb2)
      (pow_dvd_pow _ (by omega)))
  have hp' : (2:ℤ)^(m+1)=2*2^m := pow_succ' _ _
  rcases twoRoots hf hd with hd | hd
  · have := apart (by omega : 0 < (2:ℤ)^(m+1)) hd (by omega) (by omega)
    omega
  · have := apart (by omega : 0 < (2:ℤ)^(m+1)) hd (by omega) (by omega)
    omega

private theorem oddObstruction {k m : ℕ} {e : ℤ} (h : k < m)
    (hh : ((2:ℤ)^k)^2 = (2^(k+1)+2^(m+1))*e) : False := by
  let n := m-k
  have hn : 0 < n := by unfold n; omega
  have hpow : (2:ℤ)^(m+1) = 2^(k+1) * 2^n := by
    rw [← pow_add,show k+1+n=m+1 by unfold n; omega]
  have hd : ((2:ℤ)^n+1) ∣ 2^(k*2) := by
    refine ⟨2^(k+1)*e,?_⟩
    rw [pow_mul,hh,hpow]
    ring
  obtain ⟨s,hs⟩ := ev hn
  have hc : IsCoprime ((2:ℤ)^n+1) 2 := ⟨1,-s,by linarith⟩
  have d : ((2:ℤ)^n+1) ∣ 1 := hc.pow_right.dvd_of_dvd_mul_left
    (show ((2:ℤ)^n+1) ∣ 2^(k*2)*1 by simpa using hd)
  have := Int.le_of_dvd (by decide : 0<(1:ℤ)) d
  have := Int.pow_pos (m:=n) (by decide : 0<(2:ℤ))
  omega

set_option maxHeartbeats 900000 in
private theorem lowerError {k m a : ℕ} {e : ℤ} (hk : 1 ≤ k) (hkm : k+2 ≤ m)
    (ham : a ≤ m) (he : 0 < e)
    (h : ((2:ℤ)^k-e)^2 = 1+2^a+2^(m+1)*e) :
    (2:ℤ)^(k+1) < e^2 := by
  have hp : 0 < (2:ℤ)^k := Int.pow_pos (by decide)
  have hm : 0 < (2:ℤ)^m := Int.pow_pos (by decide)
  have he' : e ≠ 1 := by
    intro he1
    have hu := twice (a:=k) (b:=m-1) (by omega)
    have hu' := twice (a:=m-1) (b:=m) (by omega)
    have ha := mono ham
    rw [he1,pow_succ (2:ℤ) m] at h
    apply middle (a:=m+1) (b:=k*2)
    · rw [pow_succ (2:ℤ) m,pow_mul]
      nlinarith [Int.pow_pos (m:=a) (by decide : 0<(2:ℤ))]
    · rw [pow_succ (2:ℤ) m,pow_mul]
      nlinarith
  have hk' : (2:ℤ)^(k+1) ∣ e^2-1-2^a := by
    rw [show e^2-1-2^a = 2^(m+1)*e+2^(k+1)*e-(2:ℤ)^(k*2) by
      rw [pow_succ (2:ℤ) k,pow_mul]
      nlinarith]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_right _ _)) (pow_dvd_pow _ (by omega))
  by_contra! hle
  have hs : 1 < e^2 := by nlinarith [show 2 ≤ e by omega]
  by_cases ha : k+1 ≤ a
  · have h1 : (2:ℤ)^(k+1) ∣ e^2-1 := by
      simpa using dvd_add hk' (pow_dvd_pow (2:ℤ) ha)
    have := Int.le_of_dvd (by omega : 0<e^2-1) h1
    omega
  have h1 := twice (a:=a) (b:=k+1) (by omega)
  have hap : 0 < (2:ℤ)^a := Int.pow_pos (by decide)
  have h2 := apart (by omega : 0 < (2:ℤ)^(k+1)) hk' (by omega) (by omega)
  apply oddObstruction (k:=k) (m:=m) (e:=e) (by omega)
  rw [pow_succ (2:ℤ) k]
  nlinarith

set_option maxHeartbeats 1000000 in
theorem evenGaps {x : ℤ} {a b m : ℕ} (hx : 0 < x) (hm : 1024 ≤ m)
    (ha : 3 ≤ a) (hab : a < b) (hb : b < 2*m)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^(2*m)) :
    2*a < m+4 ∧ 5*m+6 < 3*b := by
  obtain ⟨hlo,_,ham,hb2,hgap⟩ := lowerGap hx hm ha hab hb hsq
  refine ⟨hgap,?_⟩
  let k := b-m-1
  let t := x-2^m
  let e := (2:ℤ)^k-t
  have ht : 0 < t := by unfold t; omega
  have hk : 1 ≤ k := by unfold k; omega
  have hkm : k+2 ≤ m := by unfold k; omega
  have hpm : 32 ≤ (2:ℤ)^m := mono (a:=5) (by omega)
  have hpa : 8 ≤ (2:ℤ)^a := mono (a:=3) ha
  have hpk : 2 ≤ (2:ℤ)^k := mono (a:=1) hk
  have hh : t^2 = 1+2^a+2^(m+1)*e := by
    have hb' : (2:ℤ)^b = 2^(m+1)*2^k := by
      rw [← pow_add,show m+1+k=b by unfold k; omega]
    rw [hb',mul_comm 2 m,pow_mul,pow_succ (2:ℤ) m] at hsq
    unfold e t
    rw [pow_succ (2:ℤ) m]
    nlinarith
  have he : 0 < e := by
    have h1 := mono ham
    have hpm1 : (2:ℤ)^(m+1)=2*2^m := pow_succ' _ _
    have h0 : 0 ≤ e := by
      by_contra! h
      have h2 := mul_le_mul_of_nonneg_left (show e ≤ -1 by omega)
        (show 0 ≤ (2:ℤ)^(m+1) by omega)
      nlinarith
    by_contra! h
    have he0 : e = 0 := by omega
    have ht' : t = (2:ℤ)^k := by unfold e at he0; omega
    rw [ht',he0,mul_zero,add_zero,← pow_mul] at hh
    have h3 := ev (a:=k*2) (by omega)
    have h4 := ev (a:=a) (by omega)
    omega
  have hlow := lowerError hk hkm ham he (by
    rw [show (2:ℤ)^k-e=t by unfold e; ring]
    exact hh)
  have hu : 2^(m+1)*e < ((2:ℤ)^k)^2 := by
    have hle : t ≤ (2:ℤ)^k := by unfold e at he; omega
    nlinarith [mul_self_le_mul_self ht.le hle]
  have hpow : (2:ℤ)^(k+1+(m+1)*2) < 2^(k*2*2) := by
    rw [pow_add,pow_mul,pow_mul,pow_mul]
    have hl := mul_lt_mul_of_pos_right hlow
      (show 0 < ((2:ℤ)^(m+1))^2 by exact pow_pos (Int.pow_pos (by decide)) _)
    have hs := mul_self_lt_mul_self
      (show 0 ≤ (2:ℤ)^(m+1)*e by exact (mul_pos (Int.pow_pos (by decide)) he).le) hu
    nlinarith only [hl,hs]
  have hfin : k+1+(m+1)*2 < k*2*2 := by
    by_contra! h
    exact (not_lt_of_ge (mono h)) hpow
  unfold k at hfin
  omega

end FourOnesEven

namespace FourOnesEven

set_option maxHeartbeats 600000 in
theorem pellSeed {x₀ y₀ u l : ℤ} {a d n : ℕ} (ha : 3 ≤ a)
    (hn : d/2+1 ≤ n) (hx : 0 < x₀)
    (hseed : x₀^2 - 2^(d%2)*(1+2^d)*y₀^2 = 1+2^a)
    (hbound : 2^(d%2)*(1+2^d)*y₀^2 ≤ (1+2^a)*2^d)
    (hu : u%2=1) (horbit : (2:ℤ)^n = u*y₀+2^(d/2+1)*l*x₀) : d < a := by
  by_contra! had
  have hv : (2:ℤ)^(d/2+1) ∣ y₀ := by
    have he : IsCoprime (2:ℤ) u := ⟨-(u/2),1,by rw [one_mul]; omega⟩
    apply he.pow_left.dvd_of_dvd_mul_left
    rw [show u*y₀=(2:ℤ)^n-2^(d/2+1)*l*x₀ by linarith]
    exact dvd_sub (pow_dvd_pow _ hn) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hz : y₀ = 0 := by
    have hp := Int.pow_pos (m:=d) (by decide : 0<(2:ℤ))
    have hpd := Int.pow_pos (m:=d%2) (by decide : 0<(2:ℤ))
    have hpv := Int.pow_pos (m:=d/2) (by decide : 0<(2:ℤ))
    have hle : 2^(d%2)*y₀^2 ≤ (2:ℤ)^d := by
      apply le_of_mul_le_mul_left _ (show 0 < 1+(2:ℤ)^d by omega)
      have h1 := mul_le_mul_of_nonneg_right (mono had) hp.le
      nlinarith only [hbound,h1]
    have heq : (2:ℤ)^d = 2^(d%2)*(2^(d/2))^2 := by
      rw [← pow_mul,← pow_add,show d%2+d/2*2=d by omega]
    have hle' : y₀^2 ≤ ((2:ℤ)^(d/2))^2 := by
      apply le_of_mul_le_mul_left _ hpd
      exact hle.trans_eq heq
    rw [pow_succ'] at hv
    apply apart (by omega) hv
    · by_contra! hy
      nlinarith [mul_self_le_mul_self hpv.le (show (2:ℤ)^(d/2) ≤ -y₀-1 by omega)]
    · by_contra! hy
      nlinarith [mul_self_le_mul_self hpv.le (show (2:ℤ)^(d/2) ≤ y₀-1 by omega)]
  rw [hz] at hseed horbit
  have hroot : x₀^2 = 1+(2:ℤ)^a := by simpa using hseed
  have ha3 : a = 3 := by
    by_contra ha'
    have hp : 8 ≤ (2:ℤ)^(a-1) := mono (a:=3) (by omega)
    have hpow : (2:ℤ)^a = 2*2^(a-1) := by
      rw [←pow_succ',show a-1+1=a by omega]
    have hsize : x₀+1 < (2:ℤ)^(a-1) := by
      by_contra! h
      nlinarith [mul_self_le_mul_self (show 0 ≤ (2:ℤ)^(a-1)-1 by omega)
        (show (2:ℤ)^(a-1)-1 ≤ x₀ by omega),sq_nonneg ((2:ℤ)^(a-1)-4)]
    have hdiv : (2:ℤ)^((a-1)+1) ∣ (1-x₀)*(1+x₀) := by
      rw [show a-1+1=a by omega,show (1-x₀)*(1+x₀)=-(2:ℤ)^a by nlinarith]
      exact dvd_neg.mpr (dvd_refl _)
    rcases twoRoots (by decide : (1:ℤ)%2=1) hdiv with hd | hd
    · have := apart (by omega : 0<(2:ℤ)^(a-1)) hd (by omega) (by omega)
      nlinarith
    · have := apart (by omega : 0<(2:ℤ)^(a-1)) hd (by omega) (by omega)
      omega
  rw [ha3] at hroot
  have hx3 : x₀ = 3 := by nlinarith
  rw [hx3,mul_zero,zero_add] at horbit
  have h3 : (3:ℤ) ∣ 2^n := by rw [horbit]; exact dvd_mul_left _ _
  exact (by decide : ¬(3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h3)

end FourOnesEven

namespace FourOnesEven

open FourOnesEarly

def padeP (T R : ℕ) (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (T+1),
    (Nat.choose (T+R-j) R : ℚ) * fallingBinom ((R:ℚ)+1/2) j * z^j

def padeQ (T R : ℕ) (z : ℚ) : ℚ :=
  ∑ j ∈ Finset.range (R+1),
    (Nat.choose (T+R-j) T : ℚ) * fallingBinom ((T:ℚ)-1/2) j * z^j

structure PadeEvaluation (a T R s : ℕ) (F P Q : ℤ) : Prop where
  num : (P:ℚ) = padeP s R (2^a)
  den : (Q:ℚ) = padeQ s R (2^a)
  approximation : (2:ℤ)^((a-2)*(T+R)) ∣ F*Q-P
  numSize : P.natAbs^100 ≤ 2^(100*a*T + 101*(R+1))
  denSize : Q.natAbs^100 ≤ 2^(100*a*R + 101*(T+1))

def PadeInput : Prop :=
  ∀ a T R : ℕ, 26 ≤ a → 1 ≤ T →
    ∃ F P Q P' Q' : ℤ,
      F % 2 = 1 ∧
      (2:ℤ)^((a-2)*(T+R)+1) ∣ F^2-(1+2^a) ∧
      PadeEvaluation a T R T F P Q ∧
      PadeEvaluation a T R (T-1) F P' Q' ∧
      P*Q' - P'*Q ≠ 0

private theorem ceil_choice (n d : ℕ) (hd : 0 < d) :
    ∃ k : ℕ, n ≤ d*k ∧ d*k < n+d := by
  let v := n+d-1
  have h₁ := Nat.div_add_mod v d
  have h₂ := Nat.mod_lt v hd
  exact ⟨v/d, by unfold v at *; omega, by unfold v at *; omega⟩

theorem pade_margins {a b m T R : ℕ} (hm : 1024 ≤ m) (ha : 26 ≤ a)
    (hgap : 2*a < m+4) (hb : 5*m+6 < 3*b)
    (ht : 6*m ≤ 5*a*T) (ht' : 5*a*T < 6*m+5*a)
    (hr : m ≤ 4*a*R) (hr' : 4*a*R < m+4*a) :
    let B := min (b-1) ((a-2)*(T+R))
    1 ≤ B ∧ 100*a*T + 101*(R+1) < 100*(B-1) ∧
      100*(m+1+a*R)+101*(T+1) < 100*(B-1) := by
  have h := evenMargins (m := m) (a := a) (b := b) (T := T) (R := R)
    (by exact_mod_cast hm) (by exact_mod_cast ha) (by exact_mod_cast hgap)
    (by exact_mod_cast hb) (by exact_mod_cast ht) (by exact_mod_cast ht')
    (by exact_mod_cast hr) (by exact_mod_cast hr')
  dsimp only at h ⊢
  have he : ((a:ℤ)-2)*(↑T+↑R) = (((a-2)*(T+R):ℕ):ℤ) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 2 ≤ a)]
    norm_num
  have ep : 100*(a:ℤ)*T + 101*(R+1:ℤ) = ((100*a*T + 101*(R+1) : ℕ):ℤ) := by
    push_cast
    rfl
  have eq : 100*((m:ℤ)+1+(a:ℤ)*R)+101*(T+1:ℤ) =
      ((100*(m+1+a*R)+101*(T+1):ℕ):ℤ) := by
    push_cast
    rfl
  rw [mul_assoc 100 ((a:ℤ)-2), he, ep, eq] at h
  omega

private theorem small_of_pow100 {y e B : ℕ}
    (h : y^100 ≤ 2^e) (he : e < 100*(B-1)) :
    y < 2^(B-1) := by
  apply lt_of_pow_lt_pow_left₀ 100 (Nat.zero_le _)
  rw [← pow_mul, mul_comm (B-1) 100]
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) he)

private theorem linear_zero {x P Q : ℤ} {B : ℕ} (hb : 1 ≤ B)
    (hP : P.natAbs < 2^(B-1)) (hQ : (x*Q).natAbs < 2^(B-1))
    (hd : (2:ℤ)^B ∣ x*Q-P) : x*Q=P := by
  have hp : ((2:ℤ)^B).natAbs = 2^(B-1) + 2^(B-1) := by
    rw [Int.natAbs_pow, ← two_mul, ← pow_succ', Nat.sub_add_cancel hb]
    rfl
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

theorem PadeEvaluation.force {a T R s m B : ℕ} {F P Q x : ℤ}
    (ev : PadeEvaluation a T R s F P Q)
    (hx : x.natAbs ≤ 2^(m+1)) (hs : (2:ℤ)^B ∣ F-x)
    (hb : 1 ≤ B) (hle : B ≤ (a-2)*(T+R))
    (hp : 100*a*T + 101*(R+1) < 100*(B-1))
    (hq : 100*(m+1+a*R)+101*(T+1) < 100*(B-1)) : x*Q=P := by
  have hd : (2:ℤ)^B ∣ F*Q-P :=
    dvd_trans (pow_dvd_pow _ hle) ev.approximation
  have hd' : (2:ℤ)^B ∣ x*Q-P := by
    rw [show x*Q-P = F*Q-P-(F-x)*Q by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left hs _)
  have h : (x*Q).natAbs^100 ≤ 2^(100*(m+1+a*R)+101*(T+1)) := by
    rw [Int.natAbs_mul, mul_pow]
    calc
      _ ≤ ((2:ℕ)^(m+1))^100 * 2^(100*a*R + 101*(T+1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hx _) ev.denSize
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring
  exact linear_zero hb (small_of_pow100 ev.numSize hp) (small_of_pow100 h hq) hd'

private theorem signed_root {x F : ℤ} {a b m B E : ℕ}
    (hsq : x^2 = 1 + 2^a + 2^b + 2^(2*m)) (hb : b < 2*m)
    (hodd : F % 2 = 1) (hf : (2:ℤ)^(E+1) ∣ F^2-(1+2^a))
    (h₁ : B+1 ≤ b) (h₂ : B ≤ E) :
    ∃ y : ℤ, y.natAbs = x.natAbs ∧ (2:ℤ)^B ∣ F-y := by
  have h : (2:ℤ)^(B+1) ∣ (F-x)*(F+x) := by
    rw [show (F-x)*(F+x) = (F^2-(1+2^a))-(2^b+2^(2*m)) by
      rw [mul_comm, ← sq_sub_sq, hsq]; ring]
    exact dvd_sub (dvd_trans (pow_dvd_pow _ (Nat.succ_le_succ h₂)) hf)
      (dvd_add (pow_dvd_pow _ h₁) (pow_dvd_pow _ (h₁.trans hb.le)))
  rcases twoRoots hodd h with h | h
  · exact ⟨x, rfl, h⟩
  · exact ⟨-x, Int.natAbs_neg x, by rwa [sub_neg_eq_add]⟩

theorem padeBound (pade : PadeInput) {x : ℤ} {a b m : ℕ} (hx : 0<x)
    (hm : 1024 ≤ m) (ha : 3≤a) (hab : a<b) (hb : b<2*m)
    (hgap : 2*a < m+4) (hgap' : 5*m+6<3*b)
    (hsq : x^2=1+2^a+2^b+2^(2*m)) : a≤25 := by
  by_contra! h
  obtain ⟨T,ht,ht'⟩ := ceil_choice (6*m) (5*a) (by omega)
  obtain ⟨R,hr,hr'⟩ := ceil_choice m (4*a) (by omega)
  have htpos : 1 ≤ T := by
    by_contra! h'
    rw [show T=0 by omega, mul_zero] at ht
    omega
  let B := min (b-1) ((a-2)*(T+R))
  obtain ⟨hB, hp, hq⟩ := pade_margins hm h hgap hgap' ht ht' hr hr'
  have hB₁ : B+1 ≤ b := by unfold B; omega
  have hB₂ : B ≤ (a-2)*(T+R) := min_le_right _ _
  obtain ⟨F,P,Q,P',Q',hf,hroot,ev,ev',hdet⟩ := pade a T R h htpos
  obtain ⟨y,hy,hy'⟩ := signed_root hsq hb hf hroot hB₁ hB₂
  have hsize : y.natAbs ≤ 2^(m+1) := by
    have hhi := (lowerGap hx hm ha hab hb hsq).2.1
    have hh : x.natAbs ≤ ((2:ℤ)^(m+1)).natAbs := by rw [pow_succ]; omega
    rw [hy]
    simpa using hh
  have eq := ev.force hsize hy' hB hB₂ hp hq
  have eq' := ev'.force hsize hy' hB hB₂ hp hq
  apply hdet
  rw [← eq, ← eq']
  ring

private def major (n r : ℕ) (z : ℚ) :=
  ∑ j ∈ Finset.range (n+1), (Nat.choose (n+r-j) r : ℚ) * z^j

private theorem major_rec (n r : ℕ) (z : ℚ) :
    major (n+1) (r+1) z = major (n+1) r z + major n (r+1) z := by
  unfold major
  rw [Finset.sum_range_succ, Finset.sum_range_succ _ (n+1)]
  rw [show n+1+(r+1)-(n+1)=r+1 by omega, show n+1+r-(n+1)=r by omega,
    Nat.choose_self, Nat.choose_self]
  have aux :
      (∑ j ∈ Finset.range (n+1), (Nat.choose (n+1+(r+1)-j) (r+1) : ℚ)*z^j) =
      (∑ j ∈ Finset.range (n+1), (Nat.choose (n+1+r-j) r : ℚ)*z^j) +
      (∑ j ∈ Finset.range (n+1), (Nat.choose (n+(r+1)-j) (r+1) : ℚ)*z^j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show n+1+(r+1)-j=n+1+r-j+1 by omega, show n+(r+1)-j=n+1+r-j by omega,
      Nat.choose_succ_succ', Nat.cast_add, add_mul]
  rw [aux]
  ring

private theorem major_bound (n r : ℕ) {z : ℚ} (hz : 201 ≤ z) :
    major n r z ≤ z^n * (201/200)^(r+1) := by
  have hz0 : 0 ≤ z := by linarith
  have step : z+201/200 ≤ z*(201/200) := by linarith
  induction n generalizing r with
  | zero =>
    simp [major]
    exact one_le_pow₀ (by norm_num)
  | succ n ih =>
    induction r with
    | zero =>
      have hrec : major (n+1) 0 z = major n 0 z + z^(n+1) := by
        simp [major, Finset.sum_range_succ _ (n+1)]
      rw [hrec]
      have h := ih 0
      rw [pow_succ z n]
      norm_num at h ⊢
      linarith only [h, mul_le_mul_of_nonneg_left step (pow_nonneg hz0 n)]
    | succ r hr =>
      rw [major_rec]
      apply (add_le_add hr (ih (r+1))).trans
      calc
        _ = (z^n * (201/200)^(r+1)) * (z + 201/200) := by ring
        _ ≤ (z^n * (201/200)^(r+1)) * (z * (201/200)) :=
          mul_le_mul_of_nonneg_left step (by positivity)
        _ = _ := by ring

private theorem rational_bound {a n r : ℕ} {u : ℚ} (ha : 26 ≤ a)
    (hu : ∀ j, |fallingBinom u j| ≤ 2^(r+1)) :
    |∑ j ∈ Finset.range (n+1), (Nat.choose (n+r-j) r : ℚ) *
      fallingBinom u j * ((2:ℚ)^a)^j| ≤ (2:ℚ)^(a*n) * (201/100)^(r+1) := by
  have hz : (201:ℚ) ≤ 2^a :=
    le_trans (b := (2:ℚ)^8) (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega))
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ (2:ℚ)^(r+1) * major n r (2^a) := by
      unfold major
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ ((2:ℚ)^a)^j),
        abs_of_nonneg (by positivity : (0:ℚ) ≤ Nat.choose (n+r-j) r)]
      calc
        _ ≤ (Nat.choose (n+r-j) r : ℚ)*2^(r+1)*((2:ℚ)^a)^j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu j) (by positivity)) (by positivity)
        _ = _ := by ring
    _ ≤ (2:ℚ)^(r+1)*(((2:ℚ)^a)^n*(201/200)^(r+1)) :=
      mul_le_mul_of_nonneg_left (major_bound n r hz) (by positivity)
    _ = _ := by
      rw [pow_mul, show (201/100:ℚ)=2*(201/200) by norm_num,
        mul_pow (2:ℚ) (201/200) (r+1)]
      ring

set_option maxHeartbeats 500000 in
theorem evaluation_size {a n r : ℕ} {P : ℤ} {u : ℚ} (ha : 26 ≤ a)
    (hu : ∀ j, |fallingBinom u j| ≤ 2^(r+1))
    (hP : (P:ℚ) = ∑ j ∈ Finset.range (n+1), (Nat.choose (n+r-j) r : ℚ) *
      fallingBinom u j * ((2:ℚ)^a)^j) :
    P.natAbs^100 ≤ 2^(100*a*n+101*(r+1)) := by
  have h := rational_bound (n := n) ha hu
  rw [← hP] at h
  have h' : |(P:ℚ)|^100 ≤ 2^(100*a*n+101*(r+1)) := by
    apply (pow_le_pow_left₀ (abs_nonneg _) h 100).trans
    rw [mul_pow, pow_add (2:ℚ), ← pow_mul, ← pow_mul, mul_comm (r+1) 100, pow_mul (201/100:ℚ),
      pow_mul (2:ℚ) 101, show a*n*100=100*a*n by ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h'
  apply (Nat.cast_le (α := ℚ)).mp
  rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact h'

private theorem falling_step (u : ℚ) (j : ℕ) :
    |fallingBinom u (j+1)| * ((j:ℚ)+1) = |fallingBinom u j| * |u-j| := by
  have he : fallingBinom u (j+1)*((j:ℚ)+1) = fallingBinom u j * (u-j) := by
    unfold fallingBinom
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
  have hh := congrArg abs he
  rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℚ) ≤ j+1)] at hh

private theorem falling_small {r j : ℕ} {u : ℚ}
    (hl : (r:ℚ)-1 ≤ u) (hu : u ≤ (r:ℚ)+1) (hj : j ≤ r+1) :
    |fallingBinom u j| ≤ ((r+1).choose j : ℚ) := by
  induction j with
  | zero => simp [fallingBinom]
  | succ j ih =>
    have h : (j:ℚ) ≤ r := by exact_mod_cast (show j ≤ r by omega)
    have hg : |u-j| ≤ ((r+1-j : ℕ):ℚ) := by
      rw [Nat.cast_sub (by omega : j ≤ r+1), Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr (by constructor <;> linarith)
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < (j:ℚ)+1)
    rw [falling_step, ← Nat.cast_succ, ← Nat.cast_mul,
      Nat.choose_succ_right_eq, Nat.cast_mul]
    exact mul_le_mul (ih (by omega)) hg (abs_nonneg _) (by positivity)

theorem falling_uniform {r : ℕ} {u : ℚ}
    (hl : (r:ℚ)-1 ≤ u) (hu : u ≤ (r:ℚ)+1) (j : ℕ) :
    |fallingBinom u j| ≤ (2:ℚ)^(r+1) := by
  induction j with
  | zero => simpa [fallingBinom] using (one_le_pow₀ (n := r+1) (by norm_num : (1:ℚ) ≤ 2))
  | succ j ih =>
    by_cases h : j+1 ≤ r+1
    · exact (falling_small hl hu h).trans (by exact_mod_cast Nat.choose_le_two_pow (r+1) (j+1))
    have h' : (r:ℚ)+1 ≤ j := by exact_mod_cast (show r+1 ≤ j by omega)
    have hg : |u-j| ≤ (j:ℚ)+1 := by
      exact abs_le.mpr (by constructor <;> linarith [Nat.cast_nonneg (α := ℚ) r])
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ) < (j:ℚ)+1)
    rw [falling_step]
    exact mul_le_mul ih hg (abs_nonneg _) (by positivity)

structure PadeValues (a T R s : ℕ) (F P Q : ℤ) : Prop where
  num : (P:ℚ) = padeP s R (2^a)
  den : (Q:ℚ) = padeQ s R (2^a)
  approximation : (2:ℤ)^((a-2)*(T+R)) ∣ F*Q-P

theorem PadeValues.estimates {a T R s : ℕ} {F P Q : ℤ} (ev : PadeValues a T R s F P Q)
    (ha : 26 ≤ a) (hs : s ≤ T) : PadeEvaluation a T R s F P Q := by
  refine ⟨ev.num, ev.den, ev.approximation, ?_, ?_⟩
  · have hu : ∀ j, |fallingBinom ((R:ℚ)+1/2) j| ≤ 2^(R+1) :=
      falling_uniform (by linarith) (by linarith)
    have h := evaluation_size (n := s) ha hu ev.num
    exact h.trans (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hs) _))
  · have hu : ∀ j, |fallingBinom ((s:ℚ)-1/2) j| ≤ 2^(s+1) :=
      falling_uniform (by linarith) (by linarith)
    have h := evaluation_size (P := Q) (n := R) ha hu (by
      rw [ev.den]
      unfold padeQ
      rw [Nat.add_comm s R])
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))

def PadeCore : Prop :=
  ∀ a T R : ℕ, 26 ≤ a → 1 ≤ T →
    ∃ F P Q P' Q' : ℤ,
      F % 2 = 1 ∧
      (2:ℤ)^((a-2)*(T+R)+1) ∣ F^2-(1+2^a) ∧
      PadeValues a T R T F P Q ∧
      PadeValues a T R (T-1) F P' Q' ∧
      P*Q' - P'*Q ≠ 0

theorem PadeCore.input (h : PadeCore) : PadeInput := by
  intro a T R ha ht
  obtain ⟨F,P,Q,P',Q',hf,hroot,v,w,d⟩ := h a T R ha ht
  exact ⟨F,P,Q,P',Q',hf,hroot,v.estimates ha le_rfl,w.estimates ha (by omega),d⟩

end FourOnesEven

namespace FourOnesEven

theorem falling_half_ne (r j : ℕ) : fallingBinom ((r:ℚ)-1/2) j ≠ 0 := by
  unfold fallingBinom
  apply div_ne_zero _ (by exact_mod_cast Nat.factorial_ne_zero j)
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ he
  have h : (2:ℚ)*r = 2*i+1 := by linarith
  have h' : 2*r = 2*i+1 := by exact_mod_cast h
  omega

end FourOnesEven

namespace FourOnesEven.PadeProof
open FourOnes.Pade.Polynomials

open Finset Polynomial
noncomputable section

theorem scaled_ne (s j : ℕ) : scaled s j ≠ 0 := by
  intro h
  have hn : (scaled s j : ℚ) ≠ 0 := by
    rw [scaled_cast, ← falling_choose]
    exact mul_ne_zero (falling_half_ne s j) (by positivity)
  exact hn (by rw [h, Int.cast_zero])

theorem lead_A (n r s : ℕ) : (A n r s).coeff n ≠ 0 := by
  rw [coeff_A, if_pos le_rfl, Nat.add_sub_cancel_left, Nat.choose_self, Nat.cast_one, one_mul]
  exact scaled_ne s n

theorem eval_A {a : ℕ} (ha : 2 ≤ a) (n r s : ℕ) :
    ((eval ((2:ℤ)^(a-2)) (A n r s) : ℤ) : ℚ) =
    ∑ j ∈ range (n+1), ((n+r-j).choose r : ℚ) *
      fallingBinom ((s:ℚ)-1/2) j * ((2:ℚ)^a)^j := by
  rw [A, eval_finsetSum, Int.cast_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [eval_mul, eval_C, eval_pow, eval_X, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, scaled_cast, ← falling_choose, Int.cast_pow, Int.cast_pow,
    Int.cast_ofNat, mul_assoc _ (_ * _), mul_assoc, ← mul_pow,
    show (4:ℚ) = 2^2 by norm_num, ← pow_add, Nat.add_sub_of_le ha, mul_assoc]

theorem eval_P {a : ℕ} (ha : 2 ≤ a) (T R : ℕ) :
    ((eval ((2:ℤ)^(a-2)) (P T R) : ℤ) : ℚ) = padeP T R (2^a) := by
  rw [P, eval_A ha, Nat.cast_succ, show (R:ℚ)+1-1/2=R+1/2 by ring]
  rfl

theorem eval_Q {a : ℕ} (ha : 2 ≤ a) (T R : ℕ) :
    ((eval ((2:ℤ)^(a-2)) (Q T R) : ℤ) : ℚ) = padeQ T R (2^a) := by
  rw [Q, eval_A ha, Nat.add_comm R T]
  rfl

theorem determinant_aux {p q r s : ℤ[X]} {T R : ℕ}
    (hp : p.natDegree ≤ T) (hq : q.natDegree ≤ R)
    (hp' : p.coeff T ≠ 0) (hq' : q.coeff R ≠ 0)
    (hrs : (r*s).natDegree < T+R)
    (hd : (X:ℤ[X])^(T+R) ∣ p*q - r*s) {z : ℤ} (hz : z ≠ 0) :
    eval z p * eval z q - eval z r * eval z s ≠ 0 := by
  have hpoly : p*q-r*s = C (p.coeff T * q.coeff R) * X^(T+R) := by
    ext j
    rw [coeff_C_mul_X_pow]
    rcases lt_trichotomy j (T+R) with h|h|h
    · rw [if_neg h.ne]
      exact X_pow_dvd_iff.mp hd j h
    · subst j
      rw [if_pos rfl, coeff_sub, coeff_eq_zero_of_natDegree_lt hrs, sub_zero,
        coeff_mul_add_eq_of_natDegree_le hp hq]
    · rw [if_neg h.ne', coeff_sub,
        coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le hp hq).trans_lt h),
        coeff_eq_zero_of_natDegree_lt (hrs.trans h), sub_zero]
  rw [← eval_mul, ← eval_mul, ← eval_sub, hpoly, eval_mul, eval_C, eval_pow, eval_X]
  exact mul_ne_zero (mul_ne_zero hp' hq') (pow_ne_zero _ hz)

theorem determinant {T R : ℕ} (ht : 1 ≤ T) {z : ℤ} (hz : z ≠ 0) :
    eval z (P T R) * eval z (Q (T-1) R) - eval z (P (T-1) R) * eval z (Q T R) ≠ 0 := by
  apply determinant_aux (T:=T) (R:=R) (deg_A _ _ _) (deg_A _ _ _)
      (lead_A _ _ _) (lead_A _ _ _) _ _ hz
  · exact (natDegree_mul_le_of_le (deg_A (T-1) R (R+1)) (deg_A R T T)).trans_lt
      (by omega : T-1+R < T+R)
  · have h₁ : (X:ℤ[X])^(T+R) ∣ F (T+R) * Q T R - P T R :=
      dvd_trans (pow_dvd_pow _ (by omega : T+R ≤ T+R+1)) (approx le_rfl)
    have h₂ : (X:ℤ[X])^(T+R) ∣ F (T+R) * Q (T-1) R - P (T-1) R :=
      dvd_trans (pow_dvd_pow _ (by omega : T+R ≤ T-1+R+1))
        (approx (by omega : T-1+R ≤ T+R))
    have h := dvd_sub (dvd_mul_of_dvd_left h₂ (Q T R)) (dvd_mul_of_dvd_left h₁ (Q (T-1) R))
    convert h using 1
    unfold P Q
    ring

theorem root_eval {a : ℕ} (ha : 3 ≤ a) (N : ℕ) :
    (2:ℤ)^((a-2)*N+1) ∣ (eval (2^(a-2)) (F N))^2-(1+2^a) := by
  have h := eval_dvd (x:=(2:ℤ)^(a-2)) (root N)
  rw [eval_pow, eval_X, eval_sub, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X,
    show (4:ℤ) * 2^(a-2) = 2^a by rw [show (4:ℤ) = 2^2 by norm_num, ← pow_add,
      Nat.add_sub_of_le (by omega : 2 ≤ a)],
    ← pow_mul] at h
  exact dvd_trans (pow_dvd_pow _ (by rw [Nat.mul_add, Nat.mul_one]; omega)) h

theorem odd_eval {a : ℕ} (ha : 3 ≤ a) (N : ℕ) :
    eval ((2:ℤ)^(a-2)) (F N) % 2 = 1 := by
  have h : (X:ℤ[X])^1 ∣ F N - 1 := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    have : j = 0 := by omega
    subst j
    rw [coeff_sub, sub_eq_zero, coeff_one, if_pos rfl]
    apply Int.cast_injective (α:=ℚ)
    rw [coeff_F (Nat.zero_le N), Ring.choose_zero_right, pow_zero, one_mul, Int.cast_one]
  have hd := eval_dvd (x:=(2:ℤ)^(a-2)) h
  rw [pow_one, eval_X, eval_sub, eval_one] at hd
  have hd' : (2:ℤ) ∣ eval ((2:ℤ)^(a-2)) (F N) - 1 :=
    dvd_trans (dvd_pow_self _ (by omega : a-2 ≠ 0)) hd
  omega

theorem values {a T R s : ℕ} (ha : 2 ≤ a) (hs : s ≤ T) (hs' : T ≤ s+1) :
    PadeValues a T R s (eval (2^(a-2)) (F (T+R))) (eval (2^(a-2)) (P s R))
      (eval (2^(a-2)) (Q s R)) := by
  refine ⟨eval_P ha s R, eval_Q ha s R, ?_⟩
  have h := eval_dvd (x:=(2:ℤ)^(a-2)) (approx (by omega : s+R ≤ T+R))
  rw [eval_pow, eval_X, eval_sub, eval_mul] at h
  rw [pow_mul]
  exact dvd_trans (pow_dvd_pow _ (by omega : T+R ≤ s+R+1)) h

end
end FourOnesEven.PadeProof

namespace FourOnesEven
open PadeProof FourOnes.Pade.Polynomials Polynomial

theorem padeCore : PadeCore := by
  intro a T R ha ht
  let z : ℤ := 2^(a-2)
  exact ⟨eval z (F (T+R)), eval z (P T R), eval z (Q T R), eval z (P (T-1) R),
    eval z (Q (T-1) R), odd_eval (by omega) _, root_eval (by omega) _,
    values (by omega) le_rfl (by omega), values (by omega) (by omega) (by omega),
    determinant ht (pow_ne_zero _ (by decide))⟩

theorem padeInput : PadeInput := padeCore.input

end FourOnesEven

namespace FourOnesEven

theorem pellStepNorm {D u v x y s : ℤ} (unit : u^2-D*v^2=1)
    (hs : s=1 ∨ s= -1) :
    (u*x-s*D*v*y)^2-D*(u*y-s*v*x)^2 = x^2-D*y^2 := by
  calc
    _ = (u^2-D*v^2)*(x^2-D*y^2) := by rcases hs with rfl | rfl <;> ring
    _ = _ := by rw [unit, one_mul]

set_option maxHeartbeats 600000 in
theorem pellDecrease {C D u v x y s : ℤ} (hC : 0 < C) (hD : 0 < D)
    (hu : 1 < u) (hv : 0 < v) (unit : u^2-D*v^2=1)
    (hx : 0 < x) (eqn : x^2-D*y^2=C) (hs : s=1 ∨ s= -1) (hsy : 0 ≤ s*y)
    (large : C*(u-1) < 2*D*y^2) : 0 < u*x-s*D*v*y ∧ u*x-s*D*v*y < x := by
  have hsq : (s*D*v*y)^2 = (D*v^2)*D*y^2 := by rcases hs with rfl | rfl <;> ring
  have hpos : 0 < u*x := mul_pos (by omega) hx
  have hnonneg : 0 ≤ s*D*v*y := by
    rw [show s*D*v*y = D*v*(s*y) by ring]
    exact mul_nonneg (mul_pos hD hv).le hsy
  constructor
  · apply sub_pos.mpr
    apply lt_of_mul_self_lt_mul_self₀ hpos.le
    rw [← sq, ← sq]
    apply sub_pos.mp
    calc
      0 < u^2*C + D*y^2 := add_pos_of_pos_of_nonneg
        (mul_pos (pow_pos (show 0<u by omega) _) hC) (mul_nonneg hD.le (sq_nonneg y))
      _ = u^2*C + (u^2-D*v^2)*D*y^2 := by rw [unit, one_mul]
      _ = (u*x)^2-(s*D*v*y)^2 := by rw [hsq, ← eqn]; ring
  · have hlt : (u-1)*x < s*D*v*y := by
      apply lt_of_mul_self_lt_mul_self₀ hnonneg
      rw [← sq, ← sq]
      apply sub_pos.mp
      calc
        0 < (u-1)*(2*D*y^2-C*(u-1)) := mul_pos (by omega) (sub_pos.mpr large)
        _ = (u^2-1)*D*y^2-((u-1)*x)^2 := by rw [← eqn]; ring
        _ = (s*D*v*y)^2-((u-1)*x)^2 := by
          rw [hsq,show u^2-1=D*v^2 by linarith only [unit]]
    linarith only [hlt]

theorem pellDescent {C D u v x y : ℤ} (hC : 0 < C) (hD : 0 < D)
    (hu : 1 < u) (hv : 0 < v) (unit : u^2-D*v^2=1)
    (hx : 0 < x) (eqn : x^2-D*y^2=C)
    (P : ℤ → ℤ → Prop) (initial : P x y)
    (step : ∀ X Y s : ℤ, s=1 ∨ s= -1 → P X Y → P (u*X-s*D*v*Y) (u*Y-s*v*X)) :
    ∃ X Y : ℤ, 0 < X ∧ X ≤ x ∧ X^2-D*Y^2=C ∧ 2*D*Y^2 ≤ C*(u-1) ∧ P X Y := by
  suffices ∀ n : ℕ, x ≤ n →
      ∃ X Y : ℤ, 0 < X ∧ X ≤ x ∧ X^2-D*Y^2=C ∧ 2*D*Y^2 ≤ C*(u-1) ∧ P X Y from
    this x.toNat (by omega)
  intro n
  induction n generalizing x y with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    by_cases small : 2*D*y^2 ≤ C*(u-1)
    · exact ⟨x,y,hx,le_rfl,eqn,small,initial⟩
    obtain ⟨s,hs,hsy⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ 0 ≤ s*y := by
      rcases le_total 0 y with h'|h'
      · exact ⟨1, .inl rfl, by simpa⟩
      · exact ⟨-1, .inr rfl, by simpa⟩
    obtain ⟨hx',hl⟩ := pellDecrease hC hD hu hv unit hx eqn hs hsy (lt_of_not_ge small)
    have eqn' := (pellStepNorm (x:=x) (y:=y) unit hs).trans eqn
    obtain ⟨X,Y,hX,hXl,hXY,hb,hP⟩ :=
      ih hx' eqn' (step _ _ _ hs initial) (by omega)
    exact ⟨X,Y,hX,hXl.trans hl.le,hXY,hb,hP⟩

def pellRelation (v y X Y : ℤ) : Prop :=
  ∃ U L : ℤ, U%2=1 ∧ y = U*Y+v*L*X

theorem pellRelation.step {D u v y X Y s : ℤ} (unit : u^2-D*v^2=1)
    (hu : u%2=1) (hv : 2 ∣ v) (hs : s=1 ∨ s= -1) (h : pellRelation v y X Y) :
    pellRelation v y (u*X-s*D*v*Y) (u*Y-s*v*X) := by
  obtain ⟨U,L,hU,hy⟩ := h
  refine ⟨U*u+s*D*v^2*L,U*s+u*L,?_,?_⟩
  · have ho : U*u ≡ 1*1 [ZMOD 2] :=
      (show U ≡ 1 [ZMOD 2] from hU).mul (show u ≡ 1 [ZMOD 2] from hu)
    have he : s*D*v^2*L ≡ 0 [ZMOD 2] := by
      apply Int.modEq_zero_iff_dvd.mpr
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by
        rw [sq]
        exact dvd_mul_of_dvd_left hv _) _) _
    exact ho.add he
  · calc
      y = (u^2-D*v^2)*(U*Y+v*L*X) := by rw [unit,one_mul,hy]
      _ = _ := by rcases hs with rfl|rfl <;> ring

theorem pellPowerUnit (d : ℕ) :
    (1+(2:ℤ)^(d+1))^2 - (2^(d%2)*(1+2^d))*(2^(d/2+1))^2 = 1 := by
  have h : (2:ℤ)^(d%2)*(2^(d/2+1))^2 = 2^d*4 := by
    rw [← pow_mul,← pow_add,show d%2+(d/2+1)*2=d+2 by omega,pow_add]
    norm_num
  rw [pow_succ (2:ℤ) d]
  calc
    _ = (1+(2:ℤ)^d*2)^2-(1+2^d)*(2^(d%2)*(2^(d/2+1))^2) := by ring
    _ = 1 := by rw [h]; ring

theorem pellPowerEquation {x : ℤ} {a b m : ℕ} (hb : b < 2*m)
    (hsq : x^2=1+2^a+2^b+2^(2*m)) :
    x^2 - 2^((2*m-b)%2)*(1+2^(2*m-b))*(2^(b/2))^2 = 1+2^a := by
  let d := 2*m-b
  have h : (2:ℤ)^(d%2)*(2^(b/2))^2=2^b := by
    rw [← pow_mul,← pow_add,show d%2+b/2*2=b by unfold d; omega]
  have ht : (2:ℤ)^d*2^b=2^(2*m) := by
    rw [← pow_add,show d+b=2*m by unfold d; omega]
  calc
    _ = x^2-(1+2^d)*(2^(d%2)*(2^(b/2))^2) := by unfold d; ring
    _ = _ := by rw [h,hsq]; linarith only [ht]

theorem pellGap {x : ℤ} {a b m : ℕ} (hx : 0<x) (_hm : 1024 ≤ m)
    (ha : 3≤a) (hab : a<b) (hb : b<2*m) (hgap : 5*m+6<3*b)
    (hsq : x^2=1+2^a+2^b+2^(2*m)) : 2*m-b<a := by
  let d := 2*m-b
  let v : ℤ := 2^(d/2+1)
  have hD : 0 < (2:ℤ)^(d%2)*(1+2^d) :=
    mul_pos (Int.pow_pos (by decide)) (add_pos (by decide) (Int.pow_pos (by decide)))
  have hu : 1 < 1+(2:ℤ)^(d+1) := by
    have := Int.pow_pos (m:=d+1) (by decide : 0<(2:ℤ))
    omega
  have hu' : (1+(2:ℤ)^(d+1))%2=1 := by rw [pow_succ]; omega
  have hv : 0 < v := Int.pow_pos (by decide)
  have hv' : 2 ∣ v := by unfold v; rw [pow_succ]; exact dvd_mul_left _ _
  have hC : 0 < 1+(2:ℤ)^a := add_pos (by decide) (Int.pow_pos (by decide))
  have seed : pellRelation v (2^(b/2)) x (2^(b/2)) :=
    ⟨1,0,by decide,by ring⟩
  obtain ⟨X,Y,hX,_,hEq,hBd,U,L,hU,hOrbit⟩ := pellDescent hC hD hu hv
    (pellPowerUnit d) hx (pellPowerEquation hb hsq) (pellRelation v (2^(b/2))) seed
    (fun _ _ _ hs h => pellRelation.step (pellPowerUnit d) hu' hv' hs h)
  have bound : (2:ℤ)^(d%2)*(1+2^d)*Y^2 ≤ (1+2^a)*2^d := by
    rw [pow_succ (2:ℤ) d] at hBd
    linarith only [hBd]
  exact pellSeed ha (by omega) hX hEq bound hU hOrbit

end FourOnesEven

namespace FourOnesEven

private def visit (x y : ℤ) : Prop :=
  y%56=32 ∨ (2*x+5*y)%56=32 ∨ (20*x+49*y)%56=32 ∨ (30*x+37*y)%56=32 ∨
  (41*y)%56=32 ∨ (26*x+37*y)%56=32 ∨ (36*x+49*y)%56=32 ∨ (54*x+5*y)%56=32

set_option maxHeartbeats 1000000 in
private theorem visitStable (X Y s : ℤ) (hs : s=1 ∨ s= -1) (h : visit X Y) :
    visit (5*X-s*6*2*Y) (5*Y-s*2*X) := by
  rcases hs with rfl|rfl
  · unfold visit at *
    rcases h with h | h | h | h | h | h | h | h
    · right; left; omega
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; left; omega
    · right; right; right; right; right; left; omega
    · right; right; right; right; right; right; left; omega
    · right; right; right; right; right; right; right; omega
    · left; omega
  · unfold visit at *
    rcases h with h | h | h | h | h | h | h | h
    · right; right; right; right; right; right; right; omega
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; left; omega
    · right; right; right; right; left; omega
    · right; right; right; right; right; left; omega
    · right; right; right; right; right; right; left; omega

private theorem forcedRoot {X z : ℤ} (hX : 0 < X) (h : X^2=z) :
    X = (z.toNat.sqrt : ℤ) := by
  rw [← h]
  have he : (X^2).toNat = X.toNat*X.toNat := by rw [sq,Int.toNat_mul hX.le hX.le]
  rw [he,← sq,Nat.sqrt_eq',Int.toNat_of_nonneg hX.le]

private theorem smallOne (X Y : ℤ) (hX : 0<X) (hE : X^2-6*Y^2=129)
    (hb : 2*6*Y^2≤129*(5-1)) (hP : visit X Y) : False := by
  have hl : -6 ≤ Y := by
    by_contra! h
    nlinarith [sq_nonneg (Y+7),show Y ≤ -7 by omega]
  have hu : Y ≤ 6 := by
    by_contra! h
    nlinarith [sq_nonneg (Y-7),show 7 ≤ Y by omega]
  have hF := forcedRoot hX (show X^2=129+6*Y^2 by linarith)
  clear hX hb
  subst X
  unfold visit at hP
  interval_cases Y <;> revert hP hE <;> decide +kernel

private theorem smallFour (X Y : ℤ) (hX : 0<X) (hE : X^2-17*Y^2=257)
    (hb : 2*17*Y^2≤257*(33-1)) (hP : 8 ∣ Y) : False := by
  obtain ⟨k,rfl⟩ := hP
  have hl : -1 ≤ k := by
    by_contra! h
    nlinarith [sq_nonneg (k+2),show k ≤ -2 by omega]
  have hu : k ≤ 1 := by
    by_contra! h
    nlinarith [sq_nonneg (k-2),show 2 ≤ k by omega]
  have hF := forcedRoot hX (show X^2=257+17*(8*k)^2 by linarith)
  clear hX hb
  subst X
  interval_cases k <;> revert hE <;> decide +kernel

private theorem smallSeven (X Y : ℤ) (hX : 0<X) (hE : X^2-258*Y^2=8193)
    (hb : 2*258*Y^2≤8193*(257-1)) (hP : 8 ∣ Y) : False := by
  obtain ⟨k,rfl⟩ := hP
  have hl : -7 ≤ k := by
    by_contra! h
    nlinarith [sq_nonneg (k+8),show k ≤ -8 by omega]
  have hu : k ≤ 7 := by
    by_contra! h
    nlinarith [sq_nonneg (k-8),show 8 ≤ k by omega]
  have hF := forcedRoot hX (show X^2=8193+258*(8*k)^2 by linarith)
  clear hX hb
  subst X
  interval_cases k <;> revert hE <;> decide +kernel

private theorem startsVisit (x : ℤ) {b : ℕ} (hb : 8 ≤ b) (hr : b%720=5) :
    visit x (2^(b/2)) := by
  have h8 : (8:ℤ) ∣ 2^(b/2) := pow_dvd_pow (2:ℤ) (show 3 ≤ b/2 by omega)
  have h7 : (2:ℤ)^(b/2) ≡ 4 [ZMOD 7] := by
    rw [show b/2=3*(b/6)+2 by omega,pow_add,pow_mul]
    have h := (show (2:ℤ)^3 ≡ 1 [ZMOD 7] by decide).pow (b/6)
    rw [one_pow] at h
    exact h.mul (Int.ModEq.refl (4:ℤ))
  have h7' : (2:ℤ)^(b/2)%7=4 := h7
  exact Or.inl (by omega)

theorem pellCases {x a b d : ℕ} (hx : 0<x) (hb : 8≤b) (hpar : b%2=d%2)
    (hsq : x^2=1+2^a+2^b+2^(b+d))
    (surv : (a=7 ∧ d=1 ∧ b%720=5) ∨ (a=8 ∧ d=4 ∧ b%720=4) ∨
      (a=13 ∧ d=7 ∧ b%720=5)) : False := by
  let m := (b+d)/2
  have hd : 0 < d := by omega
  have htop : 2*m=b+d := by unfold m; omega
  have hs : (x:ℤ)^2=1+2^a+2^b+2^(2*m) := by rw [htop]; exact_mod_cast hsq
  have he := pellPowerEquation (by omega : b<2*m) hs
  rw [show 2*m-b=d by omega] at he
  have hx' : 0<(x:ℤ) := by omega
  have h8 : (8:ℤ) ∣ 2^(b/2) := pow_dvd_pow (2:ℤ) (show 3 ≤ b/2 by omega)
  rcases surv with ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
  · change (x:ℤ)^2-6*(2^(b/2))^2=129 at he
    obtain ⟨X,Y,hX,_,hE,hB,hP⟩ := pellDescent (u:=5) (v:=2)
      (by decide) (by decide) (by decide) (by decide) (by decide) hx' he
      visit (startsVisit x hb hr) visitStable
    exact smallOne X Y hX hE hB hP
  · change (x:ℤ)^2-17*(2^(b/2))^2=257 at he
    obtain ⟨X,Y,hX,_,hE,hB,hP⟩ := pellDescent (u:=33) (v:=8)
      (by decide) (by decide) (by decide) (by decide) (by decide) hx' he
      (fun _ Y => 8 ∣ Y) h8 (by
        intro X Y s _ hy
        exact dvd_sub (dvd_mul_of_dvd_right hy _)
          (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))
    exact smallFour X Y hX hE hB hP
  · change (x:ℤ)^2-258*(2^(b/2))^2=8193 at he
    obtain ⟨X,Y,hX,_,hE,hB,hP⟩ := pellDescent (u:=257) (v:=16)
      (by decide) (by decide) (by decide) (by decide) (by decide) hx' he
      (fun _ Y => 8 ∣ Y) h8 (by
        intro X Y s _ hy
        exact dvd_sub (dvd_mul_of_dvd_right hy _)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : (8:ℤ) ∣ 16) _) _))
    exact smallSeven X Y hX hE hB hP

end FourOnesEven

namespace FourOnesEven

private def p12 := [3,5,7,13]
private def p36 := [19,37,73,109]
private def p144 := [17,97,241,257,433,577,673]
private def p720 := [11,31,41,61,151,181,331,631,1321]

private abbrev valid (D : ℕ) (ps : List ℕ) : Prop :=
  ∀ p ∈ ps, p.Prime ∧ p%2 = 1 ∧ 2^D%p = 1

private theorem certificates :
    valid 12 p12 ∧ valid 36 p36 ∧ valid 144 p144 ∧ valid 720 p720 :=
  by decide +kernel

private abbrev passes (a d r : ℕ) (ps : List ℕ) : Prop :=
  ∀ p ∈ ps, let y := (1+2^a+2^r+2^(r+d))%p
            y=0 ∨ y^((p-1)/2)%p=1

private abbrev survivor (a d r : ℕ) : Prop :=
  (a=7 ∧ d=1 ∧ r=5) ∨ (a=8 ∧ d=4 ∧ r=4) ∨ (a=13 ∧ d=7 ∧ r=5)

set_option maxHeartbeats 3000000 in
private theorem finite720 :
    ∀ a ∈ List.range 26, 3 ≤ a → ∀ d ∈ List.range a, 0 < d →
    ∀ r ∈ List.range 12, r%2=d%2 → passes a d r p12 →
    ∀ u ∈ List.range 3, let s := r+12*u
                        passes a d s p36 →
    ∀ v ∈ List.range 4, let t := s+36*v
                        passes a d t p144 →
    ∀ w ∈ List.range 5, let z := t+144*w
                        passes a d z p720 → survivor a d z := by decide +kernel

private theorem passes_of_square {x a b d D : ℕ} {ps : List ℕ} (h : valid D ps)
    (hsq : x^2=1+2^a+2^b+2^(b+d)) : passes a d (b%D) ps := by
  intro p hp
  obtain ⟨hprime,ho,hpow⟩ := h p hp
  have : Fact p.Prime := ⟨hprime⟩
  have : Fact (1 < p) := ⟨hprime.one_lt⟩
  have he : (2:ZMod p)^D = 1 := by
    have hh := congrArg (fun n : ℕ => (n:ZMod p)) hpow
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hh
  let N := 1+2^a+2^(b%D)+2^(b%D+d)
  have hN : (N:ZMod p) = (x:ZMod p)^2 := by
    rw [← Nat.cast_pow, hsq]
    unfold N
    push_cast
    rw [pow_add (2:ZMod p) b d, pow_eq_pow_mod b he, ← pow_add]
  change N%p=0 ∨ (N%p)^((p-1)/2)%p=1
  by_cases hx : (x:ZMod p) = 0
  · left
    rw [← ZMod.val_natCast,hN,hx,sq,zero_mul,ZMod.val_zero]
  · right
    rw [← ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_mod,hN,← pow_mul,
      show 2*((p-1)/2) = p-1 by omega,ZMod.pow_card_sub_one_eq_one hx,ZMod.val_one]

theorem sieve720 {x a b d : ℕ} (ha : 3≤a) (hu : a≤25)
    (hd : 0<d) (hda : d<a) (hpar : b%2=d%2)
    (hsq : x^2=1+2^a+2^b+2^(b+d)) : survivor a d (b%720) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := certificates
  have h := finite720 a (List.mem_range.mpr (by omega)) ha d
    (List.mem_range.mpr hda) hd (b%12) (List.mem_range.mpr (by omega)) (by omega)
    (passes_of_square h₁ hsq) (b%36/12) (List.mem_range.mpr (by omega))
  rw [show b%12+12*(b%36/12) = b%36 by omega] at h
  specialize h (passes_of_square h₂ hsq) (b%144/36) (List.mem_range.mpr (by omega))
  rw [show b%36+36*(b%144/36) = b%144 by omega] at h
  specialize h (passes_of_square h₃ hsq) (b%720/144) (List.mem_range.mpr (by omega))
  rw [show b%144+144*(b%720/144) = b%720 by omega] at h
  exact h (passes_of_square h₄ hsq)

end FourOnesEven
end EvenProof

open EvenProof.FourOnesEven

theorem evenTop : EvenTop := by
  intro x a b c ha hab hb hc ho hs
  obtain ⟨m,rfl⟩ : ∃ m, c=2*m := ⟨c/2,by omega⟩
  have hm : 1024 ≤ m := by omega
  have hx : 0 < x := by
    have hp : 0 < x^2 := by rw [hs]; positivity
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
  have hi : (x:ℤ)^2 = 1+2^a+2^b+2^(2*m) := by exact_mod_cast hs
  have hx' : 0 < (x:ℤ) := by omega
  obtain ⟨g,g'⟩ := evenGaps hx' hm ha hab hb hi
  have hu := padeBound padeInput hx' hm ha hab hb g g' hi
  have hd := pellGap hx' hm ha hab hb g' hi
  have he : x^2 = 1+2^a+2^b+2^(b+(2*m-b)) := by rwa [Nat.add_sub_of_le hb.le]
  have hr : b%2=(2*m-b)%2 := by omega
  exact pellCases hx (by omega) hr he (sieve720 ha hu (by omega) hd hr he)

end FourInitial
end

/-! ## Smallest positive exponent 3 -/

section
namespace FourInitial
namespace Three

theorem noLowThree {x : ℤ} {b c : ℕ} (hx : 0 < x) (hbc : b < c) (hc : 2048 ≤ c)
    (hBB : 13*c < 50*(b+1)) (hsq : x^2 = 9 + 2^b + 2^c) : False := by
  let t := min (c-1) (2*b-3)
  let F : ℤ := 9 + 2^(b-1)
  have ht : b ≤ t := by unfold t; omega
  have hbt : (2:ℤ)^(b-1) * 2 ≤ 2^t := by
    rw [← pow_succ,show b-1+1=b by omega]
    exact pow_le_pow_right₀ (by decide) ht
  have hbb : 2^b = (2:ℤ)^(b-1)*2 := by
    rw [← pow_succ,show b-1+1=b by omega]
  have hbig : 32 ≤ (2:ℤ)^(b-1) := by
    refine le_trans (b := (2:ℤ)^5) (by decide) ?_
    exact pow_le_pow_right₀ (by decide) (by omega)
  have hsize : 2*F + 6*x < 2*2^t := by
    have hpow : (2:ℤ)^(c+10) ≤ (2^t)^2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by decide) (by unfold t; omega)
    rw [pow_add] at hpow
    have hsmall : 2^b ≤ (2:ℤ)^c := pow_le_pow_right₀ (by decide) hbc.le
    have hroot : 12*x < 2^t := by
      by_contra! ht'
      have hh := mul_self_le_mul_self (Int.pow_pos (m:=t) (by decide : 0<(2:ℤ))).le ht'
      nlinarith
    unfold F
    omega
  have hd : (2:ℤ)^(t+1) ∣ (F-3*x)*(F+3*x) := by
    rw [show (F-3*x)*(F+3*x) = (2:ℤ)^((b-1)*2)-9*2^c by
      unfold F
      rw [pow_mul]
      rw [hbb] at hsq
      nlinarith]
    apply dvd_sub
    · exact pow_dvd_pow _ (by unfold t; omega)
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by unfold t; omega)) _
  have hf : F%2=1 := by
    have hh : (2:ℤ) ∣ 2^(b-1) := by
      simpa using pow_dvd_pow (2:ℤ) (show 1 ≤ b-1 by omega)
    unfold F
    omega
  have hF : 0 < F := by unfold F; omega
  have hpow : 0 < (2:ℤ)^t := Int.pow_pos (by decide)
  rcases twoRoots hf hd with hd' | hd'
  · have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by omega)
    have hthree : (3:ℤ) ∣ 2^(b-1) := by unfold F at hzero; omega
    exact (by decide : ¬(3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow hthree)
  · have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd' (by omega)
    omega

theorem noLowThreeWeak {x : ℤ} {b c : ℕ} (hx : 0 < x) (hbc : b < c) (hc : 2048 ≤ c)
    (hBB : 2*c < 10*(b+1)) (hsq : x^2 = 9 + 2^b + 2^c) : False := by
  by_cases h : 13*c < 50*(b+1)
  · exact noLowThree hx hbc hc h hsq
  let t := 3*b-10
  let Y : ℤ := 2^(b-3)
  let F : ℤ := 81+36*Y-8*Y^2
  have h₀ : 2^b = 8*Y := by
    unfold Y
    rw [show (8:ℤ) = 2^3 by norm_num,← pow_add,show 3+(b-3)=b by omega]
  have hd : (2:ℤ)^(t+1) ∣ (F-27*x)*(F+27*x) := by
    have he : (F-27*x)*(F+27*x) = Y^3 * (64*(Y-9)) - 729*2^c := by
      rw [h₀] at hsq
      unfold F
      rw [mul_comm,← sq_sub_sq,mul_pow,hsq]
      ring
    rw [he]
    apply dvd_sub
    · apply dvd_mul_of_dvd_left
      rw [show Y^3=(2:ℤ)^((b-3)*3) by rw [pow_mul]]
      exact pow_dvd_pow _ (by unfold t;omega)
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by unfold t;omega)) _
  have hx' : 64*x < (2:ℤ)^t := by
    have hpow : (2:ℤ)^(c+16) ≤ (2^t)^2 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by decide) (by unfold t;omega)
    rw [pow_add] at hpow
    have hb : (2:ℤ)^b ≤ 2^c := pow_le_pow_right₀ (by decide) hbc.le
    have hbig : 9 ≤ (2:ℤ)^c := le_trans (by decide : (9:ℤ) ≤ 2^4)
      (pow_le_pow_right₀ (by decide) (by omega))
    by_contra! he
    have hh := mul_self_le_mul_self (by positivity : (0:ℤ) ≤ 2^t) he
    nlinarith
  have hY : 1 ≤ Y := one_le_pow₀ (by decide : (1:ℤ) ≤ 2)
  have hY' : Y ≤ Y^2 := by nlinarith
  have hpow : Y^2 * 2^9 ≤ (2:ℤ)^t := by
    unfold Y
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by decide) (by unfold t;omega)
  have hf : F%2=1 := by unfold F;omega
  have he : F-27*x=0 ∨ F+27*x=0 := by
    rcases twoRoots hf hd with e|e
    · left
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by unfold F;omega)
    · right
      exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e (by unfold F;omega)
  have h₃ : (3:ℤ) ∣ Y^2 := by unfold F at he;omega
  have h₃' := Int.prime_three.dvd_of_dvd_pow h₃
  exact (by decide : ¬(3:ℤ) ∣ 2) (Int.prime_three.dvd_of_dvd_pow h₃')

namespace BB
open Real

theorem step_eq (n : ℕ) :
    ((3*n+1)*(3*n+2)*(3*n+3))*((4*(n+1)).choose (n+1)) =
    4*((4*n+1)*(4*n+2)*(4*n+3))*((4*n).choose n) := by
  have he := Nat.choose_mul_factorial_mul_factorial (show n ≤ 4*n by omega)
  rw [show 4*n-n=3*n by omega] at he
  have hf := Nat.choose_mul_factorial_mul_factorial (show n+1 ≤ 4*(n+1) by omega)
  rw [show 4*(n+1)-(n+1)=3*n+3 by omega] at hf
  conv_rhs at hf => rw [show 4*(n+1)=4*n+4 by omega, Nat.factorial_succ, Nat.factorial_succ,
    Nat.factorial_succ,Nat.factorial_succ,← he]
  conv_lhs at hf => rw [Nat.factorial_succ n,Nat.factorial_succ (3*n+2),
    Nat.factorial_succ (3*n+1),Nat.factorial_succ (3*n)]
  apply mul_left_cancel₀ (by positivity : (n+1)*n.factorial*(3*n).factorial ≠ 0)
  convert hf using 1 <;> ring

theorem step_lower {n : ℕ} (hn : 29 ≤ n) :
    46*((4*n).choose n) ≤ 5*((4*(n+1)).choose (n+1)) := by
  have he : ((3*n+1)*(3*n+2)*(3*n+3))*46 ≤ 5*(4*((4*n+1)*(4*n+2)*(4*n+3))) := by
    nlinarith [Nat.mul_le_mul_right (n^2) hn, Nat.mul_le_mul_right n hn]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3*n+1)*(3*n+2)*(3*n+3))
  rw [← mul_assoc, mul_left_comm _ 5, step_eq,← mul_assoc 5]
  exact Nat.mul_le_mul_right _ he

theorem step_log {n : ℕ} (hn : 29 ≤ n) :
    3.2 + logb 2 ((4*n).choose n) ≤ logb 2 ((4*(n+1)).choose (n+1)) := by
  have hh : (2:ℝ)^16 * 5^5 ≤ 46^5 := by norm_num
  have h₁ := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hh
  rw [logb_mul (by positivity) (by positivity),logb_pow,logb_pow,logb_pow,
    logb_self_eq_one (by norm_num)] at h₁
  push_cast at h₁
  have hc : 0 < ((4*n).choose n : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : n≤4*n)
  have hd : 0 < ((4*(n+1)).choose (n+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : n+1≤4*(n+1))
  have he : (46:ℝ)*((4*n).choose n) ≤ 5*((4*(n+1)).choose (n+1)) := by
    exact_mod_cast step_lower hn
  have h₂ := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) he
  rw [logb_mul (by positivity) hc.ne',logb_mul (by positivity) hd.ne'] at h₂
  linarith only [h₁,h₂]

theorem choose1_3_lower {n : ℕ} (hn : 29 ≤ n) :
    3.2*(n:ℝ)-3 ≤ logb 2 ((4*n).choose n) := by
  induction n,hn using Nat.le_induction with
  | base =>
    have he : (2:ℕ)^90 * (29:ℕ).factorial * (116-29:ℕ).factorial ≤ (116:ℕ).factorial := by
      decide +kernel
    rw [← Nat.choose_mul_factorial_mul_factorial (show 29 ≤ 116 by decide)] at he
    have hh : (2:ℕ)^90 ≤ (116:ℕ).choose 29 :=
      Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right he (Nat.factorial_pos _))
        (Nat.factorial_pos _)
    have hr : (2:ℝ)^90 ≤ ((4*29:ℕ).choose 29:ℝ) := by exact_mod_cast hh
    have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hr
    rw [logb_pow,logb_self_eq_one (by norm_num)] at hl
    push_cast at hl ⊢
    linarith only [hl]
  | succ n hn ih =>
    rw [Nat.cast_succ]
    exact le_trans (by linarith only [ih]) (step_log hn)

theorem choose1_3_upper (n : ℕ) : logb 2 ((4*n).choose n) ≤ 3.25*(n:ℝ) := by
  have hc : 0 < ((4*n).choose n:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : n≤4*n)
  have he : (3:ℝ)^(3*n) * ((4*n).choose n:ℝ) ≤ 4^(4*n) := by
    rw [show (4:ℝ)=1+3 by norm_num,add_pow]
    have hh := Finset.single_le_sum
      (f := fun i => (1:ℝ)^i * 3^(4*n-i) * ((4*n).choose i:ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : n<4*n+1))
    simpa only [one_pow,one_mul,show 4*n-n=3*n by omega] using hh
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) he
  rw [logb_mul (by positivity) hc.ne',logb_pow,logb_pow] at hl
  have h₁ : (4:ℝ)^16 ≤ (2:ℝ)^13 * 3^12 := by norm_num
  have h₂ := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h₁
  rw [logb_pow,logb_mul (by positivity) (by positivity),logb_pow,logb_pow,
    logb_self_eq_one (by norm_num)] at h₂
  push_cast at h₂ hl
  linarith only [hl,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) n)]

theorem degree_estimate {T R : ℕ} (ht : 29 ≤ T) (hr : 3*T ≤ R) (hr' : R ≤ 3*T+1) :
    3.2*(T:ℝ)-3 ≤ logb 2 ((T+R).choose T) ∧
    logb 2 ((T+R).choose T) ≤ 3.25*(T:ℝ)+1 := by
  have lo : (4*T).choose T ≤ (T+R).choose T := Nat.choose_le_choose T (by omega)
  have hi : (T+R).choose T ≤ 2*((4*T).choose T) := by
    apply (Nat.choose_le_choose T (by omega : T+R ≤ 4*T+1)).trans
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 4*T+1-T)
    rw [← Nat.choose_mul_succ_eq, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have h₀ : 0 < ((4*T).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ 4*T)
  have h₁ : 0 < ((T+R).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ T+R)
  refine ⟨(choose1_3_lower ht).trans (logb_le_logb_of_le (by norm_num) h₀
    (by exact_mod_cast lo)),?_⟩
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) h₁
    (show ((T+R).choose T:ℝ) ≤ 2*((4*T).choose T:ℝ) by exact_mod_cast hi)).trans
  rw [logb_mul (by norm_num) h₀.ne',logb_self_eq_one (by norm_num)]
  linarith only [choose1_3_upper T]

theorem width_log {T R : ℕ} (ht : 29 ≤ T) (hr : R ≤ 3*T+1) :
    logb 2 (2*(R:ℝ)+1) ≤ 8 + ((T:ℝ)-29)/16 := by
  have ht' : 29 ≤ (T:ℝ) := by exact_mod_cast ht
  have hr' : (R:ℝ) ≤ 3*T+1 := by exact_mod_cast hr
  have h₂ : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
    rw [log_div (by norm_num) (by norm_num),log_one] at h
    linarith
  have he : logb 2 ((2*(R:ℝ)+1) / 2^8) ≤ ((T:ℝ)-29)/16 := by
    rw [logb, div_le_iff₀ (by linarith : 0 < log 2)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ ((T:ℝ)-29)/16 by linarith)
    linarith only [h,ht',hr']
  rw [logb_div (by positivity) (by positivity),logb_pow,logb_self_eq_one (by norm_num)] at he
  push_cast at he
  linarith only [he]

end BB

namespace BB
open Real

theorem weak_bounds {T R m b : ℕ} (ht : 29 ≤ T) (hm : 34*T ≤ m)
    (hr : 3*T ≤ R) (hr' : R ≤ 3*T+1)
    (hm' : m < 17*(R-T+1)) (hb : 10*(b+1) ≤ 2*(2*m+15)) :
    let l := Real.logb 2 ((T+R).choose T : ℝ)
    17*(T:ℝ)+l+b+1-m-7.5 ≤ -1 ∧
    17*(T:ℝ)+m-5 + Real.logb 2 (2*(R:ℝ)+1) - 12.19*(T+R:ℝ)-l+0.001*T ≤ -1 := by
  dsimp only
  have ht' : (29:ℝ) ≤ T := by exact_mod_cast ht
  have hm₀ : (34:ℝ)*T ≤ m := by exact_mod_cast hm
  have hb₀ : (10:ℝ)*(b+1) ≤ 2*(2*m+15) := by exact_mod_cast hb
  have hl := width_log ht hr'
  obtain ⟨h₁,h₂⟩ := degree_estimate ht hr hr'
  constructor
  · linarith only [ht',hm₀,hb₀,h₂]
  · have hm₁ : (m:ℝ)+17*T ≤ 17*R+16 := by
      exact_mod_cast (show m+17*T ≤ 17*R+16 by omega)
    have hr₁ : (R:ℝ) ≤ 3*T+1 := by exact_mod_cast hr'
    linarith only [ht',hm₁,hr₁,h₁,hl]

theorem weak_middle {x b c d : ℕ} (hc : 2048 ≤ c) (ho : c%2 = 1)
    (hd : 0 < d) (hdb : d < 2^(b+1)) (hx : x^2 = 2^c+d) :
    2*c < 10*(b+1) := by
  let m := (c-15)/2
  let T := m/17/2
  let R := T + m/17
  have he : c=2*m+15 := by unfold m;omega
  have hm : 1017 ≤ m := by omega
  have ht : 29 ≤ T := by unfold T;omega
  have h₁ : 34*T ≤ m := by unfold T;omega
  have h₂ : 3*T ≤ R := by unfold R T;omega
  have h₃ : R ≤ 3*T+1 := by unfold R T;omega
  have h₄ : m < 17*(R-T+1) := by unfold R;omega
  have h₅ : 17*R ≤ m+17*T := by unfold R;omega
  by_contra! hb
  rw [he] at hb hx
  obtain ⟨hl,hu⟩ := weak_bounds ht h₁ h₂ h₃ h₄ hb
  have err := FourOnes.BB.log_bound (T:=T) (R:=R) (Ω:=1) (by omega) (by omega) h₅ hd hdb hx
    (by decide) (by simp) (by simp)
  simp only [Nat.cast_one,logb_one,zero_sub] at err
  exact err.elim (not_lt.mpr hl) (not_lt.mpr hu)

theorem noThree {x b c : ℕ} (hx : 0<x) (hbc : b<c) (hc : 2048≤c)
    (hodd : c%2=1) (hsq : x^2=9+2^b+2^c) : False := by
  have h₁ : 9+2^b < 2^(max b 4+1) := by
    have hb := Nat.pow_le_pow_right (by decide : 0<2) (le_max_left b 4)
    have h₀ := Nat.pow_le_pow_right (by decide : 0<2) (le_max_right b 4)
    rw [pow_succ]
    omega
  have h₂ := weak_middle (x:=x) hc hodd (by positivity) h₁
    (by rw [hsq,add_comm (9+2^b)])
  apply noLowThreeWeak (x:=(x:ℤ)) (by omega) hbc hc (by omega)
  exact_mod_cast hsq

end BB

end Three

theorem lowestThree : LowestThree := by
  intro x b c _ hbc hc ho hx
  have h : 0 < x := by
    have hpos : 0 < x^2 := by rw [hx]; positivity
    exact Nat.pos_of_ne_zero (fun he => by simp [he] at hpos)
  exact Three.BB.noThree h hbc hc ho hx

end FourInitial
end

/-! ## Largest exponent below 2048 -/

section
namespace FourInitial
namespace SmallCase
set_option maxHeartbeats 400000000
set_option maxRecDepth 100000

def loop (f : Nat → Bool) : Nat → Bool := Nat.rec true (fun i u => f i && u)

theorem loop_z (f : Nat → Bool) : loop f 0 = true := rfl
theorem loop_s (f : Nat → Bool) (k : Nat) : loop f (k+1) = (f k && loop f k) := rfl

theorem loop_at {f : Nat → Bool} {k : Nat} (h : loop f k) {i : Nat} (hi : i < k) : f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [loop_s, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl | hl
    · exact ih h.2 hl
    · exact hl.symm ▸ h.1

abbrev Test := Nat → Nat → Nat → Bool

def lift (m q : Nat) (t : Test) (a b c : Nat) :=
  loop (fun i => loop (fun j => loop (fun k => t (Nat.add a (Nat.mul m i)) (Nat.add b (Nat.mul m j)) (Nat.add c (Nat.mul m k))) q) q) q

theorem lift_at {a b c m q : Nat} {t : Test} (hq : 0 < q)
    (h : lift m q t (a%m) (b%m) (c%m)) : t (a%(m*q)) (b%(m*q)) (c%(m*q)) := by
  have eq (z : Nat) : z%(m*q) = z%m + m*(z/m%q) := by
    exact Nat.mod_mul
  have r := loop_at (loop_at (loop_at h (Nat.mod_lt (a/m) hq)) (Nat.mod_lt (b/m) hq))
    (Nat.mod_lt (c/m) hq)
  rw [eq a,eq b,eq c]
  exact r

def mask (p : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 2^((i*i)%p) ||| mask p i

theorem mask_bit {x p k : Nat} (hx : x < k) :
    (mask p k).testBit ((x*x)%p) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [mask,Nat.testBit_or]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hx) with hl|rfl
    · simp [ih hl]
    · simp

def bad (p bits n : Nat) := (Nat.land (Nat.shiftRight bits (Nat.mod n p)) 1) == 0

theorem good {p bits s x : Nat} (hp : 0 < p ∧ mask p p = bits) (hs : s % p = x^2 % p) :
    bad p bits s = false := by
  have h := mask_bit (p:=p) (Nat.mod_lt x hp.1)
  rw [← Nat.mul_mod, ← sq, ← hs, hp.2] at h
  change (((bits >>> (s % p)) &&& 1) == 0) = false
  apply beq_eq_false_iff_ne.mpr
  intro hz
  have h' := congrArg (fun v : Nat => v.testBit 0) hz
  simp [h] at h'

theorem period {p m : Nat} (hp : Nat.ModEq p (2^m) 1) (a : Nat) :
    Nat.ModEq p (2^(a%m)) (2^a) := by
  have h := (Nat.ModEq.refl (2^(a%m)) (n:=p)).mul (hp.pow (a/m))
  rw [one_pow,mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h
  exact h.symm

theorem periodic {p m a b c x bits : Nat}
    (hs : x^2 = 1+2^a+2^b+2^c) (hp : 0 < p ∧ mask p p = bits ∧ 2^m%p = 1%p) :
    bad p bits (1+2^(a%m)+2^(b%m)+2^(c%m)) = false := by
  apply good (x:=x) ⟨hp.1,hp.2.1⟩
  rw [hs]
  have h := period (m:=m) (p:=p) hp.2.2
  exact (((h a).add_left 1).add (h b)).add (h c)

theorem exact_mask {p x bits : Nat} (hp : 0 < p ∧ mask p p = bits) :
    bad p bits (x^2) = false := good hp rfl

def known (s : Nat) := s == 169 || s == 225 || s == 2209 || s == 12321

theorem known_ok {x : Nat} (h : known (x^2)) : x=13 ∨ x=15 ∨ x=47 ∨ x=111 := by
  simp only [known, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h|h)|h)|h
  · left; nlinarith
  · right; left; nlinarith
  · right; right; left; nlinarith
  · right; right; right; nlinarith

def inRange (a b c : Nat) : Bool :=
  Nat.ble 3 a && Nat.ble 3 b && Nat.ble 3 c &&
  !Nat.ble 2048 a && !Nat.ble 2048 b && !Nat.ble 2048 c &&
  !Nat.beq a b && !Nat.beq a c && !Nat.beq b c

theorem range_ok (a b c : Nat) : inRange a b c = true ↔
    (3 ≤ a ∧ 3 ≤ b ∧ 3 ≤ c ∧ a < 2048 ∧ b < 2048 ∧ c < 2048 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) := by
  simp [inRange, Nat.ble_eq, Nat.beq_eq, Bool.eq_false_iff, and_assoc]

def total (a b c : Nat) : Nat :=
  Nat.add (Nat.add (Nat.add 1 (Nat.pow 2 a)) (Nat.pow 2 b)) (Nat.pow 2 c)
theorem sum_eq (a b c : Nat) : total a b c = 1+2^a+2^b+2^c := rfl

def test2160 (a b c : Nat) :=
  let s := total a b c
  !inRange a b c ||
  bad 271 535085064958530634767033622085250785900246216994172156630855133189881184858361783 s ||
  bad 541 5246160297667842085673338188193032416390508273608155720757062082069556840131393298124271525480351623468542758339621216918371345351456499488478928305505546461090491 s ||
  bad 811 5194134282368637342419871999990469038675361422052889158712026674654342728875576156066990851912364051201877093018827841486875065624210039407536534399057382046757508905886341141429361393803741605248652748089588986292689862092296703547672333191923 s ||
  bad 2161 332955785667280145432403486909847486282395061617480960541553905365809308106773548289273373407810592819281661659774762336055287263638735539984329006191973857033646904408138802273907413625563651080308768587102815692862814814739769926427995421513555253059314346298406049113355473239657434696096138606557694121937197973922980733845124887849580541726643145418636747204596067129026443931007429426074335440215542528134087836267302113046066440515460666663185813051201499263895556826662487482492006395289973488523829993020755474611188583523814594653806617187525971193976929831528587534622181255191625127314783028016498223865874145719987660529740704265457352575 s ||
  bad 83 2911111237809585785085595 s ||
  bad 107 50079290986288516948354744811035 s ||
  bad 149 441852139177177952668163358831104772057793267 s ||
  bad 163 4897055654650805677578640992142773019711325193811 s ||
  bad 167 6058870142380879454330449817022811454536025988063 s ||
  bad 173 6959499201072490563778903106400207980707536372360787 s ||
  bad 179 213639904063009026037015904849907732195616726489756219 s ||
  bad 191 26252236807386378396776436556232156846523662924177192831 s ||
  bad 193 12141444129520299540464513365627305638510449038044929807327 s ||
  bad 197 118293807873742757827437296739134280345237452048103702628051 s ||
  bad 199 113609121299519182719251449131805282219309388139817713625015 s ||
  bad 211 1276851644109113882183330310376468972669945505335701621656087155 s ||
  bad 223 2341578194317687999480691957418079046404556494213344638229394998167 s ||
  bad 227 64921184177694085253139702133910157218476815637784532535037175340699 s ||
  bad 229 622496887405363581323637999554697472253602734436003095745513373030971 s ||
  bad 233 11407298157331152343070632129032946256988158338589093115578919345316759 s ||
  bad 239 7065734077645836540429506696338911894775431419613439055992324412120959 s ||
  known s

def test720 (a b c : Nat) :=
  let s := total a b c
  bad 97 152076272278209298711361952607 s ||
  bad 257 189673887108532091883640599555809057228439300247316657175789612993071949523735 s ||
  bad 577 474748658973694026138411130452114725632085280974599609630601646620370205379453795204938022252352132329150415640472733268152774666160769923506288746285575733208674138248387423 s ||
  bad 673 37907320314899357863023150049987256363849873547696165097844726472027773090709173961476707331841862169631861604161375780627076605273260150311547140057266735927453028027682323531321960644144755715726472159 s ||
  lift 720 3 test2160 a b c

def test360 (a b c : Nat) :=
  let s := total a b c
  bad 11 571 s ||
  bad 31 303908791 s ||
  bad 41 1870503675703 s ||
  bad 61 1662926210933060155 s ||
  bad 151 425021430996567349671854096638566139059703607 s ||
  bad 331 1699862450396214707451032248524258986690879262815509236256504669919126981816691668543982116676518515 s ||
  bad 181 2211898081514375631961044640985059119846564062529976891 s ||
  bad 631 1331179176251876593245842410037363360827478585132381958440271836273806707609412638394957639311499079770661342176380119610089767890631782897504561233188968474659210029281487343425561514411831 s ||
  bad 1321 45408109794354342465394915427082118729132682464702906038121020011325643934006239461208984739657931016066192314240615027501838970337806756382646258630204649079717823148370834256488241929127839343514853732572730623967126769174626180533730283267645174397222207143336971981961213230027432937505013335207470383180288969663402060987626804211228507160957161378989746296055257477827002774694135470795104127 s ||
  lift 360 2 test720 a b c

def test72 (a b c : Nat) :=
  let s := total a b c
  !(Nat.ble a b && Nat.ble b c) ||
  bad 17 107287 s ||
  bad 241 3503677951953348316105854456354073289344456812647089274464254465766954879 s ||
  bad 433 21291129190095410600714071351012772155855991784927912779218197902360461665594269956035277204626097521332545348492100200658641566559 s ||
  lift 72 5 test360 a b c

def test36 (a b c : Nat) :=
  let s := total a b c
  bad 19 199411 s ||
  bad 37 96068509339 s ||
  bad 73 9059857384996697084767 s ||
  bad 109 473022961816146413042658758988475 s ||
  lift 36 2 test72 a b c

def test12 (a b c : Nat) :=
  let s := total a b c
  bad 5 19 s ||
  bad 13 5659 s ||
  lift 12 3 test36 a b c

def test6 (a b c : Nat) :=
  let s := total a b c
  bad 3 3 s ||
  bad 7 23 s ||
  lift 6 2 test12 a b c

def row (i j : Nat) : Bool := loop (test6 i j) 6

private theorem six (f : Nat → Bool)
    (a : f 0 = true) (b : f 1 = true) (c : f 2 = true)
    (d : f 3 = true) (e : f 4 = true) (h : f 5 = true) : loop f 6 = true := by
  simp [loop_z, loop_s, a, b, c, d, e, h]

private def row0 : PLift (loop (row 0) 6 = true) := ⟨by
  apply six
  all_goals unfold row; apply six
  all_goals decide +kernel⟩

private def row1 : PLift (loop (row 1) 6 = true) := ⟨by
  apply six
  all_goals unfold row; apply six
  all_goals decide +kernel⟩

private def row2 : PLift (loop (row 2) 6 = true) := ⟨by
  apply six
  all_goals unfold row; apply six
  all_goals decide +kernel⟩

private def row3 : PLift (loop (row 3) 6 = true) := ⟨by
  apply six
  all_goals unfold row; apply six
  all_goals decide +kernel⟩

private def row4 : PLift (loop (row 4) 6 = true) := ⟨by
  apply six
  all_goals unfold row; apply six
  all_goals decide +kernel⟩

private def row5 : PLift (loop (row 5) 6 = true) := ⟨by
  apply six
  all_goals unfold row; apply six
  all_goals decide +kernel⟩

theorem checked (a b c : Nat) : test6 (a%6) (b%6) (c%6) = true := by
  have h : loop (row (a%6)) 6 = true := by
    have lt := Nat.mod_lt a (by decide : 0 < 6)
    interval_cases (a%6)
    · exact row0.down
    · exact row1.down
    · exact row2.down
    · exact row3.down
    · exact row4.down
    · exact row5.down
  exact loop_at (loop_at h (Nat.mod_lt b (by decide : 0 < 6))) (Nat.mod_lt c (by decide))

theorem ordered {a b c x : Nat}
    (hs : x^2 = 1+2^a+2^b+2^c) (hr : inRange a b c)
    (hu : a%72 ≤ b%72 ∧ b%72 ≤ c%72)
    : x=13 ∨ x=15 ∨ x=47 ∨ x=111 := by
  have h6 := checked a b c
  simp only [test6,sum_eq,
    periodic (m:=6) (p:=3) (bits:=3) hs (by decide +kernel),
    periodic (m:=6) (p:=7) (bits:=23) hs (by decide +kernel),
    Bool.false_or] at h6
  have h12 : test12 (a%12) (b%12) (c%12) :=
    lift_at (m:=6) (q:=2) (a:=a) (b:=b) (c:=c) (by decide) h6
  simp only [test12,sum_eq,
    periodic (m:=12) (p:=5) (bits:=19) hs (by decide +kernel),
    periodic (m:=12) (p:=13) (bits:=5659) hs (by decide +kernel),
    Bool.false_or] at h12
  have h36 : test36 (a%36) (b%36) (c%36) :=
    lift_at (m:=12) (q:=3) (a:=a) (b:=b) (c:=c) (by decide) h12
  simp only [test36,sum_eq,
    periodic (m:=36) (p:=19) (bits:=199411) hs (by decide +kernel),
    periodic (m:=36) (p:=37) (bits:=96068509339) hs (by decide +kernel),
    periodic (m:=36) (p:=73) (bits:=9059857384996697084767) hs (by decide +kernel),
    periodic (m:=36) (p:=109) (bits:=473022961816146413042658758988475) hs (by decide +kernel),
    Bool.false_or] at h36
  have h72 : test72 (a%72) (b%72) (c%72) :=
    lift_at (m:=36) (q:=2) (a:=a) (b:=b) (c:=c) (by decide) h36
  simp only [test72,sum_eq,Nat.ble_eq.mpr hu.1,Nat.ble_eq.mpr hu.2,Bool.true_and,Bool.not_true,
    periodic (m:=72) (p:=17) (bits:=107287) hs (by decide +kernel),
    periodic (m:=72) (p:=241) (bits:=3503677951953348316105854456354073289344456812647089274464254465766954879) hs (by decide +kernel),
    periodic (m:=72) (p:=433) (bits:=21291129190095410600714071351012772155855991784927912779218197902360461665594269956035277204626097521332545348492100200658641566559) hs (by decide +kernel),
    Bool.false_or] at h72
  have h360 : test360 (a%360) (b%360) (c%360) :=
    lift_at (m:=72) (q:=5) (a:=a) (b:=b) (c:=c) (by decide) h72
  simp only [test360,sum_eq,
    periodic (m:=360) (p:=11) (bits:=571) hs (by decide +kernel),
    periodic (m:=360) (p:=31) (bits:=303908791) hs (by decide +kernel),
    periodic (m:=360) (p:=41) (bits:=1870503675703) hs (by decide +kernel),
    periodic (m:=360) (p:=61) (bits:=1662926210933060155) hs (by decide +kernel),
    periodic (m:=360) (p:=151) (bits:=425021430996567349671854096638566139059703607) hs (by decide +kernel),
    periodic (m:=360) (p:=331) (bits:=1699862450396214707451032248524258986690879262815509236256504669919126981816691668543982116676518515) hs (by decide +kernel),
    periodic (m:=360) (p:=181) (bits:=2211898081514375631961044640985059119846564062529976891) hs (by decide +kernel),
    periodic (m:=360) (p:=631) (bits:=1331179176251876593245842410037363360827478585132381958440271836273806707609412638394957639311499079770661342176380119610089767890631782897504561233188968474659210029281487343425561514411831) hs (by decide +kernel),
    periodic (m:=360) (p:=1321) (bits:=45408109794354342465394915427082118729132682464702906038121020011325643934006239461208984739657931016066192314240615027501838970337806756382646258630204649079717823148370834256488241929127839343514853732572730623967126769174626180533730283267645174397222207143336971981961213230027432937505013335207470383180288969663402060987626804211228507160957161378989746296055257477827002774694135470795104127) hs (by decide +kernel),
    Bool.false_or] at h360
  have h720 : test720 (a%720) (b%720) (c%720) :=
    lift_at (m:=360) (q:=2) (a:=a) (b:=b) (c:=c) (by decide) h360
  simp only [test720,sum_eq,
    periodic (m:=720) (p:=97) (bits:=152076272278209298711361952607) hs (by decide +kernel),
    periodic (m:=720) (p:=257) (bits:=189673887108532091883640599555809057228439300247316657175789612993071949523735) hs (by decide +kernel),
    periodic (m:=720) (p:=577) (bits:=474748658973694026138411130452114725632085280974599609630601646620370205379453795204938022252352132329150415640472733268152774666160769923506288746285575733208674138248387423) hs (by decide +kernel),
    periodic (m:=720) (p:=673) (bits:=37907320314899357863023150049987256363849873547696165097844726472027773090709173961476707331841862169631861604161375780627076605273260150311547140057266735927453028027682323531321960644144755715726472159) hs (by decide +kernel),
    Bool.false_or] at h720
  have h2160 : test2160 (a%2160) (b%2160) (c%2160) :=
    lift_at (m:=720) (q:=3) (a:=a) (b:=b) (c:=c) (by decide) h720
  have hh := hr
  simp only [range_ok] at hh
  rw [Nat.mod_eq_of_lt (by omega : a < 2160), Nat.mod_eq_of_lt (by omega : b < 2160),
    Nat.mod_eq_of_lt (by omega : c < 2160)] at h2160
  simp only [test2160,sum_eq,hr,Bool.not_true,← hs,
    exact_mask (x:=x) (p:=271) (bits:=535085064958530634767033622085250785900246216994172156630855133189881184858361783) (by decide +kernel),
    exact_mask (x:=x) (p:=541) (bits:=5246160297667842085673338188193032416390508273608155720757062082069556840131393298124271525480351623468542758339621216918371345351456499488478928305505546461090491) (by decide +kernel),
    exact_mask (x:=x) (p:=811) (bits:=5194134282368637342419871999990469038675361422052889158712026674654342728875576156066990851912364051201877093018827841486875065624210039407536534399057382046757508905886341141429361393803741605248652748089588986292689862092296703547672333191923) (by decide +kernel),
    exact_mask (x:=x) (p:=2161) (bits:=332955785667280145432403486909847486282395061617480960541553905365809308106773548289273373407810592819281661659774762336055287263638735539984329006191973857033646904408138802273907413625563651080308768587102815692862814814739769926427995421513555253059314346298406049113355473239657434696096138606557694121937197973922980733845124887849580541726643145418636747204596067129026443931007429426074335440215542528134087836267302113046066440515460666663185813051201499263895556826662487482492006395289973488523829993020755474611188583523814594653806617187525971193976929831528587534622181255191625127314783028016498223865874145719987660529740704265457352575) (by decide +kernel),
    exact_mask (x:=x) (p:=83) (bits:=2911111237809585785085595) (by decide +kernel),
    exact_mask (x:=x) (p:=107) (bits:=50079290986288516948354744811035) (by decide +kernel),
    exact_mask (x:=x) (p:=149) (bits:=441852139177177952668163358831104772057793267) (by decide +kernel),
    exact_mask (x:=x) (p:=163) (bits:=4897055654650805677578640992142773019711325193811) (by decide +kernel),
    exact_mask (x:=x) (p:=167) (bits:=6058870142380879454330449817022811454536025988063) (by decide +kernel),
    exact_mask (x:=x) (p:=173) (bits:=6959499201072490563778903106400207980707536372360787) (by decide +kernel),
    exact_mask (x:=x) (p:=179) (bits:=213639904063009026037015904849907732195616726489756219) (by decide +kernel),
    exact_mask (x:=x) (p:=191) (bits:=26252236807386378396776436556232156846523662924177192831) (by decide +kernel),
    exact_mask (x:=x) (p:=193) (bits:=12141444129520299540464513365627305638510449038044929807327) (by decide +kernel),
    exact_mask (x:=x) (p:=197) (bits:=118293807873742757827437296739134280345237452048103702628051) (by decide +kernel),
    exact_mask (x:=x) (p:=199) (bits:=113609121299519182719251449131805282219309388139817713625015) (by decide +kernel),
    exact_mask (x:=x) (p:=211) (bits:=1276851644109113882183330310376468972669945505335701621656087155) (by decide +kernel),
    exact_mask (x:=x) (p:=223) (bits:=2341578194317687999480691957418079046404556494213344638229394998167) (by decide +kernel),
    exact_mask (x:=x) (p:=227) (bits:=64921184177694085253139702133910157218476815637784532535037175340699) (by decide +kernel),
    exact_mask (x:=x) (p:=229) (bits:=622496887405363581323637999554697472253602734436003095745513373030971) (by decide +kernel),
    exact_mask (x:=x) (p:=233) (bits:=11407298157331152343070632129032946256988158338589093115578919345316759) (by decide +kernel),
    exact_mask (x:=x) (p:=239) (bits:=7065734077645836540429506696338911894775431419613439055992324412120959) (by decide +kernel),
    Bool.false_or] at h2160
  exact known_ok h2160
end SmallCase

open SmallCase in
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 100000 in
theorem smallTop : SmallTop := by
  intro x a b c ha hab hbc hc hs
  have arrange (i j k : Nat) (hh : x^2 = 1+2^i+2^j+2^k)
      (hr : inRange i j k) (ho : i%72 ≤ j%72 ∧ j%72 ≤ k%72) :=
    ordered hh hr ho
  have ho : a%72 ≤ b%72 ∧ b%72 ≤ c%72 ∨ a%72 ≤ c%72 ∧ c%72 ≤ b%72 ∨
      b%72 ≤ a%72 ∧ a%72 ≤ c%72 ∨ b%72 ≤ c%72 ∧ c%72 ≤ a%72 ∨
      c%72 ≤ a%72 ∧ a%72 ≤ b%72 ∨ c%72 ≤ b%72 ∧ b%72 ≤ a%72 := by omega
  rcases ho with h|h|h|h|h|h
  · exact arrange a b c hs (by simp only [range_ok]; omega) h
  · exact arrange a c b (by omega) (by simp only [range_ok]; omega) h
  · exact arrange b a c (by omega) (by simp only [range_ok]; omega) h
  · exact arrange b c a (by omega) (by simp only [range_ok]; omega) h
  · exact arrange c a b (by omega) (by simp only [range_ok]; omega) h
  · exact arrange c b a (by omega) (by simp only [range_ok]; omega) h
end FourInitial
end

theorem result : _root_.FourOnes.Reduction.InitialCases := by
  intro x a b c ha hab hbc hs he
  by_cases hc : c < 2048
  · exact FourInitial.smallTop x a b c ha hab hbc hc hs
  exfalso
  by_cases hh : c%2=0
  · exact FourInitial.evenTop x a b c ha hab hbc (by omega) hh hs
  have h : a = 3 := by omega
  subst a
  exact FourInitial.lowestThree x b c hab hbc (by omega) (by omega) hs

end InitialCases
