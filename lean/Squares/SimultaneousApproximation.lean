import Squares.Reductions
import Squares.Pade

/-!
# Simultaneous approximation and the upper bound

The estimates on the middle exponent and on gaps in the binomial series
rule out a solution with a ≥ 16 and c ≥ 28 · 10²³ when c is odd.
The last argument combines a divisibility bound with a strict size bound.
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in third_party/Apache-2.0.txt.
Authors: Terence Tao

The following three lemmas are excerpted from Mathlib.Analysis.SpecialFunctions.Log.Sum
with imports adjusted for the pinned Mathlib revision. See third_party/NOTICE.md.
-/
section
open Nat hiding log log_pos
open Finset intervalIntegral MeasureTheory

namespace Real

variable {x : ℝ} (N : ℕ)

theorem sum_log_eq_log_factorial : ∑ n ∈ Ioc 0 N, log n = log N.factorial := by
  rw [← prod_Ico_id_eq_factorial, ← log_prod (by intros; simp; grind), prod_natCast]
  rfl

theorem sum_log_le (hx : 1 ≤ x) : ∑ n ∈ Ioc 0 ⌊x⌋₊, log n ≤ x * log x - x + log x + 1 := by
  have aux1 : ⌊x⌋₊ ≤ x := floor_le (by linarith)
  have aux2 : 1 ≤ ⌊x⌋₊ := by simpa
  calc
    _ ≤ (∫ t in (1 : ℕ)..⌊x⌋₊, log t) + log x := by
      rw [← Icc_add_one_left_eq_Ioc, ← sum_Ico_add_eq_sum_Icc (by simpa)]
      gcongr
      exact (strictMonoOn_log.monotoneOn.mono (by grind)).sum_le_integral_Ico aux2
    _ ≤ (∫ t in 1..x, log t) + log x := by
      grw [Nat.cast_one, integral_mono_interval le_rfl (mod_cast aux2) aux1 _ (by simp)]
      exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ hy ↦ (log_nonneg hy.1.le)
    _ = _ := by grind [integral_log, log_one]

theorem le_sum_log (hx : 1 ≤ x) : x * log x - x - log x + 1 ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, log n := by
  have : 1 ≤ ⌊x⌋₊ := by simpa
  calc
    _ ≤ (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log x := by
      have : x - ⌊x⌋₊ ≤ 1 := by linarith [lt_floor_add_one x]
      grw [integral_log, log_one, intervalIntegral.integral_const, smul_eq_mul]
      nlinarith [log_nonneg hx]
    _ ≤ (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
      rify at this
      gcongr
      apply integral_mono_on (floor_le (by linarith)) (by simp) (by simp)
      grind [log_le_log_iff]
    _ = ∫ t in 1..⌊x⌋₊, log t := by
      rw [integral_symm _ ⌊x⌋₊, sub_neg_eq_add, integral_add_adjacent_intervals] <;>
      simp
    _ ≤ _ := by
      rw [← Icc_add_one_left_eq_Ioc, zero_add, ← add_sum_Ioc_eq_sum_Icc this, cast_one,
        log_one, ← Ico_add_one_add_one_eq_Ioc, zero_add, ← sum_Ico_add']
      exact mod_cast ((strictMonoOn_log.mono (by grind)).monotoneOn.integral_le_sum_Ico this)

end Real
end

section
namespace FourOnesAnalytic.Elem
open Real Finset ArithmeticFunction

def W (l : List (ℚ × ℚ)) (a : ℚ) : ℚ :=
  (l.map fun (d,t) => t * ⌊d/a⌋).sum

def balance (l : List (ℚ × ℚ)) : ℚ := (l.map fun (d,t) => d*t).sum
def norm (l : List (ℚ × ℚ)) : ℚ := (l.map fun (_,t) => |t|).sum
def loss (l : List (ℚ × ℚ)) : ℚ := (l.map fun (_,t) => max 0 (-t)).sum

noncomputable def mass (l : List (ℚ × ℚ)) : ℝ :=
  (l.map fun (d,t) => (t:ℝ)*d*Real.log d).sum

def bounded (l : List (ℚ × ℚ)) : Prop :=
  ∀ s ∈ l, (1:ℚ)/201 ≤ s.1 ∧ s.1 ≤ 3/2

noncomputable def T (l : List (ℚ × ℚ)) (N : ℚ) : ℝ :=
  (l.map fun (d,t) => (t:ℝ) * Real.log (Nat.factorial ⌊d*N⌋₊)).sum

theorem log_factorial_sum (n m : ℕ) (h : n ≤ m) :
    Real.log n.factorial = ∑ q ∈ Ioc 0 m, (n/q:ℕ) * Λ q := by
  have inner : ∀ i ∈ Ioc 0 n, Real.log i =
      ∑ q ∈ Ioc 0 m, if q ∣ i then Λ q else 0 := by
    intro i hi
    obtain ⟨hi₀,hi₁⟩ := mem_Ioc.mp hi
    rw [← sum_filter, ← vonMangoldt_sum]
    have he : i.divisors = (Ioc 0 m).filter (· ∣ i) := by
      ext q
      rw [Nat.mem_divisors,mem_filter,mem_Ioc]
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hi₀,
        (Nat.le_of_dvd hi₀ hd.1).trans (hi₁.trans h)⟩,hd.1⟩,
        fun hd => ⟨hd.2,hi₀.ne'⟩⟩
    rw [he]
  rw [← Real.sum_log_eq_log_factorial, sum_congr rfl inner, sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]

private theorem floor_id {d N : ℚ} (hd : 0 < d) (hn : 0 < N) (q : ℕ) :
    (⌊d*N⌋₊ / q : ℕ) = (⌊d/(q/N)⌋:ℤ) := by
  rw [div_div_eq_mul_div, ← Nat.floor_div_natCast, Int.natCast_floor_eq_floor (by positivity)]

theorem T_sum (l : List (ℚ × ℚ)) {N : ℚ} (hn : 0 < N) (hl : bounded l) :
    T l N = ∑ q ∈ Ioc 0 ⌊3/2*N⌋₊, (W l (q/N):ℝ) * Λ q := by
  induction l with
  | nil => simp [T,W]
  | cons s l ih =>
    obtain ⟨d,t⟩ := s
    have hd : (1:ℚ)/201 ≤ d ∧ d ≤ 3/2 := hl (d,t) (by simp)
    have hd' : 0 < d := by linarith
    have hm := Nat.floor_mono (mul_le_mul_of_nonneg_right hd.2 hn.le)
    have hh := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    rw [show T ((d,t)::l) N = t * Real.log (Nat.factorial ⌊d*N⌋₊) + T l N by simp [T],
      log_factorial_sum _ _ hm, hh, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    have he := floor_id hd' hn q
    simp only [W,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,
      ← he, Int.cast_natCast]
    rw [add_mul,mul_assoc]

theorem real_floor (x : ℚ) (hx : 0 ≤ x) : ⌊(x:ℝ)⌋₊ = ⌊x⌋₊ := by
  rw [← Int.natCast_inj, Int.natCast_floor_eq_floor (Rat.cast_nonneg.mpr hx),
    Int.natCast_floor_eq_floor hx, Rat.floor_cast]

theorem log_fact_error {x : ℚ} (hx : 1 ≤ x) :
    |Real.log (Nat.factorial ⌊x⌋₊) - ((x:ℝ)*Real.log x - x)| ≤ Real.log x + 1 := by
  have hp : (1:ℝ) ≤ x := by exact_mod_cast hx
  have h₁ := Real.le_sum_log hp
  have h₂ := Real.sum_log_le hp
  rw [real_floor x (by linarith),Real.sum_log_eq_log_factorial] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem term_error {d N t : ℚ} (hd : 1/201 ≤ d ∧ d ≤ 3/2) (hn : 10^17 ≤ N) :
    ((N:ℝ) * ((t:ℝ)*d*Real.log d) + (d:ℝ)*t * ((N:ℝ)*Real.log N - N))
       - |(t:ℝ)| *(Real.log (3/2*(N:ℝ))+1) ≤
    (t:ℝ)*Real.log (Nat.factorial ⌊d*N⌋₊) := by
  have hp : (0:ℝ) < N := by exact_mod_cast (show (0:ℚ)<N by linarith)
  have hdp : (0:ℝ) < d := by exact_mod_cast (show (0:ℚ)<d by linarith)
  have hdu : (d:ℝ) ≤ 3/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr hd.2
  have h₁ := log_fact_error (show 1 ≤ d*N by nlinarith [hd.1])
  rw [Rat.cast_mul] at h₁
  have h₂ := h₁.trans (add_le_add_left
    (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hdu hp.le)) 1)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (t:ℝ))
  rw [← abs_mul, Real.log_mul hdp.ne' hp.ne'] at h₃
  linarith only [(abs_le.mp h₃).1]

theorem T_bound_aux (l : List (ℚ × ℚ)) {N : ℚ} (hn : 10^17 ≤ N) (hl : bounded l) :
    (N:ℝ)*mass l + (balance l:ℝ)*((N:ℝ)*Real.log N-N)
      - (norm l:ℝ)*(Real.log (3/2*(N:ℝ))+1) ≤ T l N := by
  induction l with
  | nil => simp [T,mass,balance,norm]
  | cons s l ih =>
    obtain ⟨d,t⟩ := s
    have he := term_error (t:=t) (hl (d,t) (by simp)) hn
    have hh := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    simp only [T,mass,balance,norm,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,
      Rat.cast_abs] at hh ⊢
    linarith only [he,hh]

theorem T_bound (l : List (ℚ × ℚ)) {N : ℚ} (hn : 10^17 ≤ N) (hl : bounded l)
    (hb : balance l = 0) (hm : 0.427 ≤ mass l) (hs : norm l ≤ 53) :
    0.427*(N:ℝ) - 53*(Real.log (3/2*(N:ℝ))+1) ≤ T l N := by
  have hp : 10^17 ≤ (N:ℝ) := by exact_mod_cast hn
  have ht := T_bound_aux l hn hl
  rw [hb,Rat.cast_zero,zero_mul,add_zero] at ht
  have hs' : (norm l:ℝ) ≤ 53 := by exact_mod_cast hs
  rw [mul_comm (0.427:ℝ)]
  have hlog := Real.log_nonneg (show 1 ≤ (3/2:ℝ)*N by linarith)
  apply le_trans _ ht
  exact sub_le_sub (mul_le_mul_of_nonneg_left hm (by linarith))
    (mul_le_mul_of_nonneg_right hs' (by linarith))

theorem W_bound_aux (l : List (ℚ × ℚ)) (a : ℚ) :
    W l a ≤ balance l / a + loss l := by
  induction l with
  | nil => simp [W,balance,loss]
  | cons z l ih =>
    obtain ⟨d,t⟩ := z
    have he : t*⌊d/a⌋ ≤ d*t/a + max 0 (-t) := by
      rw [mul_comm d, mul_div_assoc]
      rcases le_total 0 t with h|h
      · exact (mul_le_mul_of_nonneg_left (Int.floor_le (d/a)) h).trans
          (le_add_of_nonneg_right (le_max_left _ _))
      · have hw := mul_le_mul_of_nonpos_left (Int.lt_floor_add_one (d/a)).le h
        linarith only [hw,le_max_right (0:ℚ) (-t)]
    simp only [W,balance,loss,List.map_cons,List.sum_cons,add_div] at ih ⊢
    linarith only [he,ih]

theorem W_le {l : List (ℚ × ℚ)} (hb : balance l = 0) (hs : loss l ≤ 25) (a : ℚ) :
    W l a ≤ 25 := by
  have h := W_bound_aux l a
  rw [hb,zero_div,zero_add] at h
  exact h.trans hs

end FourOnesAnalytic.Elem
end

open FourOnes.Pade (fallingBinom falling_choose)
open FourOnes.Reduction (Large Expansion)
section
namespace FourOnesAnalytic

noncomputable section

def halfChoose (R k : ℕ) : ℚ :=
  (∏ i ∈ Finset.range k, ((R : ℚ) + 1 / 2 - i)) / (k.factorial : ℚ)

private theorem odd_val {m : ℤ} (h : ¬(2 : ℤ) ∣ m) :
    padicValRat 2 (m : ℚ) = 0 := by
  rw [padicValRat.of_int]
  exact congrArg Nat.cast (padicValInt.eq_zero_of_not_dvd (by norm_cast))

private theorem two_val : padicValRat 2 2 = 1 := by
  exact_mod_cast padicValRat.self (p := 2) (by decide)

private theorem factor (R i : ℕ) :
    (R : ℚ) + 1 / 2 - i ≠ 0 ∧
    padicValRat 2 ((R : ℚ) + 1 / 2 - i) = -1 := by
  let m : ℤ := 2 * R + 1 - 2 * i
  have h : ¬(2 : ℤ) ∣ m := by unfold m; omega
  have nz : (m : ℚ) ≠ 0 := by
    exact_mod_cast (show m ≠ 0 from fun hm => h (hm ▸ dvd_zero _))
  have e : (R : ℚ) + 1 / 2 - i = (m : ℚ) / 2 := by
    unfold m
    push_cast
    ring
  rw [e]
  refine ⟨div_ne_zero nz (by norm_num), ?_⟩
  rw [padicValRat.div nz (by norm_num), odd_val h, two_val]
  norm_num

private theorem factors (R k : ℕ) :
    (∏ i ∈ Finset.range k, ((R : ℚ) + 1 / 2 - i)) ≠ 0 ∧
    padicValRat 2 (∏ i ∈ Finset.range k, ((R : ℚ) + 1 / 2 - i)) = -(k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    obtain ⟨h, v⟩ := factor R k
    exact ⟨mul_ne_zero ih.1 h, by rw [padicValRat.mul ih.1 h, ih.2, v]; omega⟩

theorem halfChoose_val (R k : ℕ) :
    halfChoose R k ≠ 0 ∧ padicValRat 2 (halfChoose R k) =
      -2 * (k : ℤ) + (Nat.digits 2 k).sum := by
  obtain ⟨h, v⟩ := factors R k
  have hfac : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have fac := sub_one_mul_padicValNat_factorial (p:=2) k
  have dig := Nat.digit_sum_le 2 k
  unfold halfChoose
  refine ⟨div_ne_zero h hfac, ?_⟩
  rw [padicValRat.div h hfac, v, padicValRat.of_nat]
  norm_num at fac
  omega

theorem digit_cap {k K : ℕ} (hk : k < 2 ^ K) : (Nat.digits 2 k).sum ≤ K := by
  have h := (Nat.digits_length_le_iff (by decide : 1 < 2) k).2 hk
  refine le_trans ?_ h
  simpa using List.sum_le_card_nsmul (Nat.digits 2 k) 1
    (fun _ hx => Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 2) hx))

theorem choose_cap {n m K : ℕ} (_hm : m ≤ n) (hn : n < 2 ^ K) :
    padicValNat 2 (n.choose m) ≤ K := by
  rw [← Nat.factorization_def _ Nat.prime_two]
  exact Nat.factorization_choose_le_log.trans
    (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero K)
      (hn.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ K)))))

def unitTerm (A K J : ℕ) : ℚ :=
  (-1 : ℚ) ^ K * (1 + (2 : ℚ) ^ (A + 2)) ^ J

theorem unitTerm_val (A K J : ℕ) :
    unitTerm A K J ≠ 0 ∧ padicValRat 2 (unitTerm A K J) = 0 := by
  have h1 : (-1 : ℚ) ^ K ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (1 + (2 : ℚ) ^ (A + 2)) ^ J ≠ 0 := by positivity
  have ho : ¬(2 : ℤ) ∣ 1 + 2 ^ (A+2) := by
    rw [pow_succ]
    omega
  have h := odd_val ho
  push_cast at h
  unfold unitTerm
  refine ⟨mul_ne_zero h1 h2, ?_⟩
  rw [padicValRat.mul h1 h2, padicValRat.pow, padicValRat.pow, h]
  simp

def retained (A K J R k n m p q : ℕ) : ℚ :=
  unitTerm A K J * (n.choose m : ℚ) * (p.choose q : ℚ) *
    halfChoose R k * ((2 : ℚ) ^ (A + 2)) ^ k

def orderTerm (A k n m p q : ℕ) : ℕ :=
  A * k + (Nat.digits 2 k).sum + padicValNat 2 (n.choose m) +
    padicValNat 2 (p.choose q)

theorem retained_val (A K J R k n m p q : ℕ) (hm : m ≤ n) (hq : q ≤ p) :
    retained A K J R k n m p q ≠ 0 ∧
    padicValRat 2 (retained A K J R k n m p q) = (orderTerm A k n m p q : ℤ) := by
  have h1 : (n.choose m : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hm
  have h2 : (p.choose q : ℚ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hq
  obtain ⟨hu, vu⟩ := unitTerm_val A K J
  obtain ⟨hc, vc⟩ := halfChoose_val R k
  have h3 := mul_ne_zero hu h1
  have h4 := mul_ne_zero h3 h2
  have h5 := mul_ne_zero h4 hc
  have hz : ((2 : ℚ) ^ (A + 2)) ^ k ≠ 0 := by positivity
  unfold retained orderTerm
  refine ⟨mul_ne_zero h5 hz, ?_⟩
  rw [padicValRat.mul h5 hz, padicValRat.mul h4 hc, padicValRat.mul h3 h2,
     padicValRat.mul hu h1, vu, vc, padicValRat.pow, padicValRat.pow, two_val,
     padicValRat.of_nat, padicValRat.of_nat]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem order_bounds {A k K n m p q : ℕ} (hA : 12 ≤ A) (hK : 1 ≤ K)
    (hk : k < 2 ^ K) (hm : m ≤ n) (hn : n < 2 ^ K) (hq : q ≤ p) (hp : p < 2 ^ K) :
    A * k ≤ orderTerm A k n m p q ∧
    orderTerm A k n m p q + 6 < A * (k + K) := by
  have d := digit_cap hk
  have h := choose_cap hm hn
  have g := choose_cap hq hp
  have hv := Nat.mul_le_mul_right K hA
  unfold orderTerm
  rw [Nat.mul_add]
  omega

private theorem leading {x e : ℚ} (hx : x ≠ 0)
    (h : e = 0 ∨ padicValRat 2 x < padicValRat 2 e) :
    x + e ≠ 0 ∧ padicValRat 2 (x + e) = padicValRat 2 x := by
  rcases h with rfl | hv
  · simpa
  by_cases he : e = 0
  · simpa [he]
  have hz : x + e ≠ 0 := by
    intro heq
    rw [eq_neg_of_add_eq_zero_left heq, padicValRat.neg] at hv
    exact lt_irrefl _ hv
  exact ⟨hz, padicValRat.add_eq_of_lt hz hx he hv⟩

theorem analytic_lower_bound
    {A k K J R n m p q Ω : ℕ} {X P Q : ℤ}
    (hA : 12 ≤ A) (hK : 1 ≤ K)
    (hk : k < 2 ^ K) (hm : m ≤ n) (hn : n < 2 ^ K)
    (hq : q ≤ p) (hp : p < 2 ^ K)
    (hΩ : Odd Ω) (hP : (Ω : ℤ) ∣ P) (hQ : (Ω : ℤ) ∣ Q)
    (err : ℚ) (expanded : ((X * Q - P : ℤ) : ℚ) =
      retained A K J R k n m p q + err)
    (tail : err = 0 ∨ (A * (k + K) : ℕ) ≤ padicValRat 2 err + 6) :
    X * Q - P ≠ 0 ∧
    padicValInt 2 (X * Q - P) = orderTerm A k n m p q ∧
    2 ^ (A * k) * Ω ≤ (X * Q - P).natAbs := by
  obtain ⟨hx, vx⟩ := retained_val A K J R k n m p q hm hq
  obtain ⟨hlo, hhi⟩ := order_bounds hA hK hk hm hn hq hp
  have hh : err = 0 ∨ padicValRat 2 (retained A K J R k n m p q) < padicValRat 2 err := by
    rcases tail with h | h
    · exact Or.inl h
    right
    rw [vx]
    omega
  obtain ⟨hz, hv⟩ := leading hx hh
  rw [← expanded] at hz hv
  have nz : X * Q - P ≠ 0 := by exact_mod_cast hz
  rw [padicValRat.of_int, vx] at hv
  have v : padicValInt 2 (X * Q - P) = orderTerm A k n m p q := by exact_mod_cast hv
  refine ⟨nz, v, Nat.le_of_dvd (Int.natAbs_pos.mpr nz) ?_⟩
  apply ((Nat.coprime_two_left.mpr hΩ).pow_left (A * k)).mul_dvd_of_dvd_of_dvd
  · apply dvd_trans (pow_dvd_pow 2 hlo)
    rw [← v]
    exact pow_padicValNat_dvd
  · have hd := dvd_sub (dvd_mul_of_dvd_right hQ X) hP
    simpa using Int.natAbs_dvd_natAbs.mpr hd

theorem fall_zero {Y L s : ℕ} (hl : L ≤ Y) (hu : Y < L + s) :
    fallingBinom ((Y : ℚ) - L) s = 0 := by
  have h : Y - L ∈ Finset.range s := Finset.mem_range.mpr (by omega)
  unfold fallingBinom
  rw [Finset.prod_eq_zero h (by rw [Nat.cast_sub hl, sub_self]), zero_div]

theorem fall_nat {Y L s : ℕ} (h : L + s ≤ Y) :
    fallingBinom ((Y : ℚ) - L) s = (Nat.choose (Y-L) s : ℚ) := by
  have hf : (s.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  unfold fallingBinom
  apply (div_eq_iff hf).mpr
  rw [mul_comm, ← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  have h' := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ Y - L), Nat.cast_sub (by omega : L ≤ Y)]

theorem fall_neg_one (s : ℕ) : fallingBinom (-1) s = (-1 : ℚ)^s := by
  have hf : (s.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  unfold fallingBinom
  apply (div_eq_iff hf).mpr
  rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
  calc
    _ = ∏ i ∈ Finset.range s, ((-1 : ℚ) * ↑(i+1)) := by
      apply Finset.prod_congr rfl
      intro i _
      push_cast
      ring
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

def gapPoly (L k K L₁ W₁ L₂ W₂ : ℕ) (Y : ℚ) : ℚ :=
  fallingBinom (Y-L) (k-L) * fallingBinom (Y-(k+1 : ℕ)) K *
  fallingBinom (Y-L₁) W₁ * fallingBinom (Y-L₂) W₂

theorem gap_zeros {L k K L₁ W₁ L₂ W₂ i : ℕ}
    (h : (L ≤ i ∧ i ≤ k+K ∧ i ≠ k) ∨
      (L₁ ≤ i ∧ i < L₁+W₁) ∨ (L₂ ≤ i ∧ i < L₂+W₂)) :
    gapPoly L k K L₁ W₁ L₂ W₂ i = 0 := by
  unfold gapPoly
  rcases h with h | h | h
  · by_cases hi : i < k
    · rw [fall_zero h.1 (by omega : i < L + (k-L))]
      simp
    · rw [fall_zero (by omega : k+1 ≤ i) (by omega : i < k+1 + K)]
      simp
  · rw [fall_zero h.1 h.2]
    simp
  · rw [fall_zero h.1 h.2]
    simp

theorem gap_retained {L k K L₁ W₁ L₂ W₂ : ℕ}
    (A J R : ℕ) (hL : L ≤ k) (h₁ : L₁ + W₁ ≤ k) (h₂ : L₂ + W₂ ≤ k) :
    (1 + (2 : ℚ) ^ (A + 2)) ^ J *
      gapPoly L k K L₁ W₁ L₂ W₂ k * halfChoose R k * ((2 : ℚ) ^ (A + 2)) ^ k =
    retained A K J R k (k-L₁) W₁ (k-L₂) W₂ := by
  unfold gapPoly retained unitTerm
  have h : (k : ℚ) - ↑(k+1 : ℕ) = -1 := by push_cast; ring
  rw [fall_nat (by omega : L+(k-L) ≤ k), Nat.choose_self, h, fall_neg_one,
      fall_nat h₁, fall_nat h₂]
  push_cast
  ring

theorem fall_negative {Y L : ℕ} (s : ℕ) (h : Y < L) :
    fallingBinom ((Y : ℚ) - L) s =
      (-1 : ℚ)^s * (Nat.choose (L-Y-1+s) s : ℚ) := by
  have hf : (s.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  unfold fallingBinom
  apply (div_eq_iff hf).mpr
  rw [mul_assoc, mul_comm _ (s.factorial : ℚ), ← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod, ← Finset.prod_range_reflect (fun i => (Y : ℚ) - L - i) s]
  calc
    _ = ∏ i ∈ Finset.range s, (-1 : ℚ) * ↑(L-Y-1+s-i) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega : i ≤ s-1), Nat.cast_sub (by omega : 1 ≤ s),
          Nat.cast_sub (by omega : i ≤ L-Y-1+s), Nat.cast_add,
          Nat.cast_sub (by omega : 1 ≤ L-Y), Nat.cast_sub (by omega : Y ≤ L)]
      push_cast
      ring
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

theorem fall_integral (i L s : ℕ) :
    ∃ z : ℤ, fallingBinom ((i : ℚ) - L) s = (z : ℚ) := by
  by_cases h : i < L
  · refine ⟨(-1 : ℤ)^s * Nat.choose (L-i-1+s) s, ?_⟩
    rw [fall_negative s h]
    push_cast
    rfl
  by_cases h' : L+s ≤ i
  · refine ⟨Nat.choose (i-L) s, ?_⟩
    rw [fall_nat h']
    simp
  exact ⟨0, by rw [fall_zero (by omega : L ≤ i) (by omega : i < L+s), Int.cast_zero]⟩

theorem gap_integral (L k K L₁ W₁ L₂ W₂ i : ℕ) :
    ∃ z : ℤ, gapPoly L k K L₁ W₁ L₂ W₂ i = (z : ℚ) := by
  obtain ⟨x, hx⟩ := fall_integral i L (k-L)
  obtain ⟨y, hy⟩ := fall_integral i (k+1) K
  obtain ⟨u, hu⟩ := fall_integral i L₁ W₁
  obtain ⟨v, hv⟩ := fall_integral i L₂ W₂
  refine ⟨x*y*u*v, ?_⟩
  unfold gapPoly
  rw [hx, hy, hu, hv]
  push_cast
  rfl

def AtLeast (w : ℤ) (y : ℚ) : Prop := y = 0 ∨ w ≤ padicValRat 2 y

theorem AtLeast.mono {w v : ℤ} {y : ℚ} (h : AtLeast w y) (h' : v ≤ w) :
    AtLeast v y := h.imp_right (h'.trans ·)

theorem AtLeast.mul {w v : ℤ} {y z : ℚ} (h : AtLeast w y) (h' : AtLeast v z) :
    AtLeast (w+v) (y*z) := by
  by_cases hy : y = 0
  · exact Or.inl (by simp [hy])
  by_cases hz : z = 0
  · exact Or.inl (by simp [hz])
  right
  rw [padicValRat.mul hy hz]
  exact add_le_add (h.resolve_left hy) (h'.resolve_left hz)

theorem AtLeast.add {w : ℤ} {y z : ℚ} (h : AtLeast w y) (h' : AtLeast w z) :
    AtLeast w (y+z) := by
  rcases h with rfl | hy
  · simpa
  rcases h' with rfl | hz
  · simpa [AtLeast] using (show AtLeast w y from Or.inr hy)
  by_cases he : y+z=0
  · exact Or.inl he
  exact Or.inr ((le_min hy hz).trans (padicValRat.min_le_padicValRat_add he))

theorem AtLeast.sum {α : Type*} {s : Finset α} {w : ℤ} {f : α → ℚ}
    (h : ∀ i ∈ s, AtLeast w (f i)) : AtLeast w (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl Finset.sum_empty
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem weighted_binom (A R i : ℕ) :
    AtLeast (A*i : ℕ) (halfChoose R i * ((2 : ℚ) ^ (A+2)) ^ i) := by
  obtain ⟨h,v⟩ := halfChoose_val R i
  right
  rw [padicValRat.mul h (by positivity), v, padicValRat.pow, padicValRat.pow, two_val]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  nlinarith [Int.natCast_nonneg (Nat.digits 2 i).sum]

def coeffTerm (A B J R L k K L₁ W₁ L₂ W₂ j i : ℕ) : ℚ :=
  (halfChoose 0 j * ((2 : ℚ) ^ (B+2)) ^ j) *
    (halfChoose R i * ((2 : ℚ) ^ (A+2)) ^ i) *
    ((1 + (2 : ℚ) ^ (A+2)) ^ (J-j) * gapPoly L k K L₁ W₁ L₂ W₂ i)

theorem coeffTerm_bound (A B J R L k K L₁ W₁ L₂ W₂ j i : ℕ) :
    AtLeast (B*j+A*i : ℕ) (coeffTerm A B J R L k K L₁ W₁ L₂ W₂ j i) := by
  obtain ⟨z, hz⟩ := gap_integral L k K L₁ W₁ L₂ W₂ i
  have hi : AtLeast 0 ((1 + (2 : ℚ) ^ (A+2)) ^ (J-j) * gapPoly L k K L₁ W₁ L₂ W₂ i) := by
    rw [hz]
    have hv : AtLeast 0 ((((1 + (2 : ℤ) ^ (A+2)) ^ (J-j) * z : ℤ) : ℚ)) :=
      Or.inr (by rw [padicValRat.of_int]; omega)
    push_cast at hv
    exact hv
  unfold coeffTerm
  rw [Nat.cast_add]
  simpa only [add_zero] using ((weighted_binom B 0 j).mul (weighted_binom A R i)).mul hi

theorem coeffTerm_retained {L k K L₁ W₁ L₂ W₂ : ℕ}
    (A B J R : ℕ) (hL : L ≤ k) (h₁ : L₁ + W₁ ≤ k) (h₂ : L₂ + W₂ ≤ k) :
    coeffTerm A B J R L k K L₁ W₁ L₂ W₂ 0 k =
    retained A K J R k (k-L₁) W₁ (k-L₂) W₂ := by
  rw [← gap_retained A J R hL h₁ h₂]
  unfold coeffTerm
  have h : halfChoose 0 0 = 1 := by simp [halfChoose]
  rw [h, Nat.sub_zero, pow_zero]
  ring

theorem omitted_bound {A B J R L k K L₁ W₁ L₂ W₂ : ℕ} {s : Finset (ℕ × ℕ)}
    (cases : ∀ u ∈ s,
      (L ≤ u.2 ∧ u.2 ≤ k+K ∧ u.2 ≠ k) ∨
      (L₁ ≤ u.2 ∧ u.2 < L₁+W₁) ∨ (L₂ ≤ u.2 ∧ u.2 < L₂+W₂) ∨
      (u.1 ≤ 2 ∧ A*(k+K) ≤ (B+2)*u.1 + A*u.2)) :
    AtLeast ((A*(k+K) : ℕ) - 6 : ℤ)
      (∑ u ∈ s, coeffTerm A B J R L k K L₁ W₁ L₂ W₂ u.1 u.2) := by
  apply AtLeast.sum
  intro u hu
  by_cases h : u.1 ≤ 2 ∧ A*(k+K) ≤ (B+2)*u.1 + A*u.2
  · apply (coeffTerm_bound ..).mono
    rw [Nat.add_mul] at h
    omega
  have hg := cases u hu
  have hv := gap_zeros (K := K) (L := L) (k := k) (L₁ := L₁) (W₁ := W₁)
    (L₂ := L₂) (W₂ := W₂) (i := u.2) (by tauto)
  left
  simp [coeffTerm, hv]

theorem lower_bound_from_expansion
    {A B k K J R L L₁ W₁ L₂ W₂ Ω : ℕ} {X P Q : ℤ}
    {s : Finset (ℕ × ℕ)} {r : ℚ}
    (hA : 12 ≤ A) (hK : 1 ≤ K) (hk : k < 2 ^ K)
    (hL : L ≤ k) (h₁ : L₁ + W₁ ≤ k) (h₂ : L₂ + W₂ ≤ k)
    (hΩ : Odd Ω) (hP : (Ω : ℤ) ∣ P) (hQ : (Ω : ℤ) ∣ Q)
    (cases : ∀ u ∈ s,
      (L ≤ u.2 ∧ u.2 ≤ k+K ∧ u.2 ≠ k) ∨
      (L₁ ≤ u.2 ∧ u.2 < L₁+W₁) ∨ (L₂ ≤ u.2 ∧ u.2 < L₂+W₂) ∨
      (u.1 ≤ 2 ∧ A*(k+K) ≤ (B+2)*u.1 + A*u.2))
    (expanded : ((X * Q - P : ℤ) : ℚ) =
      coeffTerm A B J R L k K L₁ W₁ L₂ W₂ 0 k +
      ((∑ u ∈ s, coeffTerm A B J R L k K L₁ W₁ L₂ W₂ u.1 u.2) + r))
    (tail : AtLeast ((A*(k+K) : ℕ) - 6 : ℤ) r) :
    X * Q - P ≠ 0 ∧
    padicValInt 2 (X * Q - P) = orderTerm A k (k-L₁) W₁ (k-L₂) W₂ ∧
    2 ^ (A * k) * Ω ≤ (X * Q - P).natAbs := by
  rw [coeffTerm_retained A B J R hL h₁ h₂] at expanded
  have h := (omitted_bound (R := R) (J := J) cases).add tail
  apply analytic_lower_bound hA hK hk (by omega) (by omega)
    (by omega) (by omega) hΩ hP hQ _ expanded
  exact h.imp_right (by intro; omega)

theorem edges_collinear {k U V p q p' q' : ℤ} (hk : 0 ≤ k) (hU : 24*k^2 < U)
    (hq : |q| ≤ 2*k) (hq' : |q'| ≤ 2*k)
    (he : |p*U + q*V| ≤ 6*k) (he' : |p'*U + q'*V| ≤ 6*k) :
    p*q' - p'*q = 0 := by
  have hu : 0 < U := by nlinarith [sq_nonneg k]
  by_contra h
  have hd : 1 ≤ |p*q' - p'*q| := by
    have := abs_pos.mpr h
    omega
  have e : (p*q'-p'*q)*U = (p*U+q*V)*q' - (p'*U+q'*V)*q := by ring
  have hg : U ≤ 24*k^2 := by
    calc
      U = 1*U := (one_mul U).symm
      _ ≤ |p*q'-p'*q| * U := mul_le_mul_of_nonneg_right hd hu.le
      _ = |(p*q'-p'*q)*U| := by rw [abs_mul, abs_of_pos hu]
      _ = |(p*U+q*V)*q' - (p'*U+q'*V)*q| := by rw [e]
      _ ≤ |(p*U+q*V)*q'| + |(p'*U+q'*V)*q| := abs_sub _ _
      _ = |p*U+q*V| * |q'| + |p'*U+q'*V| * |q| := by rw [abs_mul, abs_mul]
      _ ≤ 6*k*(2*k)+6*k*(2*k) := add_le_add
          (mul_le_mul he hq' (abs_nonneg _) (by omega))
          (mul_le_mul he' hq (abs_nonneg _) (by omega))
      _ = _ := by ring
  exact (not_le.mpr hU) hg

theorem cubic_bound {A k c : ℕ} (h : A ≤ 24*k^2)
    (hf : 2*A*k ≤ c-3 + 2*A) :
    A^3 ≤ 6*(c-3+2*A)^2 := by
  calc
    A^3 = A*A^2 := by ring
    _ ≤ 24*k^2*A^2 := Nat.mul_le_mul_right _ h
    _ = 6*(2*A*k)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _)

theorem parameter_range {A b c : ℕ} (hc : 28*10^23 ≤ c)
    (h : A^3 < 54*c^2) (hb : 13*c < 50*(b+1)) :
    8000000*A < b ∧ c * 1000 < 3848*b ∧ (A ≤ 15 → 10^17*A < b) := by
  have hlow : 25999*c ≤ 100000*b := by omega
  have hbig : 8000000*A < b := by
    by_contra! hsmall
    have hg := Nat.pow_le_pow_left (hlow.trans (Nat.mul_le_mul_left _ hsmall)) 3
    have hu := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < (100000*8000000)^3)
    have hv := Nat.mul_le_mul_right (c^2) hc
    have hn : (100000*8000000)^3 * 54 ≤ 25999^3 * (28*10^23) := by decide
    have impossible : (25999*c)^3 < (25999*c)^3 := by
      calc
        (25999*c)^3 ≤ (100000*(8000000*A))^3 := hg
        _ = (100000*8000000)^3 * A^3 := by ring
        _ < (100000*8000000)^3 * (54*c^2) := hu
        _ = (100000*8000000)^3 * 54 * c^2 := by ring
        _ ≤ 25999^3 * (28*10^23) * c^2 := Nat.mul_le_mul_right _ hn
        _ = 25999^3 * (28*10^23 * c^2) := by ring
        _ ≤ 25999^3 * (c * c^2) := Nat.mul_le_mul_left _ hv
        _ = (25999*c)^3 := by ring
    exact lt_irrefl _ impossible
  exact ⟨hbig, by omega, by intro; omega⟩

theorem truncation_eq {t : ℕ} {x F P : ℤ} (hf : Odd F)
    (h : (2 : ℤ)^(t+1) ∣ F^2-x^2) (hd : (2 : ℤ)^t ∣ F-P)
    (hsmall : P.natAbs + x.natAbs < ((2 : ℤ)^t).natAbs) : P=x ∨ P= -x := by
  rw [sq_sub_sq, mul_comm] at h
  rcases FourOnes.twoRoots (Int.odd_iff.mp hf) h with he | he
  · have hp : (2 : ℤ)^t ∣ P-x := by
      have hh := dvd_sub he hd
      convert hh using 1 <;> first | rfl | omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hp (by omega)
    omega
  · have hp : (2 : ℤ)^t ∣ P+x := by
      have hh := dvd_sub he hd
      convert hh using 1 <;> first | rfl | omega
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hp (by omega)
    omega

end

end FourOnesAnalytic
end

section
namespace FourOnesAnalytic

/-! ## Parameters of the simultaneous approximants -/

structure Window where
  N : ℚ
  t : ℚ
  J : ℕ
  w : ℕ → ℚ
  large : 8000000 ≤ N
  rows : J ≤ 2
  top : t ≤ 3
  last : (J : ℚ) + 1/2 ≤ t
  widths : ∀ j ≤ J, 1/10 ≤ w j ∧ w j < 1/2

namespace Window

variable (r : Window)

def K : ℕ := Nat.clog 2 ⌈4*r.N⌉₊
def U (j : ℕ) : ℕ := ⌊r.N * (r.t-j)⌋₊
def L (j : ℕ) : ℕ := if j ≤ r.J then ⌈r.N * (r.t-j-r.w j)⌉₊ else 0
def W (j : ℕ) : ℕ := if j ≤ r.J then r.U j + 1 - r.L j else 0
def k : ℕ := r.U 0 - r.K

theorem scale_iff (d : ℕ) : r.K ≤ d ↔ 4*r.N ≤ (2:ℚ)^d := by
  rw [K, Nat.clog_le_iff_le_pow (by decide : 1 < 2), Nat.ceil_le]
  push_cast
  rfl

theorem scale_bound : 1 ≤ r.K ∧ (r.K : ℚ) + 2 < r.N/10 := by
  have hl := r.large
  have hk : 12 < r.K := by
    by_contra! h
    have := (r.scale_iff 12).mp h
    norm_num at this
    linarith
  refine ⟨by omega, ?_⟩
  have hp : (2:ℚ)^(r.K-1) < 4*r.N := by
    exact lt_of_not_ge (fun h => (by omega : ¬r.K ≤ r.K-1) ((r.scale_iff _).mpr h))
  have step : ∀ d : ℕ, 12 ≤ d → 40*((d:ℚ)+3) ≤ (2:ℚ)^d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ n _ ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℚ) n]
  have hh := step (r.K-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ r.K), Nat.cast_one] at hh
  linarith

theorem upper_bounds (j : ℕ) (hj : j ≤ r.J) :
    (r.U j : ℚ) ≤ r.N * (r.t-j) ∧ r.N * (r.t-j) < r.U j + (1:ℚ) := by
  have hj' : (j:ℚ) ≤ r.J := by exact_mod_cast hj
  have ht : 0 ≤ r.t-j := by linarith [r.last]
  have hn : 0 ≤ r.N := by linarith [r.large]
  exact ⟨Nat.floor_le (mul_nonneg hn ht), Nat.lt_floor_add_one _⟩

theorem lower_bounds (j : ℕ) (hj : j ≤ r.J) :
    r.N * (r.t-j-r.w j) ≤ (r.L j : ℚ) ∧
    (r.L j : ℚ) < r.N * (r.t-j-r.w j) + 1 := by
  have hj' : (j:ℚ) ≤ r.J := by exact_mod_cast hj
  have ht : 0 ≤ r.t-j-r.w j := by linarith [r.last, (r.widths j hj).2]
  have hn : 0 ≤ r.N := by linarith [r.large]
  rw [L, if_pos hj]
  exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (mul_nonneg hn ht)⟩

theorem room (j : ℕ) (hj : j ≤ r.J) : r.L j + r.K < r.U j := by
  have hn : 0 ≤ r.N := by linarith [r.large]
  have hw := mul_le_mul_of_nonneg_left (r.widths j hj).1 hn
  have h : (r.L j : ℚ) + r.K < r.U j := by
    linarith only [hw, r.scale_bound.2, (r.upper_bounds j hj).2, (r.lower_bounds j hj).2]
  exact_mod_cast h

theorem width_endpoint (j : ℕ) (hj : j ≤ r.J) :
    r.L j + r.W j = r.U j + 1 := by
  rw [W, if_pos hj]
  have := r.room j hj
  omega

theorem width_bounds (j : ℕ) (hj : j ≤ r.J) :
    r.N * r.w j - 1 < (r.W j : ℚ) ∧ (r.W j : ℚ) ≤ r.N * r.w j + 1 := by
  have he : (r.L j : ℚ) + r.W j = r.U j + (1:ℚ) := by
    exact_mod_cast r.width_endpoint j hj
  obtain ⟨h₁, h₂⟩ := r.upper_bounds j hj
  obtain ⟨h₃, h₄⟩ := r.lower_bounds j hj
  constructor <;> linarith

theorem disjoint {i j : ℕ} (hij : i < j) (hj : j ≤ r.J) : r.U j < r.L i := by
  have hi := le_trans hij.le hj
  have hd : (i:ℚ) + 1 ≤ j := by exact_mod_cast hij
  have hdis : r.t - j < r.t - i - r.w i := by linarith [(r.widths i hi).2]
  have hn : 0 < r.N := by linarith [r.large]
  have h := ((r.upper_bounds j hj).1.trans_lt
    (mul_lt_mul_of_pos_left hdis hn)).trans_le (r.lower_bounds i hi).1
  exact_mod_cast h

theorem retained_range :
    r.L 0 < r.k ∧ r.k < r.U 0 ∧ r.k + r.K = r.U 0 := by
  have := r.room 0 (Nat.zero_le _)
  have := r.scale_bound.1
  unfold k
  omega

theorem retained_size : r.k < 2 ^ r.K := by
  have hu := (r.upper_bounds 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero, sub_zero] at hu
  have hN : 0 < r.N := by linarith [r.large]
  have hu' : (r.U 0 : ℚ) < 2 ^ r.K := by
    have ht := mul_le_mul_of_nonneg_left r.top hN.le
    linarith only [hN, ht, hu, (r.scale_iff r.K).mp le_rfl]
  exact r.retained_range.2.1.trans (by exact_mod_cast hu')

theorem below_retained {j : ℕ} (hj : 0 < j) : r.L j + r.W j ≤ r.k := by
  by_cases h : j ≤ r.J
  · rw [r.width_endpoint j h]
    exact le_trans (r.disjoint hj h) r.retained_range.1.le
  · simp [L,W,h]

theorem admissible :
    1 ≤ r.K ∧ r.k < 2 ^ r.K ∧ r.L 0 ≤ r.k ∧
    r.L 1 + r.W 1 ≤ r.k ∧ r.L 2 + r.W 2 ≤ r.k :=
  ⟨r.scale_bound.1, r.retained_size, r.retained_range.1.le,
    r.below_retained (by decide), r.below_retained (by decide)⟩

theorem weight {A B i j : ℕ} (hN : (A:ℚ)*r.N = (B:ℚ)+2)
    (hj : j ≤ r.J) (hi : r.U j < i) :
    A * (r.k+r.K) ≤ (B+2)*j + A*i := by
  rw [r.retained_range.2.2]
  have hu := (r.upper_bounds 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero, sub_zero] at hu
  have h : (r.U j:ℚ) + 1 ≤ i := by exact_mod_cast hi
  have h' := (r.upper_bounds j hj).2.trans_le h
  have ha : (0:ℚ) ≤ A := Nat.cast_nonneg A
  have h₀ := mul_le_mul_of_nonneg_left hu ha
  have h₁ := mul_le_mul_of_nonneg_left h'.le ha
  have h₂ := congrArg (fun x : ℚ => x*j) hN
  have result : (A:ℚ)*r.U 0 ≤ ((B:ℚ)+2)*j+(A:ℚ)*i := by
    linarith only [h₀,h₁,h₂]
  exact_mod_cast result

theorem cases {A B : ℕ} (hN : (A:ℚ)*r.N = (B:ℚ)+2)
    {s : Finset (ℕ × ℕ)}
    (hs : ∀ u ∈ s, u.1 ≤ r.J ∧ r.L u.1 ≤ u.2 ∧ u ≠ (0,r.k)) :
    ∀ u ∈ s,
      (r.L 0 ≤ u.2 ∧ u.2 ≤ r.k+r.K ∧ u.2 ≠ r.k) ∨
      (r.L 1 ≤ u.2 ∧ u.2 < r.L 1 + r.W 1) ∨
      (r.L 2 ≤ u.2 ∧ u.2 < r.L 2 + r.W 2) ∨
      (u.1 ≤ 2 ∧ A*(r.k+r.K) ≤ (B+2)*u.1 + A*u.2) := by
  rintro ⟨j,i⟩ hu
  obtain ⟨hj,hl,hne⟩ := hs (j,i) hu
  dsimp only at hj hl ⊢
  by_cases hi : r.U j < i
  · exact Or.inr (Or.inr (Or.inr ⟨hj.trans r.rows, r.weight hN hj hi⟩))
  have he := r.width_endpoint j hj
  have hc := hj.trans r.rows
  have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases hj' with rfl | rfl | rfl
  · left
    exact ⟨hl, by rw [r.retained_range.2.2]; omega, fun h => hne (by rw [h])⟩
  · right; left
    exact ⟨hl, by omega⟩
  · right; right; left
    exact ⟨hl, by omega⟩

def width (j : ℕ) : ℚ := if j ≤ r.J then r.w j else 0
def total : ℚ := r.width 0 + r.width 1 + r.width 2
def R : ℕ := r.W 0 + r.W 1 + r.W 2 - 1

theorem padded_width_bounds (j : ℕ) :
    r.N * r.width j - 1 < (r.W j : ℚ) ∧ (r.W j : ℚ) ≤ r.N * r.width j + 1 := by
  by_cases h : j ≤ r.J
  · rw [width, if_pos h]
    exact r.width_bounds j h
  · simp [width, W, h]

theorem degree_formula :
    (r.k - r.L 0) + r.K + r.W 1 + r.W 2 = r.R := by
  have h := r.width_endpoint 0 (Nat.zero_le _)
  obtain ⟨h₁,h₂,h₃⟩ := r.retained_range
  unfold R
  omega

theorem degree_bounds :
    r.N*r.total - 4 < (r.R : ℚ) ∧ (r.R : ℚ) ≤ r.N*r.total + 2 := by
  have hn : r.R + 1 = r.W 0 + r.W 1 + r.W 2 := by
    have hw := r.width_endpoint 0 (Nat.zero_le _)
    have hk := r.room 0 (Nat.zero_le _)
    unfold R
    omega
  have he : (r.R : ℚ) + 1 = (r.W 0:ℚ) + r.W 1 + r.W 2 := by exact_mod_cast hn
  obtain ⟨a,b⟩ := r.padded_width_bounds 0
  obtain ⟨c,d⟩ := r.padded_width_bounds 1
  obtain ⟨e,f⟩ := r.padded_width_bounds 2
  unfold total
  constructor <;> linarith

theorem degree_lt (h : r.total ≤ 9/10) : (r.R : ℚ) < r.N := by
  have hn : 0 ≤ r.N := by linarith [r.large]
  linarith [r.large, r.degree_bounds.2, mul_le_mul_of_nonneg_left h hn]

theorem retained_weight {A B : ℕ} (ha : 0 < A) (hN : (A:ℚ)*r.N = (B:ℚ)+2) :
    r.t * ((B:ℚ)+2) - (A:ℚ)*(r.K+1:ℚ) < (A:ℚ)*r.k ∧
    (A:ℚ)*r.k ≤ r.t * ((B:ℚ)+2) - (A:ℚ)*r.K := by
  obtain ⟨h₁,h₂⟩ := r.upper_bounds 0 (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero, ← r.retained_range.2.2, Nat.cast_add] at h₁ h₂
  have hp : (0:ℚ) < A := by exact_mod_cast ha
  rw [← hN]
  constructor
  · linarith only [mul_lt_mul_of_pos_left h₂ hp]
  · linarith only [mul_le_mul_of_nonneg_left h₁ hp.le]

theorem overhead :
    5000*((r.K:ℚ)+10)^2 < r.N ∧ 200000*((r.K:ℚ)+10) < r.N := by
  have hl := r.large
  by_cases h : r.K ≤ 25
  · have hk : (r.K:ℚ) ≤ 25 := by exact_mod_cast h
    have h' : ((r.K:ℚ)+10)^2 ≤ 35^2 := by
      nlinarith [Nat.cast_nonneg (α := ℚ) r.K]
    constructor <;> linarith
  have hp : (2:ℚ)^(r.K-1) < 4*r.N :=
    lt_of_not_ge (fun h' => (by omega : ¬r.K ≤ r.K-1) ((r.scale_iff _).mpr h'))
  have step : ∀ d : ℕ, 25 ≤ d →
      20000*((d:ℚ)+11)^2 ≤ (2:ℚ)^d ∧ 800000*((d:ℚ)+11) ≤ (2:ℚ)^d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ n _ ih =>
      rw [pow_succ (2:ℚ) n, Nat.cast_succ]
      obtain ⟨ha,hb⟩ := ih
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℚ) n]
  have hh := step (r.K-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ r.K), Nat.cast_one] at hh
  obtain ⟨hh₁,hh₂⟩ := hh
  constructor <;> linarith

theorem strict_margin {a a₀ : ℚ} (ha : 0 ≤ a) (hlo : a₀ ≤ a) (h₀ : a₀ ≤ 18) :
    r.N*(-0.0083 - 0.1*(a-a₀) + a/131072) +
      ((r.K:ℚ)+3)^2 + 2*a + 2*r.K + 5 + (a-2)*((r.K:ℚ)+1)
      < -0.0078*r.N := by
  obtain ⟨hs, hl⟩ := r.overhead
  have hn : 0 < r.N := by linarith [r.large]
  have k0 := Nat.cast_nonneg (α := ℚ) r.K
  have hstep : -0.0083 - 0.1*(a-a₀) + a/131072 + 0.0002 + 0.000005*a < -0.0078 := by
    linarith
  have hmain := mul_lt_mul_of_pos_left hstep hn
  have hextra := mul_le_mul_of_nonneg_left hl.le ha
  linarith only [hs, hmain, hextra, ha, k0]

def omitted (M : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (r.J+1)) ×ˢ (Finset.range (M 0 + M 1 + M 2))).filter
    (fun u => r.L u.1 ≤ u.2 ∧ u.2 < M u.1 ∧ u ≠ (0,r.k))

theorem mem_omitted {u : ℕ × ℕ} {M : ℕ → ℕ} :
    u ∈ r.omitted M ↔ u.1 ≤ r.J ∧ r.L u.1 ≤ u.2 ∧ u.2 < M u.1 ∧ u ≠ (0,r.k) := by
  simp only [omitted, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => ⟨by omega, h.2⟩
  · rintro ⟨hj,hlo,hhi,hk⟩
    refine ⟨⟨by omega, ?_⟩, hlo, hhi, hk⟩
    have := hj.trans r.rows
    have h : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by omega
    rcases h with h | h | h <;> rw [h] at hhi <;> omega

theorem omitted_cases {A B : ℕ} (hN : (A:ℚ)*r.N = (B:ℚ)+2) (M : ℕ → ℕ) :
    ∀ u ∈ r.omitted M,
      (r.L 0 ≤ u.2 ∧ u.2 ≤ r.k+r.K ∧ u.2 ≠ r.k) ∨
      (r.L 1 ≤ u.2 ∧ u.2 < r.L 1 + r.W 1) ∨
      (r.L 2 ≤ u.2 ∧ u.2 < r.L 2 + r.W 2) ∨
      (u.1 ≤ 2 ∧ A*(r.k+r.K) ≤ (B+2)*u.1 + A*u.2) := by
  apply r.cases hN
  intro u hu
  obtain ⟨hu,h₁,_,h₂⟩ := r.mem_omitted.mp hu
  exact ⟨hu,h₁,h₂⟩

def indices (M : ℕ → ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (r.J+1)) ×ˢ (Finset.range (M 0 + M 1 + M 2))).filter
    (fun u => u.2 < M u.1)

theorem mem_indices {u : ℕ × ℕ} {M : ℕ → ℕ} :
    u ∈ r.indices M ↔ u.1 ≤ r.J ∧ u.2 < M u.1 := by
  simp only [indices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => ⟨by omega, h.2⟩
  · rintro ⟨hj,hhi⟩
    refine ⟨⟨by omega, ?_⟩, hhi⟩
    have := hj.trans r.rows
    have h : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 := by omega
    rcases h with h | h | h <;> rw [h] at hhi <;> omega

theorem split_sum {M : ℕ → ℕ} (hM : ∀ j ≤ r.J, r.L j ≤ M j) (hk : r.k < M 0)
    (f : ℕ × ℕ → ℚ) :
    (∑ u ∈ r.indices M, f u) =
      (∑ u ∈ r.indices r.L, f u) + (f (0,r.k) + ∑ u ∈ r.omitted M, f u) := by
  let p : ℕ × ℕ → Prop := fun u => u.2 < r.L u.1
  let _ : DecidablePred p := fun u => inferInstanceAs (Decidable (u.2 < r.L u.1))
  have hlow : (r.indices M).filter p = r.indices r.L := by
    ext u
    rw [Finset.mem_filter, r.mem_indices, r.mem_indices]
    change ((_ ∧ _) ∧ u.2 < r.L u.1) ↔ _
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans_le (hM _ h.1)⟩, h.2⟩⟩
  let t := (r.indices M).filter (fun x => ¬ p x)
  have high (u : ℕ × ℕ) : u ∈ t ↔ u.1 ≤ r.J ∧ u.2 < M u.1 ∧ r.L u.1 ≤ u.2 := by
    simp [t,p,r.mem_indices,and_assoc]
  have hmem : (0,r.k) ∈ t :=
    (high _).mpr ⟨Nat.zero_le _,hk,r.retained_range.1.le⟩
  have hrest : t.erase (0,r.k) = r.omitted M := by
    ext u
    rw [Finset.mem_erase, high, r.mem_omitted]
    tauto
  have hsplit := Finset.sum_filter_add_sum_filter_not (r.indices M) p f
  rw [hlow] at hsplit
  rw [← hsplit]
  apply congrArg ((∑ u ∈ r.indices r.L, f u) + ·)
  rw [← hrest]
  exact (Finset.add_sum_erase _ f hmem).symm

theorem outer_tail {A B j : ℕ} (hN : (A:ℚ)*r.N = (B:ℚ)+2)
    (ht : r.t ≤ (r.J:ℚ)+1) (hj : r.J < j) :
    A * (r.k+r.K) ≤ B*j + 6 := by
  have hu := (r.upper_bounds 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero, sub_zero, ← r.retained_range.2.2, Nat.cast_add] at hu
  have hn : 0 ≤ r.N := by linarith [r.large]
  have ha : 0 ≤ (A:ℚ) := Nat.cast_nonneg _
  have hbound := mul_le_mul_of_nonneg_left
    (hu.trans (mul_le_mul_of_nonneg_left ht hn)) ha
  rw [← mul_assoc, hN] at hbound
  have hJ : (r.J:ℚ) ≤ 2 := by exact_mod_cast r.rows
  have hb : (B:ℚ) * (r.J+1:ℚ) ≤ (B:ℚ)*j := by exact_mod_cast Nat.mul_le_mul_left B hj
  have h : (A:ℚ)*((r.k:ℚ)+r.K) ≤ (B:ℚ)*j + 6 := by linarith only [hbound,hJ,hb]
  exact_mod_cast h

def rowData : Fin 6 → ℚ × ℕ × ℕ × ℕ × ℕ
  | 0 => (3, 2, 305, 227, 225)
  | 1 => (2, 1, 212, 130, 0)
  | 2 => (3/2, 1, 180, 105, 0)
  | 3 => (1, 0, 120, 0, 0)
  | 4 => (3, 2, 332, 236, 280)
  | 5 => (2, 1, 219, 125, 0)

def rowWidth (i : Fin 6) (j : ℕ) : ℚ :=
  let v := (rowData i).2.2
  ((if j = 0 then v.1 else if j = 1 then v.2.1 else v.2.2 : ℕ) : ℚ) / 1000

private theorem rowData_valid : ∀ i : Fin 6,
    (rowData i).2.1 ≤ 2 ∧ (rowData i).1 ≤ 3 ∧
    ((rowData i).2.1 : ℚ) + 1/2 ≤ (rowData i).1 ∧
    (∀ j : Fin 3, j.val ≤ (rowData i).2.1 →
          1/10 ≤ rowWidth i j.val ∧ rowWidth i j.val < 1/2) ∧
    (if 0 ≤ (rowData i).2.1 then rowWidth i 0 else 0) +
    (if 1 ≤ (rowData i).2.1 then rowWidth i 1 else 0) +
    (if 2 ≤ (rowData i).2.1 then rowWidth i 2 else 0) ≤ 9/10 := by
  intro i
  fin_cases i <;> norm_num [rowData, rowWidth]
  all_goals
    intro j
    fin_cases j <;> norm_num [rowData, rowWidth]

def ofRow (i : Fin 6) (N : ℚ) (hn : 8000000 ≤ N) : Window where
  N := N
  t := (rowData i).1
  J := (rowData i).2.1
  w := rowWidth i
  large := hn
  rows := (rowData_valid i).1
  top := (rowData_valid i).2.1
  last := (rowData_valid i).2.2.1
  widths := fun j hj =>
    (rowData_valid i).2.2.2.1 ⟨j, Nat.lt_succ_of_le (hj.trans (rowData_valid i).1)⟩ hj

theorem ofRow_outer (i : Fin 6) (N : ℚ) (hn : 8000000 ≤ N) :
    (ofRow i N hn).t ≤ ((ofRow i N hn).J:ℚ)+1 := by
  fin_cases i <;> norm_num [ofRow,rowData]

theorem ofRow_degree_lt (i : Fin 6) (N : ℚ) (hn : 8000000 ≤ N) :
    ((ofRow i N hn).R : ℚ) < N :=
  (ofRow i N hn).degree_lt (rowData_valid i).2.2.2.2

end Window
end FourOnesAnalytic
end

section
namespace FourOnesAnalytic
namespace Window

def term (r : Window) (A B : ℕ) (u : ℕ × ℕ) :=
  coeffTerm A B r.J r.R (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) u.1 u.2

def pValue (r : Window) (A B : ℕ) : ℚ := ∑ u ∈ r.indices r.L, r.term A B u

def C (r : Window) (i : ℕ) : ℚ :=
  halfChoose r.R i * gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) i

def qValue (r : Window) (A : ℕ) : ℚ :=
  (1 + (2:ℚ)^(A+2)) ^ r.J *
  ∑ i ∈ Finset.range (r.R+1), ((2:ℚ)^(A+2))^i *
    ∑ k ∈ Finset.range (i+1), r.C k * fallingBinom (-1/2) (i-k)

def error (r : Window) (A B : ℕ) (X Q : ℤ) : ℚ :=
  ((X * Q : ℤ) : ℚ) - ∑ u ∈ r.indices (fun j => r.U j + 1), r.term A B u

theorem lower (r : Window) {A B Ω : ℕ} {X P Q : ℤ}
    (hN : (A:ℚ)*r.N = (B:ℚ)+2) (hA : 12 ≤ A) (he : (P:ℚ) = r.pValue A B)
    (ho : Odd Ω) (hp : (Ω:ℤ) ∣ P) (hq : (Ω:ℤ) ∣ Q)
    (ht : AtLeast ((A*(r.k+r.K) : ℕ) - 6 : ℤ) (r.error A B X Q)) :
    2^(A*r.k) * Ω ≤ (X*Q-P).natAbs := by
  obtain ⟨hK,hk,hL,h₁,h₂⟩ := r.admissible
  refine (lower_bound_from_expansion (R:=r.R) (J:=r.J) (X:=X)
    hA hK hk hL h₁ h₂ ho hp hq (r.omitted_cases hN (fun j => r.U j + 1)) ?_ ht).2.2
  have hM : ∀ j ≤ r.J, r.L j ≤ r.U j + 1 := by
    intro j hj
    have := r.room j hj
    omega
  unfold error
  rw [r.split_sum (M:=fun j => r.U j+1) hM (Nat.lt_succ_of_lt r.retained_range.2.1),
    Int.cast_sub, he]
  unfold pValue term
  simp only
  ring

end Window

def Row (A B c : ℕ) (i : Fin 6) : Prop :=
  (i=0 ∧ 16≤A ∧ 3*(B+2)≤c ∧ 1000*c ≤ 3848*(B+2)) ∨
  (i=1 ∧ 14≤A ∧ 2*(B+2)≤c ∧ c≤3*(B+2)) ∨
  (i=2 ∧ 12≤A ∧ 3*(B+2)≤2*c ∧ c≤2*(B+2)) ∨
  (i=3 ∧ 12≤A ∧ B+2≤c ∧ 2*c≤3*(B+2)) ∨
  (i=4 ∧ 12≤A ∧ 3*(B+2)≤c ∧ 1000*c≤3848*(B+2) ∧ 10^17*A≤B+2) ∨
  (i=5 ∧ 12≤A ∧ 2*(B+2)≤c ∧ c≤3*(B+2) ∧ 10^17*A≤B+2)

def gain (i : Fin 6) : ℕ := if i=4 then 880 else if i=5 then 230 else 0

structure Setup (A B c : ℕ) where
  index : Fin 6
  chosen : Row A B c index
  big : 8000000 ≤ ((B:ℚ)+2)/A

def Setup.r {A B c : ℕ} (s : Setup A B c) : Window := Window.ofRow s.index _ s.big

def Values {A B c : ℕ} (s : Setup A B c) (P Q : ℤ) : Prop :=
  (P:ℚ) = s.r.pValue A B ∧ (Q:ℚ) = s.r.qValue A

def Growth {A B c : ℕ} (s : Setup A B c) (Ω : ℕ) : Prop :=
  2 ^ (gain s.index * (B+2)) ≤ Ω ^ (1000*A)

def SeriesInput : Prop :=
  ∀ A B c x : ℕ, 12≤A → A<B → B+2<c → x^2=1+2^(A+2)+2^(B+2)+2^c →
  ∀ (s : Setup A B c) (P Q : ℤ), Values s P Q →
  ∃ X : ℤ, (X=x ∨ X= -(x:ℤ)) ∧
    AtLeast ((A*(s.r.k+s.r.K) : ℕ) - 6 : ℤ) (s.r.error A B X Q)

def SizeInput : Prop :=
  ∀ A B c x : ℕ, 12≤A → A<B → B+2<c → x^2<2^(c+1) →
  ∀ (s : Setup A B c) (P Q : ℤ) (Ω : ℕ), Values s P Q → Growth s Ω →
    x * Q.natAbs + P.natAbs < 2^(A*s.r.k)*Ω

end FourOnesAnalytic
end

section
namespace FourOnesAnalytic

open FourOnes.Pade

theorem halfChoose_integral (r i : ℕ) :
    ∃ z : ℤ, (z:ℚ) = halfChoose r i * 4^i :=
  falling_plus_integral r i

theorem binomInv_integral (i : ℕ) :
    ∃ z : ℤ, (z:ℚ) = fallingBinom (-1/2) i * 4^i := by
  simpa only [Nat.cast_zero, zero_sub, neg_div] using falling_minus_integral 0 i

theorem weighted_integral (A r i : ℕ) :
    ∃ z : ℤ, (z:ℚ) = halfChoose r i * ((2:ℚ)^(A+2))^i :=
  falling_scale_integral (by omega) (halfChoose_integral r i)

def IntegralMultiple (d : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, (z:ℚ) = q ∧ (d:ℤ) ∣ z

namespace IntegralMultiple

variable {d i : ℕ} {q : ℚ}

theorem mul (h : IntegralMultiple d q) {v : ℚ} (hv : ∃ w : ℤ, (w:ℚ) = v) :
    IntegralMultiple d (q*v) := by
  obtain ⟨z, hz, hd⟩ := h
  obtain ⟨w, hw⟩ := hv
  exact ⟨z*w, by rw [Int.cast_mul, hz, hw], dvd_mul_of_dvd_left hd _⟩

theorem scale (h : IntegralMultiple d (q * 4^i)) (A : ℕ) :
    IntegralMultiple d (q*((2:ℚ)^(A+2))^i) := by
  rw [pow_add, mul_comm ((2:ℚ)^A), mul_pow, ← mul_assoc,
    show (2:ℚ)^2=4 by norm_num]
  exact h.mul ⟨((2:ℤ)^A)^i, by push_cast; rfl⟩

theorem sum {α : Type*} {s : Finset α} {f : α → ℚ}
    (h : ∀ i ∈ s, IntegralMultiple d (f i)) :
    IntegralMultiple d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, dvd_zero _⟩
  | @insert i s hi ih =>
    obtain ⟨z, hz, hd⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨w, hw, he⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨z+w, by rw [Int.cast_add, hz, hw, Finset.sum_insert hi], dvd_add hd he⟩

end IntegralMultiple

namespace Window

variable (r : Window)

theorem C_integral (i : ℕ) : ∃ z : ℤ, (z:ℚ) = r.C i * 4^i := by
  obtain ⟨z,hz⟩ := halfChoose_integral r.R i
  obtain ⟨w,hw⟩ := gap_integral (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) i
  refine ⟨z*w, ?_⟩
  unfold C
  rw [Int.cast_mul, hz, hw, mul_right_comm]

def CommonDivisor (d : ℕ) : Prop := ∀ i : ℕ, IntegralMultiple d (r.C i * 4^i)

theorem one_common : r.CommonDivisor 1 := by
  intro i
  obtain ⟨z,hz⟩ := r.C_integral i
  exact ⟨z,hz,by simp⟩

variable {r} {d : ℕ}

theorem CommonDivisor.term (h : r.CommonDivisor d) (A B : ℕ) (u : ℕ × ℕ) :
    IntegralMultiple d (r.term A B u) := by
  have h₁ := ((h u.2).scale A).mul (weighted_integral B 0 u.1)
  have h₂ := h₁.mul (v := (1 + (2:ℚ)^(A+2))^(r.J-u.1))
    ⟨(1+(2:ℤ)^(A+2))^(r.J-u.1), by push_cast; rfl⟩
  convert h₂ using 1
  unfold Window.term coeffTerm C
  ring

theorem CommonDivisor.pValue (h : r.CommonDivisor d) (A B : ℕ) :
    IntegralMultiple d (r.pValue A B) :=
  IntegralMultiple.sum fun u _ => h.term A B u

theorem CommonDivisor.convolution (h : r.CommonDivisor d) (i : ℕ) :
    IntegralMultiple d ((∑ k ∈ Finset.range (i+1), r.C k * fallingBinom (-1/2) (i-k)) * 4^i) := by
  rw [Finset.sum_mul]
  apply IntegralMultiple.sum
  intro k hk
  have hki : k ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hw := (h k).mul (binomInv_integral (i-k))
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hki] at hw
  exact hw

theorem CommonDivisor.qValue (h : r.CommonDivisor d) (A : ℕ) :
    IntegralMultiple d (r.qValue A) := by
  unfold Window.qValue
  rw [mul_comm]
  refine IntegralMultiple.mul ?_ ⟨(1+(2:ℤ)^(A+2))^r.J, by push_cast; rfl⟩
  apply IntegralMultiple.sum
  intro i _
  rw [mul_comm]
  exact (h.convolution i).scale A

end Window

variable {A B c d : ℕ}

theorem Setup.values_of_common (s : Setup A B c) (h : s.r.CommonDivisor d) :
    ∃ P Q : ℤ, Values s P Q ∧ (d:ℤ) ∣ P ∧ (d:ℤ) ∣ Q := by
  obtain ⟨P,hp,hd⟩ := h.pValue A B
  obtain ⟨Q,hq,he⟩ := h.qValue A
  exact ⟨P,Q,⟨hp,hq⟩,hd,he⟩

theorem Setup.values_exist (s : Setup A B c) : ∃ P Q : ℤ, Values s P Q := by
  obtain ⟨P,Q,h,_⟩ := s.values_of_common s.r.one_common
  exact ⟨P,Q,h⟩

theorem Setup.values_zero_gain (s : Setup A B c) (hg : gain s.index = 0) :
    ∃ (P Q : ℤ) (Ω : ℕ), Values s P Q ∧ Odd Ω ∧ (Ω:ℤ) ∣ P ∧ (Ω:ℤ) ∣ Q ∧ Growth s Ω := by
  obtain ⟨P,Q,h⟩ := s.values_exist
  exact ⟨P,Q,1,h,odd_one,by simp,by simp,by simp [Growth,hg]⟩

end FourOnesAnalytic
end

section
namespace FourOnesAnalytic
namespace LowDigit

open FourOnes.Pade

variable {p n : ℕ} {u : ℚ} {d : ℤ}

def Scaled (d : ℤ) (u : ℚ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ, (z:ℚ) = fallingBinom u n * (d:ℚ)^n

theorem Scaled.pred (h : Scaled d u) : Scaled d (u-1) := by
  intro n
  induction n with
  | zero => exact ⟨1, by simp [fallingBinom]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := h (n+1)
    obtain ⟨w,hw⟩ := ih
    have he := falling_pascal_half (u-1) n
    rw [sub_add_cancel] at he
    refine ⟨z-w*d, ?_⟩
    rw [Int.cast_sub, Int.cast_mul, hz, hw, he, pow_succ]
    ring

theorem Scaled.shift (h : Scaled d u) (k : ℕ) : Scaled d (u-k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [Nat.cast_succ, ← sub_sub]; exact ih.pred

private theorem cancel_nat {z : ℤ} (hp : p.Prime) (hn : ¬ p ∣ n)
    (h : (p:ℤ) ∣ n*z) : (p:ℤ) ∣ z := by
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at h
  exact Int.natCast_dvd.mpr ((hp.dvd_mul.mp h).resolve_left hn)

private theorem unit_choose (hp : p.Prime) (n : ℕ) : ¬ p ∣ n.choose (n%p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : n.choose (n%p) ≡ 1 [MOD p] := by
    simpa [Nat.mod_mod, Nat.div_eq_of_lt (Nat.mod_lt n hp.pos)] using
      (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=n) (k:=n%p) (p:=p))
  exact fun hd => hp.not_dvd_one ((h.dvd_iff dvd_rfl).mp hd)

private theorem factorial_product {v z : ℤ} (hu : (d:ℚ)*u = (v:ℚ))
    (hz : (z:ℚ) = fallingBinom u n * (d:ℚ)^n) :
    (n.factorial : ℤ)*z = ∏ j ∈ Finset.range n, (v - d*j) := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_mul, Int.cast_natCast, hz, Int.cast_prod]
  unfold fallingBinom
  have hn : (n.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [← mul_assoc, mul_div_cancel₀ _ hn, mul_comm]
  calc
    _ = (∏ _j ∈ Finset.range n, (d:ℚ)) * (∏ j ∈ Finset.range n, (u-j)) := by
      rw [Finset.prod_const, Finset.card_range]
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [mul_sub, hu, Int.cast_sub, Int.cast_mul, Int.cast_natCast]

theorem Scaled.dvd {v : ℤ} (h : Scaled d u) (hp : p.Prime)
    (hu : (d:ℚ)*u = (v:ℚ)) {j : ℕ} (hj : j < n%p)
    (hv : (p:ℤ) ∣ v - d*j) :
    IntegralMultiple p (fallingBinom u n * (d:ℚ)^n) := by
  let t := n%p
  have ht : t ≤ n := Nat.mod_le n p
  obtain ⟨x,hx⟩ := h t
  have hd : (p:ℤ) ∣ x := by
    refine cancel_nat (n:=t.factorial) hp ?_ ?_
    · rw [hp.dvd_factorial]
      exact not_le.mpr (Nat.mod_lt n hp.pos)
    · rw [factorial_product hu hx]
      exact hv.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj))
  obtain ⟨w,hw⟩ := h.shift t (n-t)
  obtain ⟨z,hz⟩ := h n
  have he : (n.choose t : ℤ)*z = x*w := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul, Int.cast_natCast, hz, Int.cast_mul, hx, hw,
      mul_mul_mul_comm (fallingBinom u t), ← pow_add, Nat.add_sub_of_le ht,
      ← mul_assoc, falling_choose, falling_choose, falling_choose,
      ← nsmul_eq_mul, Ring.choose_smul_choose _ ht]
  exact ⟨z,hz,cancel_nat hp (unit_choose hp n) (by rw [he]; exact dvd_mul_of_dvd_left hd _)⟩

end LowDigit

namespace IntegralMultiple

theorem one {q : ℚ} (h : ∃ z : ℤ, (z:ℚ) = q) : IntegralMultiple 1 q := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz,by simp⟩

theorem product {d e : ℕ} {x y : ℚ}
    (hx : IntegralMultiple d x) (hy : IntegralMultiple e y) :
    IntegralMultiple (d*e) (x*y) := by
  obtain ⟨z,hz,hd⟩ := hx
  obtain ⟨w,hw,he⟩ := hy
  exact ⟨z*w, by rw [Int.cast_mul,hz,hw], by rw [Nat.cast_mul]; exact mul_dvd_mul hd he⟩

theorem weaken {d e : ℕ} {x : ℚ} (h : IntegralMultiple d x) (he : e ∣ d) :
    IntegralMultiple e x := by
  obtain ⟨z,hz,hd⟩ := h
  exact ⟨z,hz,(Int.natCast_dvd_natCast.mpr he).trans hd⟩

end IntegralMultiple

def arcCount (p i L W : ℕ) : ℕ :=
  if ((i:ℤ)-L) % p < ((W%p:ℕ):ℤ) then 1 else 0

def halfCount (p i R : ℕ) : ℕ :=
  if (R+(p+1)/2)%p < i%p then 1 else 0

theorem fall_prime (i L W : ℕ) {p : ℕ} (hp : p.Prime) :
    IntegralMultiple (p ^ arcCount p i L W) (fallingBinom ((i:ℚ)-L) W) := by
  unfold arcCount
  split
  next h =>
    rw [pow_one]
    have hs : LowDigit.Scaled 1 ((i:ℚ)-L) := by
      intro n
      obtain ⟨z,hz⟩ := fall_integral i L n
      refine ⟨z, ?_⟩
      rw [Int.cast_one, one_pow, mul_one]
      exact hz.symm
    let j := (((i:ℤ)-L)%p).toNat
    have hj : (j:ℤ) = ((i:ℤ)-L)%p := Int.toNat_of_nonneg
      (Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero))
    have hj' : j < W%p := by omega
    have hv : (p:ℤ) ∣ ((i:ℤ)-L)-1*j := by
      rw [one_mul,hj]
      exact (Int.mod_modEq _ _).dvd
    have hh := hs.dvd hp (by push_cast; ring) hj' hv
    rw [Int.cast_one, one_pow, mul_one] at hh
    exact hh
  next =>
    rw [pow_zero]
    obtain ⟨z,hz⟩ := fall_integral i L W
    exact IntegralMultiple.one ⟨z,hz.symm⟩

theorem halfChoose_prime (i R : ℕ) {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    IntegralMultiple (p ^ halfCount p i R) (halfChoose R i * 4^i) := by
  unfold halfCount
  split
  next h =>
    rw [pow_one]
    have hs : LowDigit.Scaled 4 ((R:ℚ)+1/2) := by
      intro n
      rw [Int.cast_ofNat]
      exact halfChoose_integral R n
    have he : 2*((p+1)/2) = p+1 := by obtain ⟨k,hk⟩ := ho; omega
    have hv : (p:ℤ) ∣ (4*R+2:ℤ)-4*((R+(p+1)/2)%p : ℕ) := by
      apply Int.modEq_iff_dvd.mp
      refine (Int.natCast_modEq_iff.mpr (Nat.mod_modEq (R+(p+1)/2) p)).mul_left 4 |>.trans ?_
      apply Int.modEq_iff_dvd.mpr
      refine ⟨-2,?_⟩
      have he' : 2*(((p+1)/2:ℕ):ℤ) = (p:ℤ)+1 := by exact_mod_cast he
      rw [Nat.cast_add]
      linarith
    have hh := hs.dvd hp (by push_cast; ring) h hv
    rw [Int.cast_ofNat] at hh
    exact hh
  next =>
    rw [pow_zero]
    exact IntegralMultiple.one (halfChoose_integral R i)

namespace Window

variable (r : Window)

def coverage (p i : ℕ) : ℕ :=
  halfCount p i r.R + arcCount p i (r.L 0) (r.k-r.L 0) +
    arcCount p i (r.L 1) (r.W 1) + arcCount p i (r.L 2) (r.W 2)

theorem prime_coeff (i : ℕ) {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    IntegralMultiple (p ^ r.coverage p i) (r.C i * 4^i) := by
  have h₀ := (halfChoose_prime i r.R hp ho).product
    (fall_prime i (r.L 0) (r.k-r.L 0) hp)
  obtain ⟨w,hw⟩ := fall_integral i (r.k+1) r.K
  have h₁ := (h₀.mul ⟨w,hw.symm⟩).product (fall_prime i (r.L 1) (r.W 1) hp)
  have h₂ := h₁.product (fall_prime i (r.L 2) (r.W 2) hp)
  unfold coverage C gapPoly
  rw [pow_add, pow_add, pow_add]
  convert h₂ using 1
  ring

end Window

end FourOnesAnalytic
end

section
namespace FourOnesAnalytic

variable {p i j : ℕ}

theorem arcCount_congr (h : i ≡ j [MOD p]) (L W : ℕ) :
    arcCount p i L W = arcCount p j L W := by
  have e : ((i:ℤ)-L)%p = ((j:ℤ)-L)%p :=
    (Int.natCast_modEq_iff.mpr h).sub_right L
  unfold arcCount
  rw [e]

theorem arcCount_step (hp : 0 < p) {L W : ℕ} (h : ¬ i+1 ≡ L+W [MOD p]) :
    arcCount p i L W ≤ arcCount p (i+1) L W := by
  unfold arcCount
  by_cases hi : ((i:ℤ)-L)%p < ((W%p:ℕ):ℤ)
  · have hw : ((W%p:ℕ):ℤ) < p := by exact_mod_cast Nat.mod_lt W hp
    have hpos : 0 < (p:ℤ) := by exact_mod_cast hp
    have hz := Int.emod_nonneg ((i:ℤ)-L) hpos.ne'
    have e : (((i+1:ℕ):ℤ)-L)%p = ((i:ℤ)-L)%p + 1 := by
      rw [Nat.cast_succ, add_sub_right_comm]
      exact Eq.trans ((Int.mod_modEq ((i:ℤ)-L) p).add_right 1).symm
        (Int.emod_eq_of_lt (by omega) (by omega))
    have hne : (((i+1:ℕ):ℤ)-L)%p ≠ ((W%p:ℕ):ℤ) := by
      intro he
      rw [Int.natCast_emod] at he
      have hmod : ((i+1:ℕ):ℤ)-L ≡ (W:ℤ) [ZMOD (p:ℤ)] := he
      apply h
      rw [← Int.natCast_modEq_iff, Nat.cast_add L W]
      simpa only [← add_sub_assoc, add_sub_cancel_left] using hmod.add_left L
    rw [if_pos hi, if_pos (by omega)]
  · rw [if_neg hi]
    omega

namespace Window

variable (r : Window)

theorem coverage_congr (h : i ≡ j [MOD p]) :
    r.coverage p i = r.coverage p j := by
  unfold coverage halfCount
  rw [arcCount_congr h, arcCount_congr h, arcCount_congr h]
  change i%p = j%p at h
  rw [h]

theorem coverage_bound {e : ℕ} (hp : 0 < p)
    (h : e ≤ r.coverage p 0) (h₀ : e ≤ r.coverage p r.k)
    (h₁ : e ≤ r.coverage p (r.L 1+r.W 1)) (h₂ : e ≤ r.coverage p (r.L 2+r.W 2))
    (i : ℕ) : e ≤ r.coverage p i := by
  rw [← r.coverage_congr (Nat.mod_modEq i p)]
  suffices aux : ∀ j < p, e ≤ r.coverage p j from aux _ (Nat.mod_lt i hp)
  intro j hj
  induction j with
  | zero => exact h
  | succ j ih =>
    by_cases h0 : j+1 ≡ r.k [MOD p]
    · rwa [r.coverage_congr h0]
    by_cases h1 : j+1 ≡ r.L 1+r.W 1 [MOD p]
    · rwa [r.coverage_congr h1]
    by_cases h2 : j+1 ≡ r.L 2+r.W 2 [MOD p]
    · rwa [r.coverage_congr h2]
    have h0' : ¬j+1 ≡ r.L 0+(r.k-r.L 0) [MOD p] := by
      rwa [Nat.add_sub_of_le r.retained_range.1.le]
    apply (ih (by omega)).trans
    unfold coverage
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ (arcCount_step hp h0'))
      (arcCount_step hp h1)) (arcCount_step hp h2)
    unfold halfCount
    rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (show j < p by omega)]
    split_ifs <;> omega

def exponent (p : ℕ) : ℕ :=
  min (min (r.coverage p 0) (r.coverage p r.k))
    (min (r.coverage p (r.L 1+r.W 1)) (r.coverage p (r.L 2+r.W 2)))

theorem exponent_le (hp : 0 < p) (i : ℕ) : r.exponent p ≤ r.coverage p i := by
  unfold exponent
  apply r.coverage_bound hp <;> omega

theorem prime_common (hp : p.Prime) (ho : Odd p) (e : ℕ) (he : e ≤ r.exponent p) :
    r.CommonDivisor (p^e) :=
  fun i => (r.prime_coeff i hp ho).weaken (pow_dvd_pow _ (he.trans (r.exponent_le hp.pos i)))

theorem CommonDivisor.coprime_mul {r : Window} {d e : ℕ}
    (hd : r.CommonDivisor d) (he : r.CommonDivisor e) (hc : d.Coprime e) :
    r.CommonDivisor (d*e) := by
  intro i
  obtain ⟨z,hz,h₁⟩ := hd i
  obtain ⟨w,hw,h₂⟩ := he i
  have hwz : w = z := Int.cast_injective (α:=ℚ) (hw.trans hz.symm)
  subst w
  exact ⟨z,hz, Int.natCast_dvd.mpr (hc.mul_dvd_of_dvd_of_dvd
    (Int.natCast_dvd.mp h₁) (Int.natCast_dvd.mp h₂))⟩

private theorem coprime_prod {S : Finset ℕ} {e : ℕ → ℕ}
    (hp : p.Prime) (hn : p ∉ S) (hs : ∀ q ∈ S, q.Prime) :
    p.Coprime (∏ q ∈ S, q^(e q)) := by
  exact Nat.coprime_prod_right_iff.mpr fun q hq =>
    ((Nat.coprime_primes hp (hs q hq)).mpr (by rintro rfl; contradiction)).pow_right _

theorem prime_product (S : Finset ℕ) (e : ℕ → ℕ)
    (h : ∀ q ∈ S, q.Prime ∧ Odd q ∧ e q ≤ r.exponent q) :
    Odd (∏ q ∈ S, q^(e q)) ∧ r.CommonDivisor (∏ q ∈ S, q^(e q)) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact ⟨odd_one,r.one_common⟩
  | @insert q S hq ih =>
    have hs := fun t ht => h t (Finset.mem_insert_of_mem ht)
    obtain ⟨hp,ho,he⟩ := h q (Finset.mem_insert_self _ _)
    obtain ⟨hodd,hdiv⟩ := ih hs
    rw [Finset.prod_insert hq]
    exact ⟨ho.pow.mul hodd, (r.prime_common hp ho _ he).coprime_mul hdiv
      ((coprime_prod hp hq fun t ht => (hs t ht).1).pow_left _)⟩

end Window

end FourOnesAnalytic
end

section
namespace FourOnesAnalytic
namespace Robust

def eps : ℚ := 1/1000000000000

def rem (a x : ℚ) : ℚ := x - (⌊x/a⌋:ℚ)*a

def hit (a x y : ℚ) : ℕ :=
  if 2*eps ≤ rem a x ∧ rem a x + 4*eps < rem a y ∧ rem a y + 2*eps < a
  then 1 else 0

def Near (N x z : ℚ) : Prop := N*x - N*eps ≤ z ∧ z ≤ N*x + N*eps

theorem hit_le {N a x y : ℚ} {p : ℕ} {u v : ℤ} (hn : 0 < N) (ha : N*a = p)
    (hu : N*x-2*(N*eps) ≤ u ∧ u ≤ N*x+2*(N*eps))
    (hv : N*y-2*(N*eps) ≤ v ∧ v ≤ N*y+2*(N*eps)) :
    hit a x y ≤ if u%p < v%p then 1 else 0 := by
  unfold hit
  split
  next h =>
    obtain ⟨h₁,h₂,h₃⟩ := h
    have h₁' := mul_le_mul_of_nonneg_left h₁ hn.le
    have h₂' := mul_lt_mul_of_pos_left h₂ hn
    have h₃' := mul_lt_mul_of_pos_left h₃ hn
    unfold rem at h₁' h₂' h₃'
    let m := ⌊x/a⌋
    let n := ⌊y/a⌋
    have small : 0 ≤ u - m*(p:ℤ) := by
      apply (Int.cast_le (R:=ℚ)).mp
      rw [Int.cast_zero, Int.cast_sub,Int.cast_mul,Int.cast_natCast,← ha]
      unfold m
      linarith only [hu.1, h₁']
    have sep : u - m*(p:ℤ) < v - n*(p:ℤ) := by
      apply (Int.cast_lt (R:=ℚ)).mp
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,← ha]
      unfold m n
      linarith only [hu.2,hv.1,h₂']
    have large : v - n*(p:ℤ) < (p:ℤ) := by
      apply (Int.cast_lt (R:=ℚ)).mp
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,← ha]
      unfold n
      linarith only [hv.2,h₃']
    rw [← Int.sub_mul_emod_self_right u m, ← Int.sub_mul_emod_self_right v n,
      Int.emod_eq_of_lt small (sep.trans large),
      Int.emod_eq_of_lt (small.trans sep.le) large, if_pos sep]
  next => omega

end Robust

namespace Window

open Robust

variable (r : Window)

theorem large_scale (h : 10^17 ≤ r.N) : (r.K:ℚ)+10 < r.N*eps := by
  by_cases hk : r.K ≤ 50
  · have hk' : (r.K:ℚ) ≤ 50 := by exact_mod_cast hk
    unfold eps
    linarith
  have hp : (2:ℚ)^(r.K-1) < 4*r.N :=
    lt_of_not_ge (fun h' => (by omega : ¬r.K ≤ r.K-1) ((r.scale_iff _).mpr h'))
  have step : ∀ d : ℕ, 50 ≤ d →
      4000000000000*((d:ℚ)+11) ≤ (2:ℚ)^d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ n _ ih =>
      rw [pow_succ,Nat.cast_succ]
      linarith [Nat.cast_nonneg (α:=ℚ) n]
  have hs := step (r.K-1) (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ r.K), Nat.cast_one] at hs
  unfold eps
  linarith

def high (j : ℕ) : ℚ := if j ≤ r.J then r.t-j else 0
def low (j : ℕ) : ℚ := r.high j - r.width j

def span (j : ℕ) : ℕ := if j = 0 then r.k-r.L 0 else r.W j

theorem low_near (hn : 10^17 ≤ r.N) (j : ℕ) :
    Near r.N (r.low j) (r.L j) := by
  have hs := r.large_scale hn
  have hk := Nat.cast_nonneg (α:=ℚ) r.K
  by_cases h : j ≤ r.J
  · rw [low,high,width,if_pos h,if_pos h]
    obtain ⟨h₁,h₂⟩ := r.lower_bounds j h
    constructor <;> linarith
  · simp only [Near, low, high, width, L, if_neg h, Nat.cast_zero]
    constructor <;> linarith

theorem high_near (hn : 10^17 ≤ r.N) (j : ℕ) :
    Near r.N (r.high j) ((r.L j+r.span j : ℕ):ℚ) := by
  have hs := r.large_scale hn
  have hk := Nat.cast_nonneg (α:=ℚ) r.K
  by_cases h : j ≤ r.J
  · rw [high,if_pos h]
    obtain ⟨h₁,h₂⟩ := r.upper_bounds j h
    by_cases hj : j = 0
    · subst j
      rw [span,if_pos rfl,Nat.add_sub_of_le r.retained_range.1.le]
      rw [← r.retained_range.2.2,Nat.cast_add] at h₁ h₂
      constructor <;> linarith
    · rw [span,if_neg hj,r.width_endpoint j h,Nat.cast_add,Nat.cast_one]
      constructor <;> linarith
  · have hj : j ≠ 0 := by omega
    simp only [Near, high, span, W, L, if_neg h, if_neg hj, zero_add, Nat.cast_zero]
    constructor <;> linarith

variable {r} {a Y : ℚ} {i p : ℕ}

theorem robust_arc (hn : 10^17 ≤ r.N) (ha : r.N*a = p)
    (hi : Near r.N Y i) (j : ℕ) :
    hit a (Y-r.low j) (r.high j-r.low j) ≤ arcCount p i (r.L j) (r.span j) := by
  obtain ⟨hl,hl'⟩ := r.low_near hn j
  obtain ⟨hu,hu'⟩ := r.high_near hn j
  rw [Nat.cast_add] at hu hu'
  unfold Near at hi
  unfold arcCount
  rw [Int.natCast_emod]
  apply hit_le (by linarith : 0 < r.N) ha
  · rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
    constructor <;> linarith
  · rw [Int.cast_natCast]
    constructor <;> linarith

theorem robust_half (hn : 10^17 ≤ r.N) (ha : r.N*a = p) (ho : Odd p)
    (hi : Near r.N Y i) :
    hit a (r.total+a/2) Y ≤ halfCount p i r.R := by
  obtain ⟨hr,hr'⟩ := r.degree_bounds
  have hs := r.large_scale hn
  have hk := Nat.cast_nonneg (α:=ℚ) r.K
  have he : 2*((p+1)/2) = p+1 := by obtain ⟨k,hk⟩ := ho; omega
  have he' : 2*(((p+1)/2:ℕ):ℚ) = (p:ℚ)+1 := by exact_mod_cast he
  unfold Near at hi
  unfold halfCount
  simp only [← Int.ofNat_lt,Int.natCast_emod]
  apply hit_le (by linarith : 0 < r.N) ha
  · rw [Int.cast_natCast,Nat.cast_add]
    constructor <;> linarith
  · rw [Int.cast_natCast]
    constructor <;> linarith

variable (r)

def robustCoverage (a Y : ℚ) : ℕ :=
  hit a (r.total+a/2) Y + hit a (Y-r.low 0) (r.high 0-r.low 0) +
    hit a (Y-r.low 1) (r.high 1-r.low 1) + hit a (Y-r.low 2) (r.high 2-r.low 2)

theorem robust_coverage (hn : 10^17 ≤ r.N) (ha : r.N*a = p) (ho : Odd p)
    (hi : Near r.N Y i) : r.robustCoverage a Y ≤ r.coverage p i := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (robust_half hn ha ho hi) (robust_arc hn ha hi 0)) (robust_arc hn ha hi 1))
    (robust_arc hn ha hi 2)

def robustExponent (a : ℚ) : ℕ :=
  min (min (r.robustCoverage a 0) (r.robustCoverage a (r.high 0)))
    (min (r.robustCoverage a (r.high 1)) (r.robustCoverage a (r.high 2)))

theorem robust_exponent (hn : 10^17 ≤ r.N) (ha : r.N*a = p) (ho : Odd p) :
    r.robustExponent a ≤ r.exponent p := by
  have hz : Near r.N 0 ((0:ℕ):ℚ) := by
    have h := r.large_scale hn
    rw [Nat.cast_zero]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) r.K]
  have h₀ := r.high_near hn 0
  rw [span,if_pos rfl,Nat.add_sub_of_le r.retained_range.1.le] at h₀
  exact min_le_min (min_le_min (r.robust_coverage hn ha ho hz)
    (r.robust_coverage hn ha ho h₀)) (min_le_min
      (r.robust_coverage hn ha ho (r.high_near hn 1))
      (r.robust_coverage hn ha ho (r.high_near hn 2)))

end Window

end FourOnesAnalytic
end

section
namespace FourOnesAnalytic
namespace Robust

variable {l h a : ℚ}

private theorem linear_bound {b d : ℚ} (hl : l ≤ a) (hh : a ≤ h)
    (h₁ : b ≤ d*l) (h₂ : b ≤ d*h) : b ≤ d*a := by
  rcases le_total 0 d with hd | hd
  · exact h₁.trans (mul_le_mul_of_nonneg_left hl hd)
  · exact h₂.trans (mul_le_mul_of_nonpos_left hh hd)

private theorem linear_strict {b d : ℚ} (hl : l ≤ a) (hh : a ≤ h)
    (h₁ : b < d*l) (h₂ : b < d*h) : b < d*a := by
  rcases le_total 0 d with hd | hd
  · exact h₁.trans_le (mul_le_mul_of_nonneg_left hl hd)
  · exact h₂.trans_le (mul_le_mul_of_nonpos_left hh hd)

private theorem quotient {x s : ℚ} (hp : 0 < l) (hl : l ≤ a) (hh : a ≤ h)
    (hq : ⌊(x+s*l)/l⌋ = ⌊(x+s*h)/h⌋) :
    ⌊(x+s*a)/a⌋ = ⌊(x+s*l)/l⌋ := by
  let m := ⌊(x+s*l)/l⌋
  have hb : ∀ z : ℚ, 0 < z → ⌊(x+s*z)/z⌋ = m →
      -x ≤ (s-m)*z ∧ x < ((m:ℚ)+1-s)*z := by
    intro z hz he
    rw [Int.floor_eq_iff,le_div_iff₀ hz,div_lt_iff₀ hz] at he
    constructor <;> linarith
  obtain ⟨u,v⟩ := hb l hp rfl
  obtain ⟨w,t⟩ := hb h ((hp.trans_le hl).trans_le hh) hq.symm
  rw [Int.floor_eq_iff,le_div_iff₀ (hp.trans_le hl),div_lt_iff₀ (hp.trans_le hl)]
  change (m:ℚ)*a ≤ x+s*a ∧ x+s*a < ((m:ℚ)+1)*a
  constructor
  · linarith only [linear_bound hl hh u w]
  · linarith only [linear_strict hl hh v t]

def intervalHit (l h x s y : ℚ) : ℕ :=
  if ⌊(x+s*l)/l⌋ = ⌊(x+s*h)/h⌋ ∧ ⌊y/l⌋ = ⌊y/h⌋
  then min (hit l (x+s*l) y) (hit h (x+s*h) y)
  else 0

theorem intervalHit_le (hp : 0 < l) (hl : l ≤ a) (hh : a ≤ h) (x s y : ℚ) :
    intervalHit l h x s y ≤ hit a (x+s*a) y := by
  unfold intervalHit
  split
  next hc =>
    obtain ⟨hx,hy⟩ := hc
    have hx' := quotient hp hl hh hx
    have hy' : ⌊y/a⌋ = ⌊y/l⌋ := by
      simpa using quotient (x:=y) (s:=0) hp hl hh (by simpa using hy)
    unfold hit rem
    rw [hx',hy',←hx,←hy]
    split
    next hl' =>
      split
      next hh' =>
        rw [if_pos]
        · omega
        obtain ⟨l₁,l₂,l₃⟩ := hl'
        obtain ⟨h₁,h₂,h₃⟩ := hh'
        let m : ℚ := ⌊(x+s*l)/l⌋
        let n : ℚ := ⌊y/l⌋
        have e₁ : 2*eps-x ≤ (s-m)*a :=
          linear_bound hl hh (by unfold m; linarith only [l₁]) (by unfold m; linarith only [h₁])
        have e₂ : x+4*eps-y < (m-s-n)*a :=
          linear_strict hl hh (by unfold m n; linarith only [l₂]) (by unfold m n; linarith only [h₂])
        have e₃ : y+2*eps < (1+n)*a :=
          linear_strict hl hh (by unfold n; linarith only [l₃]) (by unfold n; linarith only [h₃])
        unfold m n at *
        exact ⟨by linarith only [e₁],by linarith only [e₂],by linarith only [e₃]⟩
      next => omega
    next => omega
  next => omega

end Robust
namespace Window

open Robust

variable (r : Window) {l h a : ℚ}

def intervalCoverage (l h Y : ℚ) : ℕ :=
  intervalHit l h r.total (1/2) Y +
    intervalHit l h (Y-r.low 0) 0 (r.high 0-r.low 0) +
    intervalHit l h (Y-r.low 1) 0 (r.high 1-r.low 1) +
    intervalHit l h (Y-r.low 2) 0 (r.high 2-r.low 2)

def intervalExponent (l h : ℚ) : ℕ :=
  min (min (r.intervalCoverage l h 0) (r.intervalCoverage l h (r.high 0)))
    (min (r.intervalCoverage l h (r.high 1)) (r.intervalCoverage l h (r.high 2)))

theorem intervalCoverage_le (hp : 0 < l) (hl : l ≤ a) (hh : a ≤ h) (Y : ℚ) :
    r.intervalCoverage l h Y ≤ r.robustCoverage a Y := by
  have hg (x y : ℚ) : intervalHit l h x 0 y ≤ hit a x y := by
    simpa using intervalHit_le hp hl hh x 0 y
  have hx := intervalHit_le hp hl hh r.total (1/2) Y
  rw [show (1:ℚ)/2*a = a/2 by ring] at hx
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx (hg _ _)) (hg _ _)) (hg _ _)

theorem intervalExponent_le (hp : 0 < l) (hl : l ≤ a) (hh : a ≤ h) :
    r.intervalExponent l h ≤ r.robustExponent a := by
  have he := r.intervalCoverage_le hp hl hh
  exact min_le_min (min_le_min (he _) (he _)) (min_le_min (he _) (he _))

end Window

end FourOnesAnalytic
end

section
/-! ## A common divisor from interval estimates -/

namespace FourOnesAnalytic.Elementary

def table : List (ℚ × ℤ) := [
    (19/3775, 47452),
    (1079/212500, 2974),
    (193/32750, 1073),
    (19/2550, 20),
    (107/14160, 8642),
    (19/2425, 15669),
    (277/35000, 4741),
    (19/1925, 49691),
    (19/1350, 23518),
    (107/4800, 54296),
    (2277/98000, 16390),
    (67/2880, 84999),
    (107/4080, 79561),
    (107/3640, 33720),
    (1/34, 4663),
    (2277/73000, 13590),
    (1079/33750, 14176),
    (723/22000, 33286),
    (19/575, 9627),
    (1/30, 8660),
    (31/825, 19690),
    (1079/27750, 30709),
    (3/76, 1553),
    (1079/26250, 99752),
    (107/2600, 19560),
    (22/525, 829),
    (421/9000, -106242),
    (83/1750, -27082),
    (19/400, -21995),
    (241/5000, -497),
    (44/875, -21399),
    (253/5000, -7348),
    (107/1920, 33175),
    (2277/38000, 60286),
    (3/50, -66957),
    (107/1560, 12607),
    (11/150, 48373),
    (1079/13750, -575),
    (13/160, -67428),
    (193/2250, -7758),
    (31/350, -43623),
    (107/1200, -39714),
    (67/720, -85002),
    (759/8000, -21997),
    (1079/11000, 25061),
    (1079/10500, 83353),
    (107/1040, 50365),
    (31/300, 43339),
    (107/1000, 95961),
    (1079/8750, -99755),
    (1/8, -248),
    (22/175, -32001),
    (1079/8250, -69648),
    (107/800, -65064),
    (1079/7500, 183353),
    (723/5000, -50796),
    (11/75, 66147),
    (107/720, 66708),
    (3/20, 10329),
    (19/125, 1290),
    (31/200, -93687),
    (1277/8000, 99999),
    (1079/6750, -100001),
    (83/500, -98332),
    (1079/6250, -32001),
    (107/600, 39711),
    (421/2250, 99999),
    (3/16, 245),
    (19/100, 58371),
    (107/560, 83353),
    (1079/5500, -68002),
    (1079/5250, -83356),
    (107/520, -62976),
    (31/150, -37027),
    (11/50, 1645),
    (107/480, -66711),
    (2277/10000, -1648),
    (1079/4500, -16647),
    (6/25, -16647),
    (19/75, 14975),
    (193/750, 85022),
    (107/400, 183353),
    (277/1000, -100001),
    (1079/3750, -183356),
    (22/75, -83356),
    (3/10, -10332),
    (31/100, -6316),
    (83/250, 99999),
    (107/320, -100001),
    (19/50, 31998),
    (1079/2750, 67999),
    (1079/2500, -100001),
    (11/25, -1648),
    (2277/5000, 84999),
    (1079/2250, 16644),
    (107/200, -100001),
    (31/50, 99999),
    (107/160, 83353),
    (1079/1500, -83356),
    (19/25, -100001),
    (1079/1250, 99999),
    (107/80, -83356),
    (1079/750, 83353)]

def values : List (ℚ × ℚ) :=
  let v := table.map fun (d,t) => (d, (t:ℚ)/100000)
  (1/201, -201 * (v.map fun (d,t) => d*t).sum) :: v

def lower : ℚ := 1/200
def upper : ℚ := 3/2

end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary

def lastWidth (j : ℕ) : ℚ :=
  if j = 0 then 0.325 else if j = 1 then 0.240 else 0.277

def lastWindow (N : ℚ) (hn : 8000000 ≤ N) : Window where
  N := N
  t := 3
  J := 2
  w := lastWidth
  large := hn
  rows := le_rfl
  top := le_rfl
  last := by norm_num
  widths := by intros; unfold lastWidth; split_ifs <;> norm_num

theorem lastTotal (N : ℚ) (hn : 8000000 ≤ N) :
    (lastWindow N hn).total = 0.842 := by
  norm_num [lastWindow,Window.total,Window.width,lastWidth]

def LastDivisor : Prop :=
  ∀ (N : ℚ) (hn : 8000000 ≤ N), 10^17 ≤ N →
  ∃ Ω : ℕ, Odd Ω ∧ (lastWindow N hn).CommonDivisor Ω ∧
    0.330*(N:ℝ) ≤ Real.logb 2 Ω

end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary

def trim : ℚ := 1/10000000000

def worst (l h : ℚ) (v : List (ℚ × ℚ)) : ℚ :=
  (v.map fun (d,t) => t * ⌊d/(if 0 ≤ t then l else h)⌋).sum

set_option maxHeartbeats 20000000
set_option maxRecDepth 30000

def model := lastWindow 8000000 le_rfl

def accept (l h : ℚ) : Bool :=
  decide (worst (l+trim) (h-trim) values ≤ (model.intervalExponent (l+trim) (h-trim):ℚ))

def check : ℚ → List ℚ → Bool
  | l, [] => decide (l=upper)
  | l, h::t => (decide (l ≤ h ∧ h ≤ upper) && accept l h) && check h t

private def piece (r : ℚ) : ℚ → List ℚ → Bool
  | l, [] => decide (l=r)
  | l, h::t => (decide (l ≤ h ∧ h ≤ upper) && accept l h) && piece r h t

private theorem link {r l : ℚ} {s t : List ℚ}
    (h : piece r l s = true) (ht : check r t = true) : check l (s ++ t) = true := by
  induction s generalizing l with
  | nil =>
    rw [piece, decide_eq_true_eq] at h
    subst l
    exact ht
  | cons x xs ih =>
    rw [piece, Bool.and_eq_true] at h
    rw [List.cons_append,check,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

private def p0 : List ℚ := [
  1079/215250, 107/21320, 22/4375, 83/16500, 19/3775, 277/55000, 31/6150, 107/21200,
  1079/213750, 11/2175, 107/21120, 19/3750, 1079/212500, 13/2560, 1079/212250, 107/21000,
  19/3725, 1079/211500, 107/20960, 107/20880, 1079/210000, 31/6025, 107/20720, 1079/208500,
  421/81000, 19/3650, 1079/207000, 277/53000]
private def proofData1 : PLift (piece (277/53000) (1/200) p0 = true) := ⟨by decide +kernel⟩
private theorem h0 : piece (277/53000) (1/200) p0 = true := proofData1.down

private def p1 : List ℚ := [
  1079/206250, 1277/244000, 759/145000, 11/2100, 107/20400, 31/5900, 83/15750, 107/20240,
  107/20200, 107/20160, 1079/202500, 2/375, 31/5800, 421/78750, 107/20000, 79/14750,
  1079/201000, 107/19840, 1079/199500, 13/2400, 19/3500, 1079/198750, 11/2025, 107/19680,
  31/5700, 1079/198000, 107/19600, 19/3475]
private def proofData2 : PLift (piece (19/3475) (277/53000) p1 = true) := ⟨by decide +kernel⟩
private theorem h1 : piece (19/3475) (277/53000) p1 = true := proofData2.down

private def p2 : List ℚ := [
  2/365, 421/76750, 1079/196500, 1079/195750, 83/15000, 19/3425, 1079/194250, 1079/193750,
  107/19200, 1079/193500, 6/1075, 31/5550, 19/3400, 1277/228000, 1079/192500, 107/19040,
  3/533, 11/1950, 277/49000, 107/18880, 19/3350, 1079/190000, 1079/189750, 107/18800,
  1079/189000, 107/18720, 107/18640, 1079/187500]
private def proofData3 : PLift (piece (1079/187500) (19/3475) p2 = true) := ⟨by decide +kernel⟩
private theorem h2 : piece (1079/187500) (19/3475) p2 = true := proofData3.down

private def p3 : List ℚ := [
  107/18560, 277/48000, 107/18480, 19/3275, 107/18400, 107/18320, 107/18240, 1079/183750,
  107/18160, 277/47000, 1079/183000, 31/5250, 1277/216000, 207/35000, 1079/182250, 3/506,
  19/3200, 107/18000, 421/70750, 31/5200, 19/3175, 1079/180000, 107/17800, 277/46000,
  107/17760, 19/3150, 1079/178500, 1079/177500]
private def proofData4 : PLift (piece (1079/177500) (1079/187500) p3 = true) := ⟨by decide +kernel⟩
private theorem h3 : piece (1079/177500) (1079/187500) p3 = true := proofData4.down

private def p4 : List ℚ := [
  1079/177000, 1079/176250, 107/17440, 107/17400, 1079/175000, 107/17280, 67/10800, 107/17200,
  1079/173250, 107/17160, 22/3525, 1/160, 1079/172500, 107/17040, 107/17000, 107/16960,
  1079/171000, 253/40000, 1079/170500, 107/16880, 1079/169500, 107/16800, 83/13000, 1079/168750,
  1079/168000, 107/16640, 19/2950, 277/43000]
private def proofData5 : PLift (piece (277/43000) (1079/177500) p4 = true) := ⟨by decide +kernel⟩
private theorem h4 : piece (277/43000) (1079/177500) p4 = true := proofData5.down

private def p5 : List ℚ := [
  1079/167250, 31/4800, 1079/166500, 107/16480, 22/3375, 1079/165000, 107/16320, 277/42000,
  19/2875, 83/12500, 1079/162000, 1/150, 107/16000, 3/448, 1079/160500, 31/4600,
  1079/160000, 107/15840, 1079/159500, 13/1920, 107/15800, 759/112000, 19/2800, 107/15760,
  2277/335000, 22/3225, 107/15680, 1079/157500]
private def proofData6 : PLift (piece (1079/157500) (277/43000) p5 = true) := ⟨by decide +kernel⟩
private theorem h5 : piece (1079/157500) (277/43000) p5 = true := proofData6.down

private def p6 : List ℚ := [
  107/15600, 1079/156750, 107/15520, 83/12000, 107/15400, 1079/155000, 1079/154750, 2277/326000,
  107/15280, 2277/325000, 1079/153750, 19/2700, 107/15200, 1079/153000, 107/15120, 19/2675,
  107/15040, 1079/151500, 107/15000, 22/3075, 44/6125, 107/14880, 1079/150000, 83/11500,
  723/100000, 1079/148500, 107/14720, 277/38000]
private def proofData7 : PLift (piece (277/38000) (1079/157500) p6 = true) := ⟨by decide +kernel⟩
private theorem h6 : piece (277/38000) (1079/157500) p6 = true := proofData7.down

private def p7 : List ℚ := [
  759/104000, 19/2600, 107/14600, 3/409, 1079/147000, 107/14560, 83/11250, 13/1760,
  1079/145500, 107/14400, 1079/145000, 19/2550, 107/14320, 1079/144000, 22/2925, 83/11000,
  107/14160, 31/4100, 1079/142500, 107/14080, 1079/141750, 107/14000, 107/13920, 1079/140000,
  107/13840, 107/13800, 421/54250, 1079/138750]
private def proofData8 : PLift (piece (1079/138750) (277/38000) p7 = true) := ⟨by decide +kernel⟩
private theorem h7 : piece (1079/138750) (277/38000) p7 = true := proofData8.down

private def p8 : List ℚ := [
  31/3975, 107/13680, 19/2425, 1079/137500, 579/73750, 107/13600, 83/10500, 277/35000,
  19/2400, 1277/161000, 31/3900, 207/26000, 1079/135000, 107/13360, 241/30000, 31/3850,
  19/2350, 107/13200, 11/1350, 1079/132000, 1079/131250, 107/13000, 107/12960, 19/2300,
  31/3750, 1079/130500, 83/10000, 19/2275]
private def proofData9 : PLift (piece (19/2275) (1079/138750) p8 = true) := ⟨by decide +kernel⟩
private theorem h8 : piece (19/2275) (1079/138750) p8 = true := proofData9.down

private def p9 : List ℚ := [
  1079/129000, 277/33000, 1079/128250, 67/7920, 1079/127500, 107/12600, 107/12560, 1079/126000,
  107/12480, 31/3600, 107/12400, 277/32000, 1079/123750, 107/12240, 107/12160, 19/2150,
  1079/121500, 107/12000, 19/2125, 1079/120000, 107/11840, 2/221, 1079/118750, 1079/118500,
  31/3400, 107/11680, 1079/117500, 107/11600]
private def proofData10 : PLift (piece (107/11600) (19/2275) p9 = true) := ⟨by decide +kernel⟩
private theorem h9 : piece (107/11600) (19/2275) p9 = true := proofData10.down

private def p10 : List ℚ := [
  1079/116250, 1277/137000, 1079/115500, 107/11440, 3/320, 19/2025, 107/11400, 2/213,
  1079/114750, 22/2325, 1079/114000, 83/8750, 107/11280, 759/80000, 19/2000, 277/29000,
  107/11200, 1079/112500, 241/25000, 1277/132000, 2277/235000, 1079/111250, 107/11000, 107/10960,
  3/307, 11/1125, 1079/110250, 107/10920]
private def proofData11 : PLift (piece (107/10920) (107/11600) p10 = true) := ⟨by decide +kernel⟩
private theorem h10 : piece (107/10920) (107/11600) p10 = true := proofData11.down

private def p11 : List ℚ := [
  1079/110000, 107/10880, 31/3150, 421/42750, 1079/109500, 19/1925, 277/28000, 99/10000,
  107/10800, 2277/229000, 1079/108000, 1/100, 44/4375, 22/2175, 107/10560, 1277/126000,
  1079/106250, 107/10480, 19/1850, 1079/105000, 107/10400, 2277/221000, 1079/104500, 31/3000,
  67/6480, 207/20000, 107/10320, 83/8000]
private def proofData12 : PLift (piece (83/8000) (107/10920) p11 = true) := ⟨by decide +kernel⟩
private theorem h11 : piece (83/8000) (107/10920) p11 = true := proofData12.down

private def p12 : List ℚ := [
  19/1825, 107/10240, 11/1050, 107/10200, 31/2950, 107/10160, 3/284, 2/189,
  107/10080, 1079/101250, 19/1775, 107/9920, 19/1750, 1079/99000, 107/9760, 107/9680,
  83/7500, 277/25000, 723/65000, 107/9600, 19/1700, 1079/96250, 11/975, 107/9400,
  1079/94500, 1079/93750, 277/24000, 13/1120]
private def proofData13 : PLift (piece (13/1120) (83/8000) p12 = true) := ⟨by decide +kernel⟩
private theorem h12 : piece (13/1120) (83/8000) p12 = true := proofData13.down

private def p13 : List ℚ := [
  107/9200, 3/257, 2/171, 22/1875, 83/7000, 107/9000, 107/8960, 1079/90000,
  19/1575, 2277/188000, 31/2550, 107/8800, 11/900, 2/163, 83/6750, 107/8640,
  107/8600, 1/80, 1079/86250, 11/875, 277/22000, 107/8480, 6/475, 31/2450,
  19/1500, 107/8400, 1079/84000, 107/8320]
private def proofData14 : PLift (piece (107/8320) (13/1120) p13 = true) := ⟨by decide +kernel⟩
private theorem h13 : piece (107/8320) (13/1120) p13 = true := proofData14.down

private def p14 : List ℚ := [
  19/1475, 31/2400, 107/8200, 1079/82500, 107/8160, 277/21000, 2277/172000, 83/6250,
  1079/81000, 1/75, 107/8000, 1079/80000, 1079/79500, 1079/78750, 83/6000, 107/7680,
  22/1575, 1079/77000, 19/1350, 107/7600, 31/2200, 1079/76500, 6/425, 2/141,
  31/2175, 1079/75000, 723/50000, 107/7360]
private def proofData15 : PLift (piece (107/7360) (107/8320) p14 = true) := ⟨by decide +kernel⟩
private theorem h14 : piece (107/7360) (107/8320) p14 = true := proofData15.down

private def p15 : List ℚ := [
  11/750, 107/7280, 107/7200, 83/5500, 107/7040, 1079/70000, 31/2000, 19/1225,
  421/27000, 2277/146000, 1079/69000, 1079/68750, 107/6800, 107/6760, 107/6720, 1079/67500,
  107/6640, 19/1175, 107/6600, 13/800, 277/17000, 107/6560, 1079/66000, 107/6480,
  1079/65250, 2277/137000, 107/6400, 1079/64500]
private def proofData16 : PLift (piece (1079/64500) (107/7360) p15 = true) := ⟨by decide +kernel⟩
private theorem h15 : piece (1079/64500) (107/7360) p15 = true := proofData16.down

private def p16 : List ℚ := [
  19/1125, 1079/63750, 1079/63000, 107/6240, 31/1800, 1079/62500, 19/1100, 277/16000,
  107/6160, 31/1775, 2277/130000, 107/6080, 3/170, 31/1750, 1277/72000, 1079/60750,
  107/6000, 1079/60000, 19/1050, 107/5840, 83/4500, 107/5760, 1079/57750, 3/160,
  31/1650, 1079/57000, 759/40000, 19/1000]
private def proofData17 : PLift (piece (19/1000) (1079/64500) p16 = true) := ⟨by decide +kernel⟩
private theorem h16 : piece (19/1000) (1079/64500) p16 = true := proofData17.down

private def p17 : List ℚ := [
  107/5600, 1079/56250, 107/5520, 1079/55500, 19/975, 22/1125, 1079/55000, 107/5440,
  1079/54750, 277/14000, 421/21250, 107/5400, 107/5360, 1079/54000, 1/50, 2/99,
  421/20750, 19/925, 1079/52500, 107/5200, 723/35000, 31/1500, 83/4000, 107/5120,
  19/900, 277/13000, 1079/50000, 83/3750]
private def proofData18 : PLift (piece (83/3750) (19/1000) p17 = true) := ⟨by decide +kernel⟩
private theorem h17 : piece (83/3750) (19/1000) p17 = true := proofData18.down

private def p18 : List ℚ := [
  107/4800, 22/975, 1079/47500, 2277/100000, 1079/47250, 19/825, 107/4640, 277/12000,
  1277/55000, 2277/98000, 107/4600, 67/2880, 421/18000, 2277/97000, 1079/45750, 421/17750,
  19/800, 31/1300, 107/4480, 1079/45000, 107/4400, 19/775, 1079/43750, 107/4320,
  22/875, 31/1225, 1079/42500, 2277/89000]
private def proofData19 : PLift (piece (2277/89000) (83/3750) p18 = true) := ⟨by decide +kernel⟩
private theorem h18 : piece (2277/89000) (83/3750) p18 = true := proofData19.down

private def p19 : List ℚ := [
  1079/42000, 107/4160, 31/1200, 1079/41250, 107/4080, 1079/40500, 2/75, 421/15750,
  107/4000, 13/480, 83/3000, 107/3840, 107/3800, 1079/38250, 1079/37500, 19/650,
  1079/36750, 31/1050, 107/3600, 3/100, 19/625, 1079/35000, 107/3440, 2277/73000,
  11/350, 19/600, 31/975, 107/3360]
private def proofData20 : PLift (piece (107/3360) (2277/89000) p19 = true) := ⟨by decide +kernel⟩
private theorem h19 : piece (107/3360) (2277/89000) p19 = true := proofData20.down

private def p20 : List ℚ := [
  1277/40000, 1079/33750, 2277/70000, 1079/33000, 19/575, 83/2500, 1/30, 107/3200,
  31/925, 1079/31500, 6/175, 107/3120, 31/900, 1079/31250, 579/16750, 277/8000,
  107/3040, 107/3000, 1079/30000, 19/525, 31/850, 2277/62000, 107/2880, 107/2800,
  1079/27000, 107/2600, 107/2560, 1079/25500]
private def proofData21 : PLift (piece (1079/25500) (107/3360) p20 = true) := ⟨by decide +kernel⟩
private theorem h20 : piece (1079/25500) (107/3360) p20 = true := proofData21.down

private def p21 : List ℚ := [
  107/2480, 421/9750, 1079/24750, 107/2400, 1079/24000, 2277/50000, 67/1440, 421/9000,
  759/16000, 19/400, 107/2240, 1079/22500, 107/2200, 11/225, 1079/22000, 107/2160,
  1079/21750, 1/20, 44/875, 19/375, 1277/25000, 1079/21000, 107/2080, 31/600,
  107/2000, 83/1500, 107/1920, 1079/18750]
private def proofData22 : PLift (piece (1079/18750) (1079/25500) p21 = true) := ⟨by decide +kernel⟩
private theorem h21 : piece (1079/18750) (1079/25500) p21 = true := proofData22.down

private def p22 : List ℚ := [
  107/1800, 2277/38000, 1079/18000, 3/50, 2/33, 107/1760, 1079/17500, 31/500,
  421/6750, 11/175, 19/300, 1277/20000, 1079/16500, 107/1600, 19/275, 1079/15000,
  723/10000, 421/5750, 11/150, 107/1440, 3/40, 759/10000, 107/1400, 31/400,
  1079/13750, 1079/13500, 83/1000, 107/1280]
private def proofData23 : PLift (piece (107/1280) (1079/18750) p22 = true) := ⟨by decide +kernel⟩
private theorem h22 : piece (107/1280) (1079/18750) p22 = true := proofData23.down

private def p23 : List ℚ := [
  19/225, 1079/12750, 193/2250, 1079/12500, 3/34, 421/4750, 107/1200, 1079/12000,
  277/3000, 759/8000, 19/200, 107/1120, 1079/11250, 99/1000, 1079/10500, 107/1040,
  31/300, 107/1000, 1079/10000, 19/175, 11/100, 83/750, 107/960, 421/3750,
  2277/20000, 1079/9000, 3/25, 1079/8750]
private def proofData24 : PLift (piece (1079/8750) (107/1280) p23 = true) := ⟨by decide +kernel⟩
private theorem h23 : piece (1079/8750) (107/1280) p23 = true := proofData24.down

private def p24 : List ℚ := [
  31/250, 22/175, 19/150, 421/3250, 1079/8250, 107/800, 1079/7500, 723/5000,
  11/75, 107/720, 19/125, 31/200, 1277/8000, 1079/6750, 83/500, 107/640,
  1079/6250, 3/17, 107/600, 1079/6000, 421/2250, 19/100, 107/560, 1079/5500,
  1079/5250, 107/520, 207/1000, 1079/5000]
private def proofData25 : PLift (piece (1079/5000) (1079/8750) p24 = true) := ⟨by decide +kernel⟩
private theorem h24 : piece (1079/5000) (1079/8750) p24 = true := proofData25.down

private def p25 : List ℚ := [
  11/50, 107/480, 2277/10000, 1079/4500, 19/75, 193/750, 107/400, 277/1000,
  1079/3750, 22/75, 31/100, 579/1750, 83/250, 107/320, 421/1250, 1079/3000,
  19/50, 1079/2750, 31/75, 1079/2500, 11/25, 2277/5000, 1079/2250, 107/200,
  421/750, 3/5, 31/50, 107/160]
private def proofData26 : PLift (piece (107/160) (1079/5000) p25 = true) := ⟨by decide +kernel⟩
private theorem h25 : piece (107/160) (1079/5000) p25 = true := proofData26.down

private def p26 : List ℚ := [
  1079/1500, 19/25, 1079/1250, 107/80, 1079/750, 3/2]
private def proofData27 : PLift (piece (3/2) (107/160) p26 = true) := ⟨by decide +kernel⟩
private theorem h26 : piece (3/2) (107/160) p26 = true := proofData27.down

def knots : List ℚ := lower :: (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ (p10 ++ (p11 ++ (p12 ++ (p13 ++ (p14 ++ (p15 ++ (p16 ++ (p17 ++ (p18 ++ (p19 ++ (p20 ++ (p21 ++ (p22 ++ (p23 ++ (p24 ++ (p25 ++ (p26)))))))))))))))))))))))))))

def pointsAll : List ℚ := lower :: knots.drop 1

theorem checked : check lower (knots.drop 1) = true ∧ pointsAll.length ≤ 6000 := by
  refine ⟨?_,by decide +kernel⟩
  change check lower (p0 ++ (p1 ++ (p2 ++ (p3 ++ (p4 ++ (p5 ++ (p6 ++ (p7 ++ (p8 ++ (p9 ++ (p10 ++ (p11 ++ (p12 ++ (p13 ++ (p14 ++ (p15 ++ (p16 ++ (p17 ++ (p18 ++ (p19 ++ (p20 ++ (p21 ++ (p22 ++ (p23 ++ (p24 ++ (p25 ++ (p26))))))))))))))))))))))))))) = true
  apply link h0
  apply link h1
  apply link h2
  apply link h3
  apply link h4
  apply link h5
  apply link h6
  apply link h7
  apply link h8
  apply link h9
  apply link h10
  apply link h11
  apply link h12
  apply link h13
  apply link h14
  apply link h15
  apply link h16
  apply link h17
  apply link h18
  apply link h19
  apply link h20
  apply link h21
  apply link h22
  apply link h23
  apply link h24
  apply link h25
  have h := link h26 (show check (3/2) [] = true by decide +kernel)
  simpa using h
end FourOnesAnalytic.Elementary
end

section
/-! ## Certified bounds for logarithmic sums -/

namespace FourOnesAnalytic.Elementary
open Elem Real

/-- Rounding a scaled logarithm reduces to the bit length of a power. -/
private theorem log2_pow_interval (n k : ℕ) (hn : 0 < n) :
    (((n^k : ℕ).log2 : ℕ) : ℝ) ≤ k * logb 2 n ∧
      k * logb 2 n < (((n^k : ℕ).log2 : ℕ) : ℝ) + 1 := by
  have h : 0 ≤ logb 2 ((n^k:ℕ):ℝ) := by
    apply logb_nonneg (by norm_num)
    exact Nat.one_le_cast.mpr (Nat.one_le_pow _ _ hn)
  have h₁ := Nat.floor_le h
  have h₂ := Nat.lt_floor_add_one (logb 2 ((n^k:ℕ):ℝ))
  have he : ⌊logb 2 ((n^k:ℕ):ℝ)⌋₊ = (n^k:ℕ).log2 := by
    rw [Nat.log2_eq_log_two]
    exact_mod_cast natFloor_logb_natCast 2 (n^k)
  rw [he, Nat.cast_pow, logb_pow] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- The bit search uses inputs below 2^21. -/
private theorem power_bound {n k r : ℕ} (hb : n ≤ 1200000)
    (hk : k ≠ 0) (hr : 21*k ≤ r) : n^k < 2^r := by
  have he : n^k < ((2:ℕ)^21)^k :=
    Nat.pow_lt_pow_left (lt_of_le_of_lt hb (by decide : 1200000 < 2^21)) hk
  rw [← pow_mul] at he
  exact he.trans_le (Nat.pow_le_pow_right (by decide) hr)

def rBits (n : ℕ) : ℤ := (n^65536:ℕ).log2

theorem rBits_le (n : ℕ) (hn : 0 < n) :
    (rBits n:ℝ) ≤ 65536 * logb 2 n ∧ 65536 * logb 2 n < (rBits n:ℝ)+1 := by
  have h := log2_pow_interval n 65536 hn
  rw [Nat.cast_ofNat] at h
  simpa only [rBits, Int.cast_natCast] using h

def part (d t : ℚ) : ℚ :=
  let z := ((rBits d.num.toNat:ℚ) - rBits d.den)
  t*d*((z + if 0 ≤ t then -1 else 1) / 65536)

theorem part_le (d t : ℚ) (hd : 0 < d) :
    (part d t:ℝ) ≤ (t:ℝ)*d*logb 2 d := by
  have hn := Rat.num_pos.mpr hd
  have hp : 0 < d.num.toNat := by omega
  have hden := d.den_pos
  have he : (d:ℝ) = (d.num.toNat:ℝ) / d.den := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn.le]
    exact Rat.cast_def d
  have hb : logb 2 d = logb 2 (d.num.toNat) - logb 2 d.den := by
    conv_lhs => rw [he]
    exact logb_div (by positivity) (by positivity)
  obtain ⟨u,v⟩ := rBits_le _ hp
  obtain ⟨w,z⟩ := rBits_le _ hden
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold part
  dsimp only
  rw [hb]
  split
  · rename_i ht
    push_cast
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by exact_mod_cast ht) hd'.le)
    linarith
  · rename_i ht
    push_cast
    apply mul_le_mul_of_nonpos_left _ (mul_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast (not_le.mp ht).le) hd'.le)
    linarith

def lb (l : List (ℚ × ℚ)) := (l.map fun (d,t) => part d t).sum

theorem lb_le (l : List (ℚ × ℚ)) (h : ∀ v ∈ l, 0 < v.1) :
    (lb l:ℝ) * log 2 ≤ mass l := by
  induction l with
  | nil => simp [lb,mass]
  | cons x l ih =>
    obtain ⟨d,t⟩ := x
    have hd : 0 < d := h (d,t) List.mem_cons_self
    have hh := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hp := mul_le_mul_of_nonneg_right (part_le d t hd)
      (log_pos (by norm_num : (1:ℝ) < 2)).le
    rw [logb, mul_assoc, div_mul_cancel₀ _ (by linarith [log_two_gt_d9] : log 2 ≠ 0)] at hp
    simp only [lb,mass,List.map_cons,List.sum_cons,Rat.cast_add,add_mul] at hh ⊢
    exact add_le_add hp hh

end FourOnesAnalytic.Elementary
end

section
namespace MeshLog

open Real

def searchBits (n : ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => lo
  | r+1 =>
    let m := lo + (1 <<< r)
    if (n >>> m) = 0 then searchBits n lo r else searchBits n m r

theorem searchBits_eq {n lo r : ℕ} (hn : n ≠ 0) (hl : lo ≤ n.log2)
    (hu : n.log2 < lo + 2^r) : searchBits n lo r = n.log2 := by
  induction r generalizing lo with
  | zero => rw [searchBits]; rw [pow_zero] at hu; omega
  | succ r ih =>
    rw [searchBits,Nat.one_shiftLeft]
    have hs (u : ℕ) : (n >>> u = 0) ↔ n < 2^u := by
      refine ⟨?_, Nat.shiftRight_eq_zero _ _⟩
      rw [Nat.shiftRight_eq_div_pow]
      exact fun h => lt_of_not_ge fun he => (Nat.div_pos he (by positivity)).ne' h
    simp only [hs]
    rw [pow_succ] at hu
    split
    next h =>
      exact ih hl ((Nat.log2_lt hn).mpr h)
    next h =>
      exact ih ((Nat.le_log2 hn).mpr (not_lt.mp h)) (by omega)

def fastBits (n : ℕ) : ℕ := searchBits (n^8192) 0 18

theorem fastBits_eq (n : ℕ) (hn : 0 < n) (hb : n ≤ 1200000) :
    fastBits n = (n^8192:ℕ).log2 := by
  have hz : n^8192 ≠ 0 := pow_ne_zero _ hn.ne'
  apply searchBits_eq hz (Nat.zero_le _)
  rw [Nat.zero_add,Nat.log2_lt hz]
  exact FourOnesAnalytic.Elementary.power_bound hb (by decide) (by decide)

def bits (n : ℕ) : ℤ :=
  if n ≤ 1200000 then fastBits n else (n^8192 : ℕ).log2

private theorem bits_eq (n : ℕ) (hn : 0 < n) :
    bits n = (((n^8192 : ℕ).log2 : ℕ):ℤ) := by
  unfold bits
  split
  next h => rw [fastBits_eq n hn h]
  next => rfl

def base (n : ℕ) : ℤ := (bits n - bits 200000 - 1) * 100000

def lo (n : ℕ) : ℤ := base n / 8192

def hi (n : ℕ) : ℤ := lo n + 26

theorem width (n : ℕ) : hi n - lo n = 26 := by unfold hi; omega

private theorem bits_interval (n : ℕ) (hn : 0 < n) :
    (bits n:ℝ) ≤ 8192 * logb 2 n ∧ 8192 * logb 2 n < (bits n:ℝ)+1 := by
  have h := FourOnesAnalytic.Elementary.log2_pow_interval n 8192 hn
  rw [Nat.cast_ofNat] at h
  simpa only [bits_eq n hn, Int.cast_natCast] using h

theorem logInterval_all (n : ℕ) (hn : 0<n) :
    ((lo n:ℤ):ℝ)/100000 ≤ Real.logb 2 ((n:ℝ)/200000) ∧
    Real.logb 2 ((n:ℝ)/200000) ≤ ((hi n:ℤ):ℝ)/100000 := by
  obtain ⟨h₁,h₂⟩ := bits_interval n hn
  obtain ⟨h₃,h₄⟩ := bits_interval 200000 (by decide)
  rw [Nat.cast_ofNat] at h₃ h₄
  have hx : lo n * 8192 ≤ base n ∧ base n < (lo n + 1)*8192 := by
    unfold lo
    omega
  have h' : (lo n:ℝ)*8192 ≤ (base n:ℝ) ∧ (base n:ℝ) < ((lo n:ℝ)+1)*8192 := by
    exact_mod_cast hx
  have he : (base n:ℝ) = ((bits n:ℝ) - bits 200000 - 1)*100000 := by
    unfold base
    push_cast
    rfl
  rw [he] at h'
  rw [logb_div (by positivity) (by norm_num), hi, Int.cast_add,Int.cast_ofNat]
  constructor <;> linarith

theorem logInterval (n : ℕ) (hn : 0<n) (_hb : n≤1200000) :
    ((lo n:ℤ):ℝ)/100000 ≤ Real.logb 2 ((n:ℝ)/200000) ∧
    Real.logb 2 ((n:ℝ)/200000) ≤ ((hi n:ℤ):ℝ)/100000 :=
  logInterval_all n hn

end MeshLog
end

section
namespace FourOnesAnalytic.Elementary

open Elem Real

private def searchRBits (n : ℕ) : ℤ :=
  if 0 < n ∧ n ≤ 1200000 then MeshLog.searchBits (n^65536) 0 21 else rBits n

private theorem searchRBits_eq (n : ℕ) : searchRBits n = rBits n := by
  unfold searchRBits
  split
  next h =>
    have hz : n^65536 ≠ 0 := pow_ne_zero _ h.1.ne'
    unfold rBits
    congr 1
    apply MeshLog.searchBits_eq hz (Nat.zero_le _)
    rw [Nat.zero_add,Nat.log2_lt hz]
    exact FourOnesAnalytic.Elementary.power_bound h.2 (by decide) (by decide)
  next => rfl

private def kernelLb (l : List (ℚ × ℚ)) : ℚ :=
  (l.map fun (d,t) =>
    let z := ((searchRBits d.num.toNat:ℚ) - searchRBits d.den)
    t*d*((z + if 0 ≤ t then -1 else 1) / 65536)).sum

private theorem kernelLb_eq (l : List (ℚ × ℚ)) : kernelLb l = lb l := by
  simp only [kernelLb,lb,part,searchRBits_eq]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem numbers_kernel : (∀ s ∈ values, (1:ℚ)/201 ≤ s.1 ∧ s.1 ≤ 3/2) ∧
    balance values = 0 ∧ Elem.norm values ≤ 53 ∧ loss values ≤ 25 ∧ 0.6161 ≤ lb values := by
  rw [← kernelLb_eq]
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem mass_ok_kernel : 0.427 ≤ mass values := by
  have h : (0.6161:ℝ) ≤ lb values := by simpa using Rat.cast_mono (K:=ℝ) numbers_kernel.2.2.2.2
  have g := log_two_gt_d9
  have hh := mul_le_mul_of_nonneg_right h (le_of_lt (log_pos (by norm_num : (1:ℝ)<2)))
  exact le_trans (by linarith : 0.427 ≤ (lb values:ℝ) * log 2)
    (lb_le values (fun v h => lt_of_lt_of_le (by norm_num) (numbers_kernel.1 v h).1))

end FourOnesAnalytic.Elementary
end

section
namespace FourOnes.BB
open FourOnesAnalytic FourOnesAnalytic.Elem

abbrev Weights := List (ℕ × ℤ)

def score (v : Weights) (z : ℕ) : ℤ :=
  (v.map fun (j,t) => t * ((z/j:ℕ):ℤ)).sum

def raw (v : Weights) (s : ℕ) : List (ℚ × ℚ) :=
  v.map fun (j,t) => (170/(j:ℚ),(t:ℚ)/s)

def weights (v : Weights) (s k : ℕ) : List (ℚ × ℚ) :=
  let l := raw v s
  ((1:ℚ)/k, -(k:ℚ)*balance l)::l

def test (v : Weights) (s k : ℕ) : Bool :=
  (List.range (170*k)).all fun z =>
    let u := score v z
    decide (u ≤ 0 ∨ (u ≤ s ∧ (z/17)%2=1 ∧ (z/5)%2=1))

theorem quotient_floor (n p j : ℕ) :
    ⌊(170/(j:ℚ))/(p/n:ℚ)⌋ = ((170*n/p/j:ℕ):ℤ) := by
  have he : (170/(j:ℚ))/(p/n:ℚ) = ((170*n:ℕ):ℚ)/p/j := by
    rw [div_div_eq_mul_div,div_mul_eq_mul_div,div_right_comm]
    push_cast
    rfl
  rw [he,Int.floor_div_natCast,Int.floor_div_natCast,Int.floor_natCast,
    Int.natCast_ediv,Int.natCast_ediv]

theorem raw_spec (v : Weights) (s n p : ℕ) :
    W (raw v s) (p/n) = (score v (170*n/p):ℚ)/s := by
  induction v with
  | nil => simp [W,raw,score]
  | cons a v ih =>
    obtain ⟨j,t⟩ := a
    change (t:ℚ)/s * (⌊(170/(j:ℚ))/(p/n:ℚ)⌋:ℤ) + W (raw v s) (p/n) =
      (((t * ((170*n/p/j:ℕ):ℤ) + score v (170*n/p):ℤ)):ℚ)/s
    rw [quotient_floor,ih,Int.cast_add,Int.cast_mul]
    ring

theorem weights_spec {v : Weights} {s k n p : ℕ} (hn : 0<n) (hp : n<p*k) :
    W (weights v s k) (p/n) = (score v (170*n/p):ℚ)/s := by
  have hp' : 0 < p := Nat.pos_of_mul_pos_right (hn.trans hp)
  have hk : 0 < k := Nat.pos_of_mul_pos_left (hn.trans hp)
  have he : ⌊((1:ℚ)/k)/(p/n:ℚ)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hp
  change (-(k:ℚ)*balance (raw v s)) * (⌊((1:ℚ)/k)/(p/n:ℚ)⌋:ℤ) + W (raw v s) (p/n) = _
  rw [he,Int.cast_zero,mul_zero,zero_add,raw_spec]

theorem half_residue {m p : ℕ} (hp : 0 < p) (h : (2*m/p)%2=1) :
    (p+1)/2 ≤ m%p := by
  by_contra! hsmall
  have he : 2*(m%p)+p*(2*(m/p))=2*m := by
    rw [mul_left_comm p 2,← mul_add,Nat.mod_add_div]
  have hq : 2*m/p=2*(m/p) :=
    ((Nat.div_mod_unique hp).mpr ⟨he,by omega⟩).1
  rw [hq] at h
  omega

private theorem quot17 (n p : ℕ) : 170*n/p/17 = 2*(5*n)/p := by
  rw [Nat.div_div_eq_div_mul,mul_comm p 17,show 170*n=17*(2*(5*n)) by ring,
    Nat.mul_div_mul_left _ _ (by decide : 0<17)]

private theorem quot5 (n p : ℕ) : 170*n/p/5 = 2*(17*n)/p := by
  rw [Nat.div_div_eq_div_mul,mul_comm p 5,show 170*n=5*(2*(17*n)) by ring,
    Nat.mul_div_mul_left _ _ (by decide : 0<5)]

theorem test_ok {v : Weights} {s k n p : ℕ} (h : test v s k = true)
    (hs : 0<s) (hn : 0<n) (hp : n<p*k) (hu : 0 < W (weights v s k) (p/n)) :
    W (weights v s k) (p/n) ≤ 1 ∧ (p+1)/2 ≤ (5*n)%p ∧ (p+1)/2 ≤ (17*n)%p := by
  have hp' : 0 < p := Nat.pos_of_mul_pos_right (hn.trans hp)
  have hz : 170*n/p < 170*k := by
    rw [Nat.div_lt_iff_lt_mul hp',mul_assoc,mul_comm k p]
    exact Nat.mul_lt_mul_of_pos_left hp (by decide)
  simp only [test,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  have hs' : (0:ℚ) < s := by exact_mod_cast hs
  rw [weights_spec hn hp] at hu ⊢
  have hv : 0 < score v (170*n/p) := by
    rw [lt_div_iff₀ hs',zero_mul] at hu
    exact_mod_cast hu
  obtain ⟨hl,h₁,h₂⟩ := (h _ hz).resolve_left (not_le.mpr hv)
  rw [quot17] at h₁
  rw [quot5] at h₂
  exact ⟨(div_le_one hs').mpr (by exact_mod_cast hl),half_residue hp' h₁,half_residue hp' h₂⟩

end FourOnes.BB
end

section
/-! ## Weighted floor sums -/

namespace FourOnes.BB.ScoreKernel

def pos : Weights → ℕ → ℕ
  | [], _ => 0
  | (j,t)::xs, z => if 0<t then Nat.add (Nat.mul t.toNat (Nat.div z j)) (pos xs z)
      else pos xs z

def neg : Weights → ℕ → ℕ
  | [], _ => 0
  | (j,t)::xs, z => if t<0 then Nat.add (Nat.mul (-t).toNat (Nat.div z j)) (neg xs z)
      else neg xs z

theorem bound (v : Weights) {l z r : ℕ} (hl : l ≤ z) (hr : z ≤ r) :
    score v z + neg v l ≤ (pos v r:ℤ) := by
  induction v with
  | nil => simp [score,neg,pos]
  | cons a xs ih =>
    obtain ⟨j,t⟩ := a
    change t*(↑(z/j:ℕ):ℤ) + score xs z + _ ≤ _
    rw [pos,neg]
    change t*(↑(z/j:ℕ):ℤ) + score xs z +
      ↑(if t<0 then (-t).toNat * (l/j) + neg xs l else neg xs l) ≤
      (↑(if 0<t then t.toNat * (r/j) + pos xs r else pos xs r):ℤ)
    rcases lt_trichotomy t 0 with ht|ht|ht
    · rw [if_pos ht,if_neg (not_lt.mpr ht.le),Nat.cast_add,Nat.cast_mul,
        Int.toNat_of_nonneg (neg_nonneg.mpr ht.le)]
      have hm := mul_le_mul_of_nonpos_left
        (show ((l/j:ℕ):ℤ) ≤ (z/j:ℕ) by exact_mod_cast Nat.div_le_div_right hl) ht.le
      linarith only [hm,ih]
    · subst t; simpa using ih
    · rw [if_neg (not_lt.mpr ht.le),if_pos ht,Nat.cast_add,Nat.cast_mul,
        Int.toNat_of_nonneg ht.le]
      have hm := mul_le_mul_of_nonneg_left
        (show ((z/j:ℕ):ℤ) ≤ (r/j:ℕ) by exact_mod_cast Nat.div_le_div_right hr) ht.le
      linarith only [hm,ih]

def blocks (P N : ℕ → ℕ) (s stop : ℕ) : ℕ → List ℕ → Bool
  | l, [] => decide (stop ≤ l)
  | l, r::rs =>
    (decide (P r ≤ N l) ||
     decide (P r ≤ N l+s ∧ l/5%2=1 ∧ l/17%2=1 ∧ r/5=l/5 ∧ r/17=l/17)) &&
      blocks P N s stop (r+1) rs

def Safe (v : Weights) (s lo hi : ℕ) : Prop :=
  ∀ z, lo ≤ z → z < hi →
    score v z ≤ 0 ∨ (score v z ≤ s ∧ z/17%2=1 ∧ z/5%2=1)

theorem checked {v : Weights} {s lo hi : ℕ} {rs : List ℕ}
    (h : blocks (pos v) (neg v) s hi lo rs = true) : Safe v s lo hi := by
  induction rs generalizing lo with
  | nil =>
    simp only [blocks,decide_eq_true_eq] at h
    intro z hz h'
    omega
  | cons r rs ih =>
    simp only [blocks,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    intro z hz h'
    by_cases hr : z ≤ r
    · have hm := bound v hz hr
      rcases h.1 with hh|hh
      · left; omega
      · right; omega
    · exact ih h.2 z (by omega) h'

theorem join {v : Weights} {s lo mid hi : ℕ}
    (h : Safe v s lo mid) (g : Safe v s mid hi) : Safe v s lo hi := by
  intro z hz h'
  exact if h₀ : z < mid then h z hz h₀ else g z (by omega) h'

set_option maxHeartbeats 20000000
set_option maxRecDepth 5000

def PV (z : ℕ) : ℕ :=
  Nat.add (Nat.mul 99999997 (Nat.div z 17)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 25)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 40)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 55)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 60)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 65)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 95)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 102)) <|
  Nat.add (Nat.mul 96841183 (Nat.div z 135)) <|
  Nat.add (Nat.mul 3158810 (Nat.div z 136)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 140)) <|
  Nat.add (Nat.mul 199999997 (Nat.div z 150)) <|
  Nat.add (Nat.mul 45464529 (Nat.div z 155)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 180)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 204)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 210)) <|
  Nat.add (Nat.mul 32850451 (Nat.div z 225)) <|
  Nat.add (Nat.mul 23299508 (Nat.div z 235)) <|
  Nat.add (Nat.mul 86836311 (Nat.div z 240)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 255)) <|
  Nat.add (Nat.mul 89535734 (Nat.div z 260)) <|
  Nat.add (Nat.mul 2775814 (Nat.div z 265)) <|
  Nat.add (Nat.mul 53111123 (Nat.div z 272)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 295)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 335)) <|
  Nat.add (Nat.mul 199999997 (Nat.div z 340)) <|
  Nat.add (Nat.mul 98456645 (Nat.div z 350)) <|
  Nat.add (Nat.mul 1543348 (Nat.div z 355)) <|
  Nat.add (Nat.mul 36250971 (Nat.div z 357)) <|
  Nat.add (Nat.mul 106126079 (Nat.div z 380)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 390)) <|
  Nat.add (Nat.mul 45464529 (Nat.div z 400)) <|
  Nat.add (Nat.mul 15939499 (Nat.div z 435)) <|
  Nat.add (Nat.mul 68722189 (Nat.div z 459)) <|
  Nat.add (Nat.mul 23299508 (Nat.div z 476)) <|
  Nat.add (Nat.mul 45464529 (Nat.div z 480)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 505)) <|
  Nat.add (Nat.mul 7688442 (Nat.div z 530)) <|
  Nat.add (Nat.mul 43730056 (Nat.div z 544)) <|
  Nat.add (Nat.mul 145422678 (Nat.div z 550)) <|
  Nat.add (Nat.mul 292905 (Nat.div z 565)) <|
  Nat.add (Nat.mul 145370904 (Nat.div z 570)) <|
  Nat.add (Nat.mul 10389442 (Nat.div z 575)) <|
  Nat.add (Nat.mul 54479497 (Nat.div z 578)) <|
  Nat.add (Nat.mul 12766746 (Nat.div z 580)) <|
  Nat.add (Nat.mul 13163682 (Nat.div z 595)) <|
  Nat.add (Nat.mul 21379065 (Nat.div z 600)) <|
  Nat.add (Nat.mul 46229012 (Nat.div z 635)) <|
  Nat.add (Nat.mul 32143460 (Nat.div z 646)) <|
  Nat.add (Nat.mul 199676400 (Nat.div z 650)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 735)) <|
  Nat.add (Nat.mul 21212289 (Nat.div z 745)) <|
  Nat.add (Nat.mul 54664841 (Nat.div z 805)) <|
  Nat.add (Nat.mul 58586364 (Nat.div z 820)) <|
  Nat.add (Nat.mul 182297536 (Nat.div z 840)) <|
  Nat.add (Nat.mul 42227331 (Nat.div z 850)) <|
  Nat.add (Nat.mul 98482203 (Nat.div z 860)) <|
  Nat.add (Nat.mul 125266126 (Nat.div z 867)) <|
  Nat.add (Nat.mul 85129246 (Nat.div z 950)) <|
  Nat.add (Nat.mul 53895030 (Nat.div z 986)) <|
  Nat.add (Nat.mul 22461006 (Nat.div z 1145)) <|
  Nat.add (Nat.mul 38879829 (Nat.div z 1160)) <|
  Nat.add (Nat.mul 11412084 (Nat.div z 1185)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 1285)) <|
  Nat.add (Nat.mul 10034711 (Nat.div z 1292)) <|
  Nat.add (Nat.mul 11272088 (Nat.div z 1360)) <|
  Nat.add (Nat.mul 25215865 (Nat.div z 1380)) <|
  Nat.add (Nat.mul 69499840 (Nat.div z 1425)) <|
  Nat.add (Nat.mul 30948490 (Nat.div z 1435)) <|
  Nat.add (Nat.mul 43099368 (Nat.div z 1445)) <|
  Nat.add (Nat.mul 156820866 (Nat.div z 1450)) <|
  Nat.add (Nat.mul 193313 (Nat.div z 1525)) <|
  Nat.add (Nat.mul 4908581 (Nat.div z 1575)) <|
  Nat.add (Nat.mul 51966066 (Nat.div z 1855)) <|
  Nat.add (Nat.mul 3952056 (Nat.div z 1880)) <|
  Nat.add (Nat.mul 18553842 (Nat.div z 1895)) <|
  Nat.add (Nat.mul 12904317 (Nat.div z 2040)) <|
  Nat.add (Nat.mul 55928791 (Nat.div z 2080)) <|
  Nat.add (Nat.mul 56897629 (Nat.div z 2090)) <|
  Nat.add (Nat.mul 182619192 (Nat.div z 2100)) <|
  Nat.add (Nat.mul 39905691 (Nat.div z 2265)) <|
  Nat.add (Nat.mul 809379 (Nat.div z 2305)) <|
  Nat.add (Nat.mul 4635777 (Nat.div z 2350)) <|
  Nat.add (Nat.mul 31596422 (Nat.div z 2370)) <|
  Nat.add (Nat.mul 50774542 (Nat.div z 2885)) <|
  Nat.add (Nat.mul 3158810 (Nat.div z 2970)) <|
  Nat.add (Nat.mul 19840628 (Nat.div z 2975)) <|
  Nat.add (Nat.mul 2110069 (Nat.div z 3075)) <|
  Nat.add (Nat.mul 99999997 (Nat.div z 3085)) <|
  Nat.add (Nat.mul 23299508 (Nat.div z 3094)) <|
  Nat.add (Nat.mul 22316022 (Nat.div z 3100)) <|
  Nat.add (Nat.mul 33525521 (Nat.div z 3140)) <|
  Nat.add (Nat.mul 10785936 (Nat.div z 3390)) <|
  Nat.add (Nat.mul 8853347 (Nat.div z 3405)) <|
  Nat.add (Nat.mul 34172174 (Nat.div z 3585)) <|
  Nat.add (Nat.mul 43620658 (Nat.div z 3595)) <|
  Nat.add (Nat.mul 11896901 (Nat.div z 3604)) <|
  Nat.add (Nat.mul 19521379 (Nat.div z 3610)) <|
  Nat.add (Nat.mul 44779280 (Nat.div z 3630)) <|
  Nat.add (Nat.mul 9674197 (Nat.div z 4743)) <|
  Nat.add (Nat.mul 25396399 (Nat.div z 4745)) <|
  Nat.add (Nat.mul 1060123 (Nat.div z 4960)) <|
  Nat.add (Nat.mul 4429 (Nat.div z 4998)) <|
  Nat.add (Nat.mul 141449345 (Nat.div z 5000)) <|
  Nat.add (Nat.mul 37673000 (Nat.div z 5380)) <|
  Nat.add (Nat.mul 3154260 (Nat.div z 6805)) <|
  Nat.add (Nat.mul 3113778 (Nat.div z 6815)) <|
  Nat.add (Nat.mul 31404563 (Nat.div z 6820)) <|
  Nat.add (Nat.mul 16567598 (Nat.div z 7840)) <|
  Nat.add (Nat.mul 61517611 (Nat.div z 8070)) <|
  Nat.add (Nat.mul 40980191 (Nat.div z 8075)) <|
  Nat.add (Nat.mul 5431415 (Nat.div z 11260)) <|
  Nat.add (Nat.mul 13315 (Nat.div z 11330)) <|
  Nat.add (Nat.mul 74752249 (Nat.div z 13385)) <|
  Nat.add (Nat.mul 22461006 (Nat.div z 17250)) <|
  Nat.add (Nat.mul 50736216 (Nat.div z 17255)) <|
  Nat.add (Nat.mul 12308129 (Nat.div z 17280)) <|
  Nat.add (Nat.mul 53884159 (Nat.div z 17289)) <|
  Nat.add (Nat.mul 34145248 (Nat.div z 17580)) <|
  Nat.add (Nat.mul 14579717 (Nat.div z 17790)) <|
  Nat.add (Nat.mul 56633212 (Nat.div z 28060)) <|
  Nat.add (Nat.mul 72376179 (Nat.div z 28084)) <|
  Nat.add (Nat.mul 258935 (Nat.div z 29852)) <|
  Nat.add (Nat.mul 1980221 (Nat.div z 29890)) 0
def NV (z : ℕ) : ℕ :=
  Nat.add (Nat.mul 100000003 (Nat.div z 20)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 30)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 34)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 50)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 51)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 68)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 75)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 110)) <|
  Nat.add (Nat.mul 13163689 (Nat.div z 119)) <|
  Nat.add (Nat.mul 86836318 (Nat.div z 120)) <|
  Nat.add (Nat.mul 200000003 (Nat.div z 130)) <|
  Nat.add (Nat.mul 45464536 (Nat.div z 160)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 170)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 175)) <|
  Nat.add (Nat.mul 200000003 (Nat.div z 190)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 200)) <|
  Nat.add (Nat.mul 32850458 (Nat.div z 230)) <|
  Nat.add (Nat.mul 10135829 (Nat.div z 238)) <|
  Nat.add (Nat.mul 145422685 (Nat.div z 275)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 280)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 285)) <|
  Nat.add (Nat.mul 48353421 (Nat.div z 289)) <|
  Nat.add (Nat.mul 51646586 (Nat.div z 290)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 300)) <|
  Nat.add (Nat.mul 45464536 (Nat.div z 310)) <|
  Nat.add (Nat.mul 8061202 (Nat.div z 315)) <|
  Nat.add (Nat.mul 12308136 (Nat.div z 320)) <|
  Nat.add (Nat.mul 34166140 (Nat.div z 323)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 325)) <|
  Nat.add (Nat.mul 36250978 (Nat.div z 360)) <|
  Nat.add (Nat.mul 6126086 (Nat.div z 385)) <|
  Nat.add (Nat.mul 51506035 (Nat.div z 405)) <|
  Nat.add (Nat.mul 56269944 (Nat.div z 408)) <|
  Nat.add (Nat.mul 195461229 (Nat.div z 420)) <|
  Nat.add (Nat.mul 42227338 (Nat.div z 425)) <|
  Nat.add (Nat.mul 15939506 (Nat.div z 440)) <|
  Nat.add (Nat.mul 43314721 (Nat.div z 450)) <|
  Nat.add (Nat.mul 89535741 (Nat.div z 455)) <|
  Nat.add (Nat.mul 4635784 (Nat.div z 470)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 475)) <|
  Nat.add (Nat.mul 46104970 (Nat.div z 490)) <|
  Nat.add (Nat.mul 53895037 (Nat.div z 493)) <|
  Nat.add (Nat.mul 96841190 (Nat.div z 540)) <|
  Nat.add (Nat.mul 23299515 (Nat.div z 590)) <|
  Nat.add (Nat.mul 2059568 (Nat.div z 605)) <|
  Nat.add (Nat.mul 32483193 (Nat.div z 610)) <|
  Nat.add (Nat.mul 9674204 (Nat.div z 612)) <|
  Nat.add (Nat.mul 16126940 (Nat.div z 615)) <|
  Nat.add (Nat.mul 66137668 (Nat.div z 630)) <|
  Nat.add (Nat.mul 89262698 (Nat.div z 670)) <|
  Nat.add (Nat.mul 26539031 (Nat.div z 675)) <|
  Nat.add (Nat.mul 103158817 (Nat.div z 680)) <|
  Nat.add (Nat.mul 6552141 (Nat.div z 697)) <|
  Nat.add (Nat.mul 3998268 (Nat.div z 700)) <|
  Nat.add (Nat.mul 42352799 (Nat.div z 705)) <|
  Nat.add (Nat.mul 48791934 (Nat.div z 710)) <|
  Nat.add (Nat.mul 12955900 (Nat.div z 714)) <|
  Nat.add (Nat.mul 88749499 (Nat.div z 715)) <|
  Nat.add (Nat.mul 63749029 (Nat.div z 720)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 725)) <|
  Nat.add (Nat.mul 100000003 (Nat.div z 731)) <|
  Nat.add (Nat.mul 21212296 (Nat.div z 770)) <|
  Nat.add (Nat.mul 45464536 (Nat.div z 775)) <|
  Nat.add (Nat.mul 89535741 (Nat.div z 780)) <|
  Nat.add (Nat.mul 2775821 (Nat.div z 795)) <|
  Nat.add (Nat.mul 13284077 (Nat.div z 901)) <|
  Nat.add (Nat.mul 12361386 (Nat.div z 905)) <|
  Nat.add (Nat.mul 39864079 (Nat.div z 918)) <|
  Nat.add (Nat.mul 40149269 (Nat.div z 1005)) <|
  Nat.add (Nat.mul 69798070 (Nat.div z 1020)) <|
  Nat.add (Nat.mul 67149549 (Nat.div z 1037)) <|
  Nat.add (Nat.mul 9701951 (Nat.div z 1045)) <|
  Nat.add (Nat.mul 198456652 (Nat.div z 1050)) <|
  Nat.add (Nat.mul 12007617 (Nat.div z 1075)) <|
  Nat.add (Nat.mul 45464536 (Nat.div z 1088)) <|
  Nat.add (Nat.mul 39175825 (Nat.div z 1125)) <|
  Nat.add (Nat.mul 30339915 (Nat.div z 1265)) <|
  Nat.add (Nat.mul 46229019 (Nat.div z 1270)) <|
  Nat.add (Nat.mul 65667553 (Nat.div z 1670)) <|
  Nat.add (Nat.mul 11032943 (Nat.div z 1675)) <|
  Nat.add (Nat.mul 86836318 (Nat.div z 1680)) <|
  Nat.add (Nat.mul 131392215 (Nat.div z 1734)) <|
  Nat.add (Nat.mul 8481397 (Nat.div z 1740)) <|
  Nat.add (Nat.mul 91299574 (Nat.div z 1755)) <|
  Nat.add (Nat.mul 11172509 (Nat.div z 1760)) <|
  Nat.add (Nat.mul 17653632 (Nat.div z 1785)) <|
  Nat.add (Nat.mul 60122501 (Nat.div z 1815)) <|
  Nat.add (Nat.mul 14719817 (Nat.div z 1836)) <|
  Nat.add (Nat.mul 23003526 (Nat.div z 1840)) <|
  Nat.add (Nat.mul 22519827 (Nat.div z 2250)) <|
  Nat.add (Nat.mul 49641477 (Nat.div z 2580)) <|
  Nat.add (Nat.mul 90383102 (Nat.div z 2590)) <|
  Nat.add (Nat.mul 120892200 (Nat.div z 2655)) <|
  Nat.add (Nat.mul 6126086 (Nat.div z 2660)) <|
  Nat.add (Nat.mul 26158697 (Nat.div z 2755)) <|
  Nat.add (Nat.mul 2370289 (Nat.div z 2770)) <|
  Nat.add (Nat.mul 3158817 (Nat.div z 2771)) <|
  Nat.add (Nat.mul 1983086 (Nat.div z 4185)) <|
  Nat.add (Nat.mul 39680646 (Nat.div z 4285)) <|
  Nat.add (Nat.mul 152348990 (Nat.div z 4355)) <|
  Nat.add (Nat.mul 292912 (Nat.div z 4520)) <|
  Nat.add (Nat.mul 62316438 (Nat.div z 4525)) <|
  Nat.add (Nat.mul 380000000 (Nat.div z 34000)) 0

theorem checkPart {v : Weights} (hp : pos v = PV) (hn : neg v = NV)
    (l r : ℕ) (rs : List ℕ) (h : blocks PV NV 100000000 r l rs = true) :
    Safe v 100000000 l r := by
  apply checked (rs:=rs)
  rwa [hp,hn]

private def endpoints0 : List ℕ := [
    16,19,24,29,33,39,49,50,54,59,64,67,74,79,84,89,
    94,99,101,109,118,119,124,129,134,135,139,149,152,154,159,164,
    169,174,179,186,189,194,199,203,209,219,224,229,234,237,239,249,
    254,259,269,271,274,279,284,288,289,294,299,305,309,319,322,324,
    329,334,339,349,356,359,373,374,379,384,389,399,404,407,419,424,
    434,439,441,449,454,458,459,469,474,475,479,492,494,499,504,509,
    519,524,539,543,549,559,560,564,569,577,584,589,594,599,604,609,
    611,619,628,629,634,639,645,649,659,664,669,674,679,696,699,713,
    714,719,724,730,734,739,744,747,749,759,764,769,774,779,781,794,
    798,799,804,809,815,819,824,832,839,844,849,854,859,866,869,874,
    879,883,899,900,909,917,924,934,939,944,949,951,959,974,989,1009,
    1019,1039,1044,1049,1053,1059,1070,1074,1079,1084,1087,1099,1104,1109,1119,1121,
    1124,1138,1139,1144,1149,1154,1155,1159,1169,1174,1179,1184,1189,1199,1209,1214,
    1219,1223,1234,1239,1249,1257,1259,1264,1269,1274,1279,1284,1289,1291,1299,1308,
    1319,1325,1329,1342,1349,1359,1364,1374,1376,1379,1393,1399,1410,1424,1427,1439,
    1461,1479,1495,1499,1519,1524,1529,1539,1546,1549,1559,1563,1580,1599,1619,1631,
    1648,1649,1665,1674,1679,1682,1689,1699,1709,1719,1724,1733,1739,1749,1754,1759,
    1767,1769,1784,1799,1804,1814,1818,1819,1824,1829,1835,1839,1849,1854,1859,1869,
    1879,1886,1889,1894,1899,1903,1919,1924,1937,1949,1954,1959,1971,1979,1988,1994,
    1999,2005,2009,2019,2022,2024,2029,2034,2039,2049,2056,2059,2064,2069,2073,2079,
    2089,2090,2099,2119,2141,2158,2159,2175,2199,2234,2249,2279,2311,2339,2359,2374,
    2379,2399,2413,2419,2429,2439,2447,2449,2459,2469,2479,2499,2519,2549,2566,2579,
    2583,2599,2600,2617,2634,2639,2651,2659,2679,2685,2694,2699,2702,2719,2729,2736,
    2749,2753,2754,2759,2770,2774,2787,2799,2804,2819,2824,2834,2838,2839,2849,2855,
    2859,2874,2879,2884,2889,2899,2906,2919,2924,2939,2949,2957,2959,2969,2974,2979]
private def bound0 : PLift (blocks PV NV 100000000 2980 0 endpoints0 = true) :=
  ⟨by decide +kernel⟩
private theorem block0 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 0 2980 := checkPart hp hn 0 2980 endpoints0 bound0.down

private def endpoints1 : List ℕ := [
    2989,2991,2999,3024,3039,3059,3074,3076,3079,3084,3089,3093,3099,3110,3119,3124,
    3127,3134,3139,3144,3149,3161,3178,3179,3184,3189,3195,3199,3219,3229,3244,3249,
    3263,3280,3299,3314,3319,3324,3331,3349,3359,3374,3379,3399,3419,3439,3449,3464,
    3467,3479,3484,3499,3501,3509,3518,3519,3524,3535,3539,3549,3559,3564,3569,3574,
    3586,3594,3599,3603,3609,3624,3639,3671,3699,3722,3749,3774,3790,3799,3824,3849,
    3875,3899,3909,3919,3926,3943,3959,3977,3989,3999,4019,4039,4049,4074,4079,4094,
    4096,4099,4113,4124,4130,4139,4147,4159,4174,4179,4181,4184,4198,4199,4215,4224,
    4234,4249,4274,4283,4299,4319,4334,4339,4349,4351,4354,4359,4368,4369,4374,4379,
    4385,4399,4419,4439,4454,4470,4479,4487,4499,4504,4509,4519,4521,4524,4529,4538,
    4544,4549,4559,4574,4579,4589,4599,4614,4619,4623,4639,4640,4649,4657,4674,4679,
    4689,4691,4699,4708,4709,4719,4724,4725,4729,4739,4742,4744,4749,4759,4776,4784,
    4793,4799,4809,4824,4827,4829,4839,4844,4849,4859,4861,4874,4878,4879,4894,4895,
    4899,4912,4919,4924,4929,4939,4949,4963,4994,4997,4999,5004,5014,5024,5034,5039,
    5049,5059,5069,5099,5119,5129,5139,5149,5150,5159,5167,5169,5174,5179,5199,5201,
    5219,5224,5235,5249,5264,5279,5303,5319,5337,5354,5374,5399,5424,5444,5459,5507,
    5549,5599,5643,5699,5719,5759,5779,5804,5830,5849,5879,5898,5914,5919,5939,5949,
    5979,5999,6019,6034,6044,6049,6051,6059,6068,6074,6079,6085,6089,6099,6104,6109,
    6119,6124,6136,6149,6159,6170,6174,6179,6187,6199,6209,6221,6238,6239,6249,6255,
    6269,6279,6299,6323,6324,6344,6354,6357,6359,6369,6374,6391,6424,6439,6449,6459,
    6479,6499,6524,6527,6544,6559,6564,6574,6578,6579,6595,6599,6624,6629,6646,6649,
    6659,6664,6679,6699,6719,6731,6749,6759,6765,6779,6782,6794,6799,6816,6819,6824,
    6839,6859,6874,6884,6889,6899,6918,6924,6929,6935,6952,6959,6969,6974,6984,6986,
    6999,7019,7037,7049,7071,7079,7088,7094,7099,7109,7122,7124,7139,7149,7156,7159,
    7169,7173,7174,7189,7190,7199,7207,7219,7224,7229,7239,7241,7249,7258,7259,7275,
    7279,7299,7319,7343,7349,7369,7379,7394,7399,7409,7424,7439,7449,7474,7479,7499]
private def bound1 : PLift (blocks PV NV 100000000 7500 2980 endpoints1 = true) :=
  ⟨by decide +kernel⟩
private theorem block1 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 2980 7500 := checkPart hp hn 2980 7500 endpoints1 bound1.down

private def endpoints2 : List ℕ := [
    7524,7539,7559,7581,7599,7624,7649,7669,7679,7694,7699,7709,7719,7734,7739,7749,
    7751,7754,7759,7768,7769,7774,7779,7785,7789,7799,7802,7809,7819,7829,7839,7853,
    7864,7874,7884,7887,7899,7919,7924,7929,7949,7955,7964,7972,7974,7979,7989,7999,
    8023,8039,8059,8084,8099,8124,8149,8159,8189,8214,8239,8249,8261,8274,8279,8295,
    8312,8319,8339,8359,8374,8397,8399,8424,8439,8449,8459,8465,8474,8499,8519,8539,
    8549,8567,8579,8599,8618,8635,8639,8652,8669,8679,8689,8699,8703,8709,8737,8749,
    8771,8799,8822,8839,8873,8890,8907,8924,8949,8974,8994,8999,9029,9059,9089,9099,
    9119,9149,9179,9196,9199,9213,9219,9224,9229,9239,9249,9274,9281,9298,9299,9314,
    9324,9349,9359,9383,9419,9449,9479,9499,9519,9554,9587,9599,9621,9638,9659,9684,
    9689,9719,9740,9749,9774,9784,9791,9799,9825,9839,9849,9859,9874,9879,9893,9899,
    9910,9919,9924,9927,9939,9944,9949,9954,9959,9961,9974,9989,9995,9999,10009,10029,
    10049,10069,10079,10099,10119,10139,10159,10199,10239,10259,10284,10304,10324,10335,10349,10359,
    10384,10399,10403,10420,10437,10439,10449,10464,10474,10499,10505,10522,10524,10529,10539,10556,
    10559,10574,10594,10604,10607,10619,10624,10639,10641,10649,10658,10659,10669,10674,10675,10679,
    10699,10709,10724,10749,10779,10799,10828,10839,10854,10879,10919,10949,10981,10999,11019,11049,
    11083,11109,11119,11149,11159,11174,11179,11199,11219,11239,11244,11249,11253,11259,11270,11274,
    11279,11287,11304,11309,11321,11324,11329,11338,11339,11355,11374,11399,11429,11457,11479,11504,
    11519,11525,11549,11559,11576,11593,11604,11619,11627,11639,11649,11659,11674,11679,11695,11699,
    11724,11729,11749,11759,11763,11769,11774,11779,11797,11799,11824,11831,11849,11879,11899,11933,
    11949,11959,11969,11999,12024,12035,12044,12052,12059,12064,12069,12074,12079,12086,12089,12099,
    12119,12137,12149,12154,12159,12171,12179,12199,12219,12239,12254,12274,12284,12299,12319,12341,
    12358,12389,12419,12444,12479,12511,12539,12549,12559,12574,12579,12596,12599,12613,12630,12639,
    12647,12649,12674,12684,12689,12699,12715,12724,12729,12739,12749,12766,12779,12799,12817,12824,
    12849,12851,12869,12885,12899,12919,12936,12953,12959,12987,12999,13019,13038,13039,13049,13055,
    13064,13074,13079,13089,13099,13109,13124,13144,13159,13194,13199,13229,13254,13259,13274,13279]
private def bound2 : PLift (blocks PV NV 100000000 13280 7500 endpoints2 = true) :=
  ⟨by decide +kernel⟩
private theorem block2 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 7500 13280 := checkPart hp hn 7500 13280 endpoints2 bound2.down

private def endpoints3 : List ℕ := [
    13293,13299,13310,13319,13327,13344,13349,13361,13374,13378,13379,13384,13389,13394,13395,13399,
    13424,13439,13463,13489,13514,13549,13584,13616,13649,13679,13718,13735,13752,13769,13786,13799,
    13839,13864,13871,13909,13939,13964,13979,14007,14039,14075,14119,14159,14189,14234,14249,14279,
    14299,14349,14399,14424,14439,14449,14466,14479,14483,14494,14499,14517,14519,14534,14549,14559,
    14579,14602,14619,14636,14670,14687,14699,14724,14739,14759,14789,14819,14840,14849,14874,14879,
    14891,14908,14914,14919,14924,14925,14939,14942,14949,14959,14976,14979,14984,14993,14999,15009,
    15014,15024,15027,15039,15044,15049,15059,15069,15074,15078,15079,15095,15104,15119,15129,15149,
    15163,15179,15197,15199,15224,15248,15279,15299,15324,15333,15339,15349,15350,15359,15367,15384,
    15389,15399,15419,15435,15449,15454,15469,15479,15499,15503,15519,15534,15537,15539,15554,15571,
    15579,15599,15605,15622,15639,15654,15656,15659,15673,15674,15679,15699,15707,15724,15729,15749,
    15775,15799,15824,15839,15864,15899,15924,15949,15959,15989,16019,16049,16064,16079,16098,16099,
    16114,16115,16119,16124,16134,16139,16149,16159,16169,16174,16179,16183,16199,16217,16224,16239,
    16249,16259,16279,16319,16339,16349,16370,16379,16399,16421,16438,16439,16449,16469,16479,16499,
    16519,16524,16540,16559,16584,16599,16625,16649,16664,16679,16704,16719,16727,16739,16759,16769,
    16778,16799,16829,16863,16894,16899,16919,16931,16948,16949,16964,16974,16982,16999,17009,17024,
    17033,17049,17079,17099,17109,17118,17119,17124,17129,17135,17144,17149,17154,17159,17169,17186,
    17199,17214,17219,17224,17237,17239,17249,17254,17259,17269,17271,17279,17288,17289,17309,17324,
    17339,17359,17374,17384,17399,17414,17419,17439,17441,17459,17475,17479,17492,17499,17519,17543,
    17549,17574,17577,17579,17594,17599,17611,17628,17639,17649,17669,17679,17699,17719,17747,17759,
    17774,17779,17781,17789,17798,17799,17815,17819,17849,17866,17874,17883,17919,17939,17954,17985,
    17999,18019,18039,18049,18059,18087,18104,18134,18149,18172,18189,18199,18223,18239,18257,18274,
    18299,18329,18359,18376,18399,18424,18449,18478,18479,18509,18524,18549,18563,18589,18599,18631,
    18665,18699,18719,18749,18764,18767,18779,18784,18799,18801,18809,18818,18824,18839,18849,18869,
    18886,18899,18909,18919,18920,18924,18929,18937,18949,18959,18971,18974,18979,18999,19022,19039,
    19049,19073,19079,19094,19099,19109,19124,19141,19169,19175,19189,19194,19199,19209,19224,19239]
private def bound3 : PLift (blocks PV NV 100000000 19240 13280 endpoints3 = true) :=
  ⟨by decide +kernel⟩
private theorem block3 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 13280 19240 := checkPart hp hn 13280 19240 endpoints3 bound3.down

private def endpoints4 : List ℕ := [
    19249,19274,19277,19284,19299,19304,19311,19319,19328,19344,19345,19349,19359,19369,19379,19396,
    19399,19413,19424,19434,19439,19459,19474,19481,19499,19515,19524,19532,19549,19569,19583,19617,
    19634,19651,19679,19694,19702,19719,19739,19759,19779,19787,19799,19838,19849,19855,19872,19879,
    19889,19919,19940,19949,19974,19979,19991,19999,20019,20039,20059,20084,20099,20124,20127,20139,
    20149,20159,20194,20195,20212,20229,20239,20249,20279,20299,20329,20348,20359,20384,20399,20404,
    20409,20416,20419,20424,20433,20439,20444,20449,20450,20459,20467,20479,20514,20519,20539,20559,
    20579,20603,20624,20639,20654,20669,20674,20679,20699,20705,20709,20719,20734,20739,20759,20774,
    20789,20799,20807,20824,20849,20864,20875,20879,20899,20909,20924,20926,20929,20943,20954,20959,
    20960,20974,20977,20994,20999,21009,21011,21024,21039,21049,21059,21074,21079,21096,21113,21119,
    21147,21149,21174,21189,21209,21224,21239,21266,21279,21299,21319,21339,21351,21374,21399,21419,
    21449,21470,21499,21521,21539,21559,21579,21599,21623,21644,21657,21659,21674,21679,21691,21699,
    21714,21719,21725,21742,21749,21754,21759,21774,21776,21779,21793,21799,21824,21827,21839,21844,
    21849,21861,21874,21889,21899,21929,21949,21959,21974,21999,22031,22048,22049,22079,22099,22119,
    22133,22139,22150,22159,22164,22167,22174,22184,22199,22219,22224,22229,22235,22252,22259,22274,
    22299,22319,22337,22359,22384,22399,22419,22439,22474,22494,22499,22524,22541,22554,22559,22575,
    22604,22619,22649,22679,22719,22749,22779,22799,22824,22847,22864,22879,22899,22932,22949,22974,
    22983,22999,23024,23044,23068,23084,23099,23119,23139,23153,23159,23179,23199,23219,23238,23239,
    23249,23255,23272,23279,23304,23319,23340,23359,23374,23399,23439,23459,23484,23493,23510,23519,
    23527,23539,23549,23559,23574,23579,23594,23595,23599,23624,23646,23659,23679,23699,23724,23734,
    23749,23759,23779,23799,23839,23850,23867,23879,23899,23919,23939,23974,23999,24037,24059,24079,
    24119,24144,24173,24199,24224,24254,24275,24299,24319,24359,24399,24439,24474,24479,24499,24509,
    24529,24549,24569,24599,24634,24649,24683,24699,24724,24749,24764,24779,24785,24789,24794,24799,
    24804,24809,24819,24829,24839,24853,24884,24894,24914,24938,24959,24974,24989,24999,25019,25023,
    25024,25049,25074,25079,25091,25109,25124,25139,25149,25159,25174,25189,25193,25199,25224,25239,
    25249,25259,25264,25269,25278,25279,25284,25289,25295,25299,25319,25339,25349,25359,25363,25369]
private def bound4 : PLift (blocks PV NV 100000000 25370 19240 endpoints4 = true) :=
  ⟨by decide +kernel⟩
private theorem block4 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 19240 25370 := checkPart hp hn 19240 25370 endpoints4 bound4.down

private def endpoints5 : List ℕ := [
    25374,25379,25397,25399,25409,25414,25419,25424,25431,25439,25448,25449,25459,25465,25474,25479,
    25499,25516,25519,25524,25529,25533,25544,25549,25550,25554,25559,25567,25574,25584,25599,25618,
    25624,25649,25674,25686,25703,25724,25739,25754,25759,25774,25794,25799,25805,25822,25824,25829,
    25839,25849,25856,25859,25873,25879,25899,25907,25919,25934,25949,25959,25974,25975,25992,25999,
    26009,26024,26029,26039,26049,26060,26069,26077,26094,26099,26111,26119,26124,26128,26129,26159,
    26179,26199,26219,26239,26247,26249,26259,26264,26274,26279,26281,26289,26298,26299,26314,26315,
    26319,26324,26339,26349,26374,26389,26399,26439,26459,26504,26519,26559,26599,26639,26659,26694,
    26719,26740,26769,26779,26799,26839,26859,26879,26899,26910,26927,26949,26974,26995,26999,27039,
    27074,27114,27131,27149,27169,27199,27239,27279,27299,27335,27359,27374,27399,27434,27444,27454,
    27474,27494,27505,27539,27549,27559,27574,27590,27599,27609,27639,27649,27674,27679,27699,27719,
    27743,27759,27774,27777,27794,27804,27819,27834,27839,27849,27879,27896,27899,27919,27929,27930,
    27939,27947,27949,27959,27974,27981,27998,27999,28015,28024,28032,28039,28049,28054,28059,28074,
    28079,28083,28099,28104,28119,28134,28139,28151,28168,28185,28199,28214,28239,28259,28274,28287,
    28309,28321,28349,28374,28389,28419,28439,28469,28491,28499,28542,28559,28599,28619,28644,28654,
    28664,28678,28679,28689,28699,28712,28729,28759,28774,28794,28799,28814,28819,28831,28839,28849,
    28859,28865,28874,28879,28899,28916,28919,28929,28949,28967,28979,28984,28989,28999,29001,29018,
    29024,29039,29054,29069,29094,29099,29119,29144,29159,29174,29199,29209,29224,29239,29249,29259,
    29279,29294,29299,29314,29324,29339,29349,29358,29359,29369,29375,29379,29399,29424,29439,29449,
    29477,29499,29519,29549,29564,29574,29579,29596,29599,29613,29630,29639,29649,29679,29698,29699,
    29715,29724,29734,29749,29759,29774,29784,29800,29819,29834,29839,29849,29851,29864,29874,29879,
    29885,29889,29899,29914,29919,29924,29949,29964,29974,29987,29999,30019,30029,30055,30079,30094,
    30104,30119,30124,30134,30139,30149,30159,30179,30191,30199,30209,30224,30239,30249,30274,30299,
    30327,30344,30354,30359,30374,30379,30395,30399,30419,30429,30446,30449,30463,30479,30484,30497,
    30509,30519,30524,30539,30549,30579,30599,30644,30659,30679,30701,30744,30769,30779,30799,30809,
    30839,30854,30871,30888,30899,30914,30924,30939,30959,30973,30990,31004,31007,31024,31049,31069]
private def bound5 : PLift (blocks PV NV 100000000 31070 25370 endpoints5 = true) :=
  ⟨by decide +kernel⟩
private theorem block5 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 25370 31070 := checkPart hp hn 25370 31070 endpoints5 bound5.down

private def endpoints6 : List ℕ := [
    31079,31124,31154,31177,31199,31211,31239,31259,31274,31279,31296,31299,31309,31313,31319,31324,
    31329,31347,31349,31364,31381,31398,31399,31415,31432,31439,31449,31459,31483,31499,31524,31549,
    31559,31589,31619,31639,31654,31679,31719,31734,31759,31789,31806,31824,31849,31859,31891,31914,
    31919,31949,31959,31979,31999,32027,32049,32078,32095,32099,32119,32129,32154,32159,32174,32199,
    32231,32249,32279,32299,32319,32339,32367,32384,32399,32424,32435,32449,32459,32474,32479,32489,
    32499,32519,32537,32549,32564,32574,32579,32588,32594,32599,32614,32622,32624,32639,32669,32679,
    32694,32699,32707,32724,32741,32759,32774,32799,32826,32843,32860,32879,32899,32939,32959,32979,
    32999,33030,33047,33059,33079,33099,33119,33149,33166,33174,33179,33183,33199,33200,33209,33217,
    33224,33239,33249,33268,33279,33299,33319,33344,33353,33369,33387,33399,33419,33439,33455,33479,
    33499,33523,33539,33549,33559,33591,33599,33624,33629,33659,33674,33710,33727,33749,33769,33795,
    33799,33812,33824,33839,33863,33879,33899,33914,33924,33929,33934,33948,33949,33959,33965,33974,
    33982,33989,33999,34019,34050,34067,34099,34124,34159,34199,34249,34279,34319,34349,34379,34399,
    34424,34439,34458,34479,34499,34524,34544,34559,34579,34614,34644,34649,34679,34709,34724,34747,
    34769,34799,34829,34849,34874,34900,34934,34959,34985,35019,35049,35087,35099,35149,35189,35229,
    35274,35279,35324,35349,35359,35399,35427,35459,35479,35495,35519,35529,35554,35580,35614,35631,
    35649,35699,35749,35774,35814,35839,35859,35879,35909,35949,35971,35999,36022,36039,36073,36099,
    36119,36141,36159,36179,36199,36224,36249,36269,36299,36328,36354,36362,36379,36399,36413,36439,
    36449,36464,36479,36481,36498,36499,36514,36515,36519,36524,36529,36539,36549,36574,36599,36639,
    36659,36699,36719,36749,36794,36839,36872,36919,36959,37008,37049,37079,37119,37127,37169,37195,
    37212,37239,37263,37297,37331,37374,37399,37439,37484,37518,37535,37569,37603,37634,37654,37674,
    37699,37722,37739,37759,37774,37799,37824,37839,37854,37874,37892,37909,37926,37943,37949,37960,
    37979,37999,38011,38039,38059,38079,38099,38124,38147,38159,38181,38189,38215,38219,38249,38284,
    38334,38349,38368,38389,38399,38429,38470,38487,38519,38549,38555,38572,38599,38623,38639,38674,
    38699,38739,38759,38804,38849,38879,38929,38963,38999,39044,39064,39099,39139,39167,39199,39239,
    39269,39319,39349,39388,39424,39456,39479,39519,39554,39592,39599,39649,39689,39719,39764,39779]
private def bound6 : PLift (blocks PV NV 100000000 39780 31070 endpoints6 = true) :=
  ⟨by decide +kernel⟩
private theorem block6 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 31070 39780 := checkPart hp hn 31070 39780 endpoints6 bound6.down

private def endpoints7 : List ℕ := [
    39824,39849,39881,39899,39929,39959,39994,40024,40049,40085,40119,40149,40179,40199,40239,40259,
    40289,40306,40319,40349,40374,40391,40414,40424,40439,40459,40479,40499,40544,40559,40589,40599,
    40629,40649,40674,40697,40714,40739,40765,40799,40824,40849,40867,40884,40901,40919,40949,40999,
    41029,41039,41074,41099,41124,41139,41159,41174,41199,41209,41229,41249,41275,41292,41299,41309,
    41324,41339,41359,41384,41399,41411,41419,41439,41459,41474,41513,41547,41579,41599,41615,41649,
    41699,41734,41759,41799,41824,41853,41874,41887,41904,41921,41939,41964,41989,41999,42040,42074,
    42119,42149,42179,42209,42239,42274,42299,42329,42359,42397,42431,42469,42482,42514,42544,42569,
    42599,42639,42674,42699,42724,42749,42774,42799,42839,42879,42899,42939,42959,42992,43019,43043,
    43060,43089,43111,43129,43159,43196,43199,43239,43274,43315,43349,43383,43400,43434,43449,43469,
    43499,43519,43549,43559,43599,43624,43655,43679,43699,43739,43779,43799,43849,43864,43889,43924,
    43949,43978,43999,44039,44069,44099,44144,44165,44199,44239,44267,44279,44329,44374,44399,44449,
    44459,44494,44519,44544,44549,44573,44589,44607,44639,44674,44699,44726,44759,44799,44839,44849,
    44879,44919,44939,44949,44979,44999,45029,45049,45083,45109,45134,45151,45185,45219,45239,45274,
    45299,45324,45359,45409,45457,45499,45559,45599,45639,45674,45704,45729,45759,45797,45839,45894,
    45899,45954,45984,46019,46059,46099,46149,46199,46249,46290,46319,46349,46359,46374,46375,46392,
    46399,46409,46426,46439,46454,46474,46499,46524,46545,46559,46584,46613,46630,46649,46679,46715,
    46739,46749,46783,46799,46824,46849,46864,46899,46919,46949,46979,47004,47024,47039,47074,47114,
    47134,47179,47214,47249,47293,47319,47354,47399,47449,47494,47519,47559,47579,47599,47644,47684,
    47699,47735,47759,47789,47837,47849,47879,47924,47949,47974,47999,48041,48069,48099,48143,48174,
    48194,48229,48259,48299,48354,48379,48415,48449,48479,48509,48551,48585,48599,48619,48653,48687,
    48719,48749,48779,48806,48839,48879,48909,48949,48959,48999,49019,49061,49112,49139,49199,49244,
    49279,49319,49359,49399,49439,49489,49499,49529,49559,49579,49599,49639,49674,49699,49724,49774,
    49799,49859,49911,49949,49979,50019,50047,50049,50098,50114,50149,50159,50183,50219,50249,50274,
    50285,50309,50324,50349,50379,50399,50439,50479,50519,50549,50584,50599,50639,50676,50699,50727,
    50739,50749,50759,50778,50795,50819,50846,50874,50897,50924,50959,50999,51039,51084,51109,51149]
private def bound7 : PLift (blocks PV NV 100000000 51150 39780 endpoints7 = true) :=
  ⟨by decide +kernel⟩
private theorem block7 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 39780 51150 := checkPart hp hn 39780 51150 endpoints7 bound7.down

private def endpoints8 : List ℕ := [
    51199,51229,51254,51299,51329,51349,51373,51399,51414,51434,51449,51479,51519,51560,51599,51628,
    51659,51679,51713,51749,51798,51815,51849,51899,51951,51999,52024,52059,52079,52121,52149,52189,
    52199,52234,52249,52259,52308,52342,52359,52404,52439,52479,52499,52529,52559,52594,52629,52649,
    52699,52739,52779,52799,52835,52854,52869,52886,52909,52919,52949,52979,53009,53039,53090,53104,
    53129,53169,53199,53243,53279,53299,53324,53345,53362,53389,53404,53447,53481,53524,53549,53579,
    53617,53649,53685,53719,53759,53804,53849,53874,53899,53939,53959,53999,54039,54059,54079,54119,
    54149,54178,54179,54209,54239,54269,54299,54339,54389,54404,54449,54484,54534,54559,54599,54624,
    54664,54674,54719,54739,54773,54799,54824,54859,54879,54899,54924,54949,54977,54999,55028,55054,
    55079,55099,55124,55164,55199,55229,55249,55274,55283,55299,55324,55334,55349,55368,55379,55385,
    55399,55419,55439,55474,55487,55499,55524,55549,55572,55589,55619,55640,55649,55679,55708,55742,
    55759,55793,55799,55844,55874,55899,55949,55980,55999,56039,56069,56099,56139,56159,56199,56224,
    56249,56279,56319,56354,56399,56429,56459,56507,56524,56549,56564,56575,56592,56594,56599,56609,
    56619,56626,56639,56643,56649,56660,56677,56679,56699,56711,56724,56744,56759,56779,56809,56839,
    56864,56879,56915,56934,56939,56959,56983,56999,57039,57069,57104,57119,57149,57174,57189,57199,
    57229,57255,57284,57319,57339,57374,57399,57425,57459,57479,57519,57529,57561,57584,57599,57639,
    57664,57697,57719,57749,57782,57799,57833,57849,57879,57901,57935,57959,57999,58049,58079,58109,
    58139,58159,58173,58174,58184,58189,58190,58199,58219,58239,58244,58258,58259,58275,58292,58304,
    58319,58349,58379,58409,58439,58479,58499,58524,58559,58589,58619,58649,58684,58717,58751,58799,
    58824,58853,58887,58904,58949,58959,58994,59014,59039,59074,59089,59099,59125,59149,59159,59199,
    59227,59261,59279,59295,59324,59349,59364,59399,59439,59469,59499,59533,59549,59567,59584,59599,
    59604,59618,59624,59639,59669,59699,59737,59759,59788,59799,59829,59839,59849,59884,59919,59939,
    59964,59992,59999,60029,60059,60111,60139,60174,60189,60224,60269,60299,60332,60366,60394,60419,
    60449,60479,60499,60519,60553,60587,60599,60621,60644,60659,60689,60706,60719,60749,60774,60799,
    60839,60893,60899,60944,60969,60999,61046,61064,61099,61139,61174,61199,61233,61267,61294,61319,
    61349,61369,61403,61439,61488,61505,61549,61559,61599,61619,61649,61679,61699,61709,61739,61749]
private def bound8 : PLift (blocks PV NV 100000000 61750 51150 endpoints8 = true) :=
  ⟨by decide +kernel⟩
private theorem block8 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 51150 61750 := checkPart hp hn 51150 61750 endpoints8 bound8.down

private def endpoints9 : List ℕ := [
    61774,61799,61829,61849,61879,61919,61949,61979,61999,62015,62039,62066,62099,62124,62139,62159,
    62219,62259,62299,62324,62359,62399,62439,62474,62519,62559,62599,62639,62674,62699,62729,62774,
    62799,62831,62859,62879,62899,62919,62949,62979,62999,63035,63052,63079,63119,63139,63154,63174,
    63179,63205,63239,63256,63279,63304,63324,63358,63374,63414,63439,63449,63479,63524,63569,63599,
    63647,63679,63699,63744,63766,63799,63839,63879,63902,63936,63959,63989,64014,64024,64049,64074,
    64089,64124,64157,64199,64249,64259,64319,64349,64399,64446,64497,64529,64565,64599,64649,64679,
    64734,64749,64789,64799,64849,64874,64905,64939,64973,64979,64999,65009,65024,65039,65058,65069,
    65075,65099,65124,65143,65174,65199,65239,65259,65279,65324,65349,65389,65414,65449,65483,65519,
    65549,65579,65602,65624,65649,65674,65687,65699,65724,65739,65759,65779,65799,65834,65849,65879,
    65891,65919,65939,65974,65999,66044,66079,66109,66124,66149,66197,66231,66265,66299,66333,66359,
    66399,66424,66449,66494,66503,66554,66599,66639,66674,66699,66741,66774,66784,66809,66824,66860,
    66884,66911,66949,66962,66979,67013,67047,67069,67079,67099,67124,67149,67174,67199,67224,67259,
    67285,67319,67349,67374,67404,67439,67474,67506,67554,67599,67639,67664,67693,67727,67761,67799,
    67839,67869,67914,67931,67974,67999,68039,68099,68149,68186,68219,68249,68309,68339,68390,68399,
    68439,68459,68494,68543,68589,68639,68694,68730,68759,68799,68849,68879,68924,68969,69019,69064,
    69104,69138,69159,69206,69244,69289,69299,69354,69359,69419,69461,69519,69549,69599,69649,69679,
    69719,69759,69799,69839,69886,69919,69959,69999,70039,70069,70109,70158,70199,70260,70311,70349,
    70396,70430,70479,70515,70559,70619,70679,70719,70769,70799,70849,70889,70949,70991,71042,71076,
    71109,71149,71178,71204,71246,71274,71297,71339,71379,71399,71444,71474,71499,71534,71549,71579,
    71609,71639,71688,71719,71756,71774,71819,71875,71919,71960,71999,72045,72079,72119,72159,72199,
    72224,72239,72274,72299,72344,72359,72389,72419,72470,72499,72539,72599,72659,72719,72764,72799,
    72849,72899,72949,72980,73031,73074,73094,73124,73149,73199,73244,73274,73314,73337,73364,73399,
    73439,73479,73499,73541,73589,73639,73679,73711,73762,73799,73847,73904,73932,73966,73999,74044,
    74099,74139,74174,74204,74239,74249,74274,74294,74339,74374,74399,74459,74510,74549,74612,74669,
    74731,74774,74819,74874,74899,74935,74969,74999,75039,75071,75122,75174,75224,75269,75319,75359]
private def bound9 : PLift (blocks PV NV 100000000 75360 61750 endpoints9 = true) :=
  ⟨by decide +kernel⟩
private theorem block9 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 61750 75360 := checkPart hp hn 61750 75360 endpoints9 bound9.down

private def endpoints10 : List ℕ := [
    75399,75439,75479,75524,75569,75599,75659,75717,75749,75789,75819,75854,75887,75899,75924,75955,
    75989,76019,76049,76091,76119,76139,76159,76199,76259,76295,76319,76374,76399,76439,76482,76499,
    76559,76599,76649,76699,76737,76771,76805,76839,76874,76924,76959,77009,77069,77111,77159,77199,
    77234,77279,77324,77349,77399,77451,77499,77519,77570,77609,77655,77699,77757,77799,77859,77909,
    77974,77999,78049,78089,78119,78164,78199,78239,78279,78299,78335,78374,78403,78471,78524,78559,
    78607,78658,78704,78749,78799,78845,78879,78924,78959,79034,79079,79144,79199,79253,79299,79355,
    79389,79424,79474,79524,79559,79627,79679,79749,79799,79865,79919,79967,79999,80039,80079,80124,
    80171,80209,80244,80279,80324,80359,80399,80459,80511,80559,80599,80639,80699,80749,80799,80849,
    80879,80919,80949,80987,81004,81059,81119,81159,81199,81249,81299,81344,81378,81399,81446,81479,
    81509,81559,81599,81639,81674,81701,81735,81759,81799,81839,81894,81899,81949,82004,82041,82079,
    82126,82160,82199,82239,82279,82319,82364,82415,82459,82499,82554,82599,82624,82649,82679,82721,
    82755,82799,82840,82894,82949,83024,83069,83129,83189,83231,83294,83324,83374,83418,83459,83519,
    83571,83599,83649,83699,83758,83792,83843,83879,83945,83979,83999,84049,84094,84119,84149,84184,
    84239,84285,84319,84359,84399,84449,84479,84519,84557,84599,84644,84679,84719,84754,84779,84809,
    84839,84880,84914,84948,84965,84999,85049,85099,85149,85199,85254,85279,85339,85399,85439,85475,
    85499,85543,85594,85649,85679,85739,85798,85815,85864,85900,85949,85994,86036,86074,86099,86155,
    86189,86239,86274,86319,86359,86399,86444,86459,86514,86546,86579,86631,86674,86699,86734,86764,
    86789,86804,86839,86874,86899,86924,86949,86974,86999,87034,87059,87099,87119,87159,87209,87260,
    87311,87359,87399,87449,87494,87524,87566,87599,87639,87684,87719,87749,87779,87838,87872,87906,
    87957,87999,88054,88099,88139,88199,88264,88319,88359,88399,88439,88484,88524,88549,88586,88624,
    88659,88714,88739,88799,88849,88899,88926,88964,88999,89039,89064,89099,89147,89181,89244,89279,
    89319,89384,89424,89459,89504,89549,89589,89624,89669,89699,89759,89793,89827,89861,89879,89912,
    89959,89999,90039,90059,90079,90089,90116,90149,90167,90184,90199,90224,90252,90299,90344,90371,
    90405,90439,90473,90479,90524,90559,90584,90599,90629,90674,90719,90774,90804,90849,90899,90949,
    90989,91017,91049,91085,91124,91153,91194,91199,91249,91259,91294,91323,91349,91391,91439,91476]
private def bound10 : PLift (blocks PV NV 100000000 91477 75360 endpoints10 = true) :=
  ⟨by decide +kernel⟩
private theorem block10 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 75360 91477 := checkPart hp hn 75360 91477 endpoints10 bound10.down

private def endpoints11 : List ℕ := [
    91519,91561,91619,91663,91714,91759,91794,91799,91850,91901,91949,91979,92024,92054,92099,92139,
    92174,92224,92279,92334,92374,92399,92459,92499,92547,92574,92609,92629,92674,92699,92749,92799,
    92819,92864,92884,92909,92938,92949,92999,93049,93079,93114,93149,93176,93209,93239,93294,93334,
    93380,93431,93469,93499,93550,93599,93635,93674,93737,93799,93839,93899,93958,93999,94049,94094,
    94134,94159,94199,94239,94249,94289,94319,94349,94379,94429,94474,94499,94549,94599,94649,94699,
    94757,94799,94849,94874,94904,94927,94961,94995,94999,95029,95063,95099,95148,95165,95199,95250,
    95284,95319,95352,95369,95399,95444,95474,95519,95549,95589,95624,95674,95692,95699,95749,95759,
    95809,95874,95899,95947,95999,96059,96119,96174,96202,96249,96299,96329,96372,96394,96424,96459,
    96491,96524,96576,96599,96674,96719,96784,96831,96874,96899,96959,96999,97024,97054,97079,97103,
    97149,97184,97199,97239,97299,97349,97399,97439,97477,97499,97559,97594,97624,97649,97681,97724,
    97754,97783,97817,97851,97899,97944,97974,98009,98039,98099,98149,98174,98224,98249,98279,98327,
    98395,98419,98459,98497,98531,98559,98599,98639,98684,98719,98769,98803,98849,98899,98939,98994,
    98999,99049,99084,99119,99159,99189,99224,99274,99313,99359,99414,99449,99517,99551,99599,99654,
    99704,99749,99779,99824,99857,99899,99959,99999,100044,100074,100099,100154,100199,100259,100304,100333,
    100367,100414,100449,100499,100559,100599,100639,100679,100719,100749,100794,100799,100859,100894,100949,100984,
    101034,101079,101132,101174,101219,101279,101349,101399,101459,101499,101524,101557,101599,101639,101679,101727,
    101761,101804,101849,101899,101939,101999,102059,102124,102186,102237,102299,102339,102407,102474,102509,102574,
    102611,102684,102734,102781,102819,102866,102899,102959,103019,103074,103139,103199,103274,103324,103359,103424,
    103478,103514,103546,103599,103649,103699,103750,103835,103903,103971,104039,104119,104159,104224,104279,104339,
    104399,104469,104515,104559,104624,104679,104724,104789,104855,104906,104957,104999,105049,105079,105119,105164,
    105209,105263,105299,105365,105419,105467,105535,105569,105609,105659,105699,105739,105773,105819,105839,105899,
    105959,106019,106079,106147,106199,106259,106339,106399,106474,106534,106589,106649,106691,106739,106784,106810,
    106859,106895,106929,106980,107054,107099,107159,107224,107254,107309,107371,107422,107469,107519,107574,107626,
    107677,107724,107762,107799,107864,107909,107949,107999,108059,108119,108179,108239,108299,108359,108419,108459,
    108510,108544,108574,108612,108663,108719,108774,108799,108854,108899,108964,109039,109099,109154,109199,109249]
private def bound11 : PLift (blocks PV NV 100000000 109250 91477 endpoints11 = true) :=
  ⟨by decide +kernel⟩
private theorem block11 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 91477 109250 := checkPart hp hn 91477 109250 endpoints11 bound11.down

private def endpoints12 : List ℕ := [
    109329,109394,109444,109484,109547,109599,109649,109724,109799,109870,109919,109974,109999,110039,110091,110125,
    110159,110210,110249,110319,110380,110431,110499,110549,110584,110635,110679,110719,110769,110824,110879,110959,
    111019,111099,111149,111199,111247,111299,111359,111417,111479,111539,111599,111669,111719,111779,111814,111859,
    111899,111929,111995,112049,112097,112139,112199,112279,112319,112384,112449,112499,112559,112614,112679,112724,
    112794,112828,112859,112914,112969,113024,113079,113119,113185,113224,113264,113299,113359,113399,113459,113524,
    113574,113619,113674,113712,113749,113799,113849,113899,113959,113999,114059,114119,114179,114239,114299,114375,
    114419,114477,114528,114574,114630,114674,114749,114824,114899,114949,115004,115049,115079,115139,115199,115259,
    115310,115359,115412,115446,115499,115565,115614,115650,115694,115718,115769,115804,115859,115909,115939,115994,
    116024,116089,116129,116177,116219,116269,116279,116339,116381,116439,116483,116549,116602,116654,116719,116764,
    116839,116879,116944,116999,117044,117099,117149,117199,117259,117314,117359,117419,117474,117520,117584,117599,
    117649,117707,117774,117809,117894,117928,117989,118064,118132,118199,118274,118319,118387,118439,118506,118559,
    118624,118674,118724,118778,118824,118884,118939,118999,119067,119099,119139,119186,119237,119279,119339,119399,
    119475,119543,119599,119679,119724,119794,119849,119917,119989,120049,120104,120149,120206,120257,120314,120359,
    120424,120464,120519,120559,120599,120659,120716,120750,120789,120835,120874,120899,120954,120964,120999,121049,
    121107,121159,121199,121243,121289,121349,121379,121419,121464,121499,121549,121600,121659,121702,121753,121799,
    121874,121924,121979,122039,122093,122144,122199,122249,122309,122359,122399,122459,122524,122569,122637,122674,
    122724,122759,122819,122849,122919,122979,123034,123089,123139,123199,123249,123309,123369,123419,123479,123521,
    123584,123623,123674,123719,123759,123827,123879,123912,123959,123999,124049,124099,124164,124199,124249,124279,
    124319,124374,124409,124449,124507,124559,124619,124677,124734,124774,124799,124847,124899,124949,125017,125068,
    125119,125159,125238,125289,125357,125399,125459,125524,125574,125599,125663,125714,125765,125816,125859,125924,
    125969,125999,126071,126124,126159,126207,126239,126279,126324,126359,126419,126479,126539,126599,126659,126719,
    126759,126819,126853,126899,126964,127034,127079,127139,127199,127261,127299,127374,127424,127489,127539,127599,
    127659,127703,127764,127805,127869,127919,127979,128049,128111,128174,128230,128264,128315,128374,128417,128474,
    128519,128599,128659,128723,128799,128864,128927,128978,129029,129104,129159,129199,129249,129304,129352,129389,
    129454,129499,129549,129599,129649,129719,129779,129845,129899,129959,129999,130049,130083,130129,130174,130199]
private def bound12 : PLift (blocks PV NV 100000000 130200 109250 endpoints12 = true) :=
  ⟨by decide +kernel⟩
private theorem block12 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 109250 130200 := checkPart hp hn 109250 130200 endpoints12 bound12.down

private def endpoints13 : List ℕ := [
    130259,130321,130355,130404,130454,130499,130549,130574,130624,130664,130724,130799,130865,130909,130974,131039,
    131099,131159,131205,131249,131299,131354,131399,131459,131519,131579,131639,131698,131759,131824,131879,131949,
    131999,132074,132124,132191,132239,132299,132361,132434,132479,132549,132599,132664,132719,132769,132824,132899,
    132973,133007,133079,133124,133199,133264,133319,133379,133439,133509,133559,133619,133674,133724,133769,133823,
    133891,133925,133964,134027,134094,134139,134199,134265,134329,134399,134459,134519,134559,134619,134639,134694,
    134744,134804,134849,134914,134979,135024,135089,135149,135200,135251,135299,135353,135399,135449,135489,135557,
    135625,135676,135749,135829,135874,135944,135999,136079,136169,136244,136319,136373,136434,136499,136574,136629,
    136696,136781,136839,136899,136959,137019,137087,137159,137224,137279,137359,137439,137519,137597,137674,137724,
    137774,137849,137920,137988,138039,138104,138159,138226,138311,138379,138449,138515,138599,138689,138719,138799,
    138874,138929,139019,139079,139149,139199,139264,139319,139369,139433,139489,139554,139620,139679,139739,139809,
    139875,139949,140029,140099,140164,140239,140279,140351,140399,140453,140519,140579,140640,140699,140774,140839,
    140912,140979,141039,141082,141129,141184,141269,141344,141371,141439,141504,141558,141599,141677,141739,141789,
    141854,141909,141959,142034,142099,142169,142219,142289,142357,142424,142479,142527,142589,142649,142719,142782,
    142799,142879,142952,143003,143071,143122,143174,143224,143279,143354,143411,143499,143549,143624,143649,143717,
    143785,143844,143909,143974,144024,144104,144179,144249,144319,144399,144479,144550,144618,144689,144754,144819,
    144890,144941,144999,145077,145139,145199,145259,145319,145364,145434,145474,145529,145587,145621,145664,145724,
    145774,145842,145910,145959,146024,146099,146165,146249,146319,146399,146471,146522,146584,146639,146699,146769,
    146849,146899,146974,147014,147066,147134,147185,147239,147289,147359,147419,147491,147559,147629,147699,147780,
    147839,147899,147964,148024,148079,148159,148199,148259,148334,148399,148474,148511,148579,148649,148715,148774,
    148849,148919,148979,149049,149099,149174,149249,149319,149369,149434,149514,149574,149624,149699,149759,149837,
    149909,149984,150039,150099,150149,150239,150299,150381,150449,150504,150551,150619,150687,150755,150806,150864,
    150942,150999,151059,151139,151199,151279,151349,151414,151469,151549,151619,151690,151749,151799,151874,151928,
    151979,152039,152099,152166,152219,152274,152319,152387,152449,152509,152579,152639,152724,152789,152863,152914,
    152999,153094,153152,153237,153299,153359,153429,153499,153577,153645,153699,153749,153834,153899,153989,154036,
    154079,154139,154199,154274,154325,154384,154449,154549,154619,154699,154784,154839,154924,154999,155049,155124]
private def bound13 : PLift (blocks PV NV 100000000 155125 130200 endpoints13 = true) :=
  ⟨by decide +kernel⟩
private theorem block13 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 130200 155125 := checkPart hp hn 130200 155125 endpoints13 bound13.down

private def endpoints14 : List ℕ := [
    155192,155249,155334,155399,155479,155544,155599,155649,155704,155759,155819,155879,155957,156008,156059,156124,
    156178,156209,156259,156324,156399,156474,156549,156599,156671,156749,156804,156875,156939,156999,157079,157169,
    157239,157299,157359,157436,157499,157559,157639,157699,157789,157839,157895,157949,158039,158099,158174,158235,
    158303,158371,158439,158507,158575,158624,158694,158749,158813,158881,158949,159029,159119,159184,159239,159299,
    159389,159459,159527,159599,159664,159731,159799,159889,159952,160019,160088,160159,160224,160299,160377,160439,
    160499,160559,160639,160679,160739,160799,160859,160929,160999,161069,161134,161189,161249,161299,161363,161424,
    161474,161519,161574,161639,161699,161774,161839,161879,161949,161999,162094,162149,162230,162281,162359,162419,
    162474,162524,162587,162639,162699,162757,162809,162889,162959,163019,163099,163182,163216,163299,163379,163449,
    163519,163589,163658,163726,163799,163874,163930,163999,164059,164124,164168,164219,164299,164359,164429,164484,
    164549,164609,164649,164709,164774,164839,164904,164969,165035,165103,165164,165239,165307,165375,165449,165524,
    165599,165679,165749,165824,165885,165944,166021,166079,166149,166208,166274,166344,166412,166464,166534,166599,
    166667,166739,166799,166871,166949,167024,167089,167159,167219,167279,167339,167399,167483,167574,167619,167694,
    167749,167819,167891,167959,168024,168112,168179,168248,168299,168359,168439,168486,168554,168622,168690,168741,
    168809,168874,168959,169030,169099,169179,169251,169319,169399,169479,169549,169619,169674,169727,169799,169859,
    169919,169964,170016,170084,170149,170234,170309,170399,170499,170559,170639,170719,170799,170866,170949,171002,
    171087,171155,171224,171314,171359,171449,171544,171599,171699,171767,171854,171937,172019,172119,172199,172294,
    172379,172479,172549,172634,172709,172787,172849,172899,172979,173039,173119,173194,173249,173324,173399,173484,
    173559,173649,173724,173799,173874,173939,174011,174079,174164,174239,174319,174404,174459,174554,174623,174719,
    174799,174879,174959,175024,175099,175167,175229,175304,175388,175464,175541,175626,175699,175774,175844,175919,
    175999,176074,176149,176224,176294,176374,176409,176499,176574,176663,176724,176799,176867,176935,177003,177099,
    177173,177239,177299,177374,177449,177524,177599,177659,177759,177839,177921,177999,178079,178149,178199,178279,
    178349,178424,178499,178599,178679,178754,178839,178919,178999,179074,179159,179244,179315,179399,179502,179549,
    179644,179724,179791,179859,179939,179999,180074,180148,180199,180284,180335,180403,180488,180556,180599,180692,
    180774,180845,180909,180974,181049,181151,181229,181299,181359,181439,181499,181576,181649,181739,181824,181899,
    181999,182069,182159,182249,182324,182399,182494,182562,182639,182699,182783,182874,182924,183004,183094,183159]
private def bound14 : PLift (blocks PV NV 100000000 183160 155125 endpoints14 = true) :=
  ⟨by decide +kernel⟩
private theorem block14 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 155125 183160 := checkPart hp hn 155125 183160 endpoints14 bound14.down

private def endpoints15 : List ℕ := [
    183244,183310,183378,183449,183539,183599,183718,183799,183871,183956,184039,184109,184199,184279,184379,184469,
    184568,184649,184724,184799,184909,184976,185059,185129,185224,185279,185350,185404,185489,185549,185624,185656,
    185741,185824,185899,185999,186074,186149,186239,186319,186404,186479,186574,186659,186727,186809,186899,186982,
    187050,187149,187229,187319,187390,187474,187543,187611,187679,187764,187849,187934,188019,188099,188174,188249,
    188325,188399,188495,188574,188648,188704,188799,188879,188974,189034,189119,189209,189279,189359,189429,189524,
    189599,189699,189787,189859,189944,189999,190059,190127,190214,190299,190379,190449,190524,190579,190664,190739,
    190807,190892,190949,191039,191099,191181,191269,191351,191419,191499,191549,191619,191699,191776,191861,191939,
    192004,192082,192149,192239,192334,192404,192479,192569,192639,192719,192779,192864,192949,193039,193119,193199,
    193299,193379,193454,193519,193599,193679,193759,193816,193899,193984,194049,194139,194207,194279,194359,194411,
    194479,194579,194649,194739,194819,194921,194999,195084,195149,195224,195299,195389,195479,195549,195618,195669,
    195724,195788,195839,195924,195999,196079,196174,196247,196332,196399,196468,196553,196604,196679,196774,196844,
    196924,196979,197063,197149,197219,197318,197399,197484,197573,197639,197709,197779,197849,197913,197981,198039,
    198117,198185,198249,198324,198399,198491,198559,198644,198719,198799,198899,198989,199079,199154,199222,199299,
    199375,199449,199511,199599,199674,199732,199799,199919,199999,200079,200159,200225,200309,200379,200459,200549,
    200639,200724,200784,200849,200922,200979,201041,201143,201239,201319,201399,201483,201551,201599,201689,201759,
    201824,201899,201969,202049,202129,202199,202299,202367,202439,202520,202619,202679,202775,202859,202949,203014,
    203079,203159,203239,203309,203394,203474,203540,203599,203679,203744,203824,203904,203999,204099,204169,204254,
    204339,204419,204489,204599,204679,204764,204874,204959,205053,205149,205204,205319,205399,205512,205604,205699,
    205799,205919,206024,206099,206192,206279,206362,206447,206544,206624,206699,206799,206884,206964,207059,207161,
    207263,207359,207467,207549,207639,207739,207844,207899,208009,208079,208181,208266,208349,208439,208538,208619,
    208704,208793,208874,208959,209039,209154,209239,209324,209429,209519,209609,209714,209813,209915,209999,210102,
    210187,210272,210357,210442,210534,210624,210719,210799,210884,210954,211034,211099,211184,211254,211343,211439,
    211519,211615,211679,211769,211859,211955,212039,212119,212193,212279,212379,212459,212549,212639,212739,212822,
    212909,212992,213099,213179,213281,213359,213449,213536,213619,213719,213799,213894,213979,214079,214169,214216,
    214319,214420,214499,214599,214675,214759,214859,214939,215024,215099,215199,215279,215389,215459,215576,215669]
private def bound15 : PLift (blocks PV NV 100000000 215670 183160 endpoints15 = true) :=
  ⟨by decide +kernel⟩
private theorem block15 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 183160 215670 := checkPart hp hn 183160 215670 endpoints15 bound15.down

private def endpoints16 : List ℕ := [
    215763,215864,215939,216029,216119,216204,216290,216359,216449,216559,216639,216719,216809,216899,216979,217055,
    217139,217239,217327,217414,217499,217599,217699,217769,217871,217973,218074,218159,218279,218399,218499,218594,
    218687,218789,218891,218984,219069,219164,219239,219324,219424,219499,219599,219699,219779,219874,219959,220047,
    220119,220217,220319,220399,220499,220604,220693,220779,220863,220949,221039,221129,221219,221319,221389,221475,
    221549,221649,221759,221866,221951,222053,222155,222249,222319,222419,222512,222599,222719,222804,222884,222971,
    223056,223154,223249,223359,223444,223549,223634,223719,223819,223906,223999,224119,224219,224314,224399,224518,
    224603,224699,224799,224899,224994,225059,225124,225198,225274,225359,225424,225519,225599,225699,225774,225861,
    225959,226069,226149,226214,226286,226349,226439,226524,226609,226719,226799,226881,226979,227068,227149,227239,
    227339,227429,227519,227629,227699,227799,227879,227974,228039,228139,228214,228292,228377,228474,228547,228639,
    228744,228799,228887,228959,229074,229159,229249,229319,229414,229499,229599,229699,229771,229844,229919,230009,
    230099,230174,230264,230359,230439,230519,230621,230723,230824,230889,230995,231039,231139,231233,231324,231403,
    231488,231559,231649,231724,231811,231899,231999,232079,232179,232259,232355,232440,232559,232674,232749,232831,
    232924,233009,233099,233199,233279,233375,233474,233559,233649,233732,233804,233899,233987,234072,234149,234254,
    234344,234449,234539,234629,234719,234803,234899,234999,235079,235169,235234,235319,235409,235499,235599,235679,
    235789,235879,235959,236039,236129,236224,236333,236435,236537,236639,236739,236843,236924,237013,237119,237214,
    237299,237404,237506,237599,237719,237812,237899,237999,238119,238203,238314,238399,238499,238599,238699,238815,
    238934,239029,239139,239249,239369,239449,239546,239648,239759,239869,239988,240099,240199,240299,240413,240515,
    240624,240719,240839,240959,241059,241149,241263,241359,241450,241549,241649,241749,241849,241929,242045,242147,
    242249,242351,242449,242549,242640,242759,242874,242969,243074,243167,243269,243371,243473,243579,243660,243759,
    243849,243949,244049,244149,244255,244359,244459,244549,244649,244765,244859,244984,245088,245174,245279,245394,
    245479,245574,245674,245759,245859,245972,246074,246174,246261,246374,246479,246584,246679,246799,246899,246992,
    247079,247194,247274,247379,247499,247604,247694,247799,247919,247999,248099,248199,248299,248399,248519,248614,
    248699,248819,248919,249049,249151,249274,249374,249479,249599,249712,249831,249899,250019,250139,250249,250359,
    250474,250574,250674,250783,250879,250964,251074,251159,251276,251369,251464,251565,251649,251749,251871,251939,
    252024,252143,252239,252339,252449,252559,252670,252755,252854,252959,253061,253163,253265,253384,253499,253624]
private def bound16 : PLift (blocks PV NV 100000000 253625 215670 endpoints16 = true) :=
  ⟨by decide +kernel⟩
private theorem block16 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 215670 253625 := checkPart hp hn 215670 253625 endpoints16 bound16.down

private def endpoints17 : List ℕ := [
    253699,253799,253919,254029,254119,254219,254319,254409,254519,254609,254710,254799,254899,254999,255124,255203,
    255324,255419,255529,255628,255739,255824,255919,256019,256119,256199,256309,256399,256499,256619,256719,256801,
    256919,257039,257158,257249,257359,257449,257574,257668,257770,257874,257974,258059,258179,258299,258399,258509,
    258619,258719,258824,258929,259028,259139,259232,259349,259474,259559,259674,259759,259874,259979,260079,260149,
    260249,260324,260405,260519,260639,260719,260819,260939,261024,261119,261224,261299,261419,261519,261624,261719,
    261819,261935,262049,262139,262241,262349,262449,262547,262639,262749,262844,262924,263039,263149,263244,263339,
    263449,263549,263652,263759,263879,263975,264060,264162,264249,264374,264479,264599,264724,264842,264944,265039,
    265134,265204,265301,265399,265484,265589,265675,265794,265879,265999,266117,266219,266338,266423,266525,266627,
    266712,266799,266914,267024,267119,267239,267341,267449,267549,267659,267749,267868,267959,268072,268174,268259,
    268361,268449,268559,268659,268769,268854,268959,269058,269149,269249,269347,269459,269579,269664,269755,269849,
    269949,270027,270149,270249,270339,270439,270524,270622,270719,270824,270928,271049,271166,271259,271349,271439,
    271559,271659,271739,271846,271949,272049,272159,272288,272414,272543,272649,272759,272879,272999,273119,273223,
    273349,273449,273599,273724,273839,273971,274074,274194,274319,274449,274566,274689,274804,274940,275039,275144,
    275263,275374,275484,275586,275699,275807,275924,276045,276149,276279,276394,276499,276623,276725,276839,276949,
    277049,277174,277249,277379,277479,277599,277724,277829,277949,278069,278184,278279,278399,278519,278639,278765,
    278874,278986,279105,279224,279343,279479,279615,279724,279849,279974,280079,280193,280295,280414,280499,280618,
    280729,280829,280949,281059,281189,281299,281399,281519,281639,281759,281859,281978,282080,282164,282250,282359,
    282471,282599,282719,282824,282939,283049,283159,283274,283374,283479,283559,283689,283804,283919,284049,284171,
    284273,284375,284494,284599,284714,284829,284959,285074,285179,285293,285395,285499,285599,285739,285849,285949,
    286049,286149,286262,286379,286479,286599,286704,286799,286919,287039,287154,287274,287349,287459,287574,287699,
    287843,287959,288079,288199,288319,288434,288549,288659,288779,288899,288999,289135,289249,289369,289464,289577,
    289713,289824,289949,290053,290159,290289,290399,290519,290639,290729,290849,290949,291059,291199,291324,291444,
    291515,291609,291719,291849,291959,292059,292178,292314,292399,292518,292637,292759,292884,292994,293099,293219,
    293344,293449,293549,293674,293776,293895,293999,294119,294239,294349,294449,294569,294677,294779,294879,294999,
    295119,295239,295349,295459,295589,295679,295799,295919,296024,296139,296274,296399,296513,296615,296724,296834]
private def bound17 : PLift (blocks PV NV 100000000 296835 253625 endpoints17 = true) :=
  ⟨by decide +kernel⟩
private theorem block17 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 253625 296835 := checkPart hp hn 253625 296835 endpoints17 bound17.down

private def endpoints18 : List ℕ := [
    296959,297057,297159,297279,297384,297514,297618,297729,297839,297959,298079,298199,298339,298449,298553,298655,
    298774,298874,298999,299119,299224,299309,299424,299524,299641,299749,299879,299999,300119,300234,300299,300439,
    300559,300679,300794,300899,301009,301124,301239,301349,301494,301596,301698,301794,301919,302049,302159,302259,
    302389,302474,302582,302699,302829,302939,303049,303177,303279,303415,303519,303619,303749,303857,303984,304099,
    304214,304349,304469,304571,304694,304799,304919,305039,305166,305268,305370,305504,305624,305759,305899,306016,
    306149,306279,306419,306559,306662,306789,306899,307024,307159,307284,307399,307514,307649,307799,307949,308054,
    308174,308294,308430,308549,308685,308787,308906,309049,309154,309284,309399,309539,309671,309799,309926,310049,
    310169,310283,310399,310519,310649,310793,310895,311024,311150,311279,311409,311549,311660,311779,311898,311999,
    312119,312249,312374,312479,312619,312748,312874,312986,313119,313234,313349,313499,313624,313751,313879,313999,
    314144,314261,314399,314549,314669,314819,314924,315024,315149,315269,315379,315502,315599,315740,315839,315949,
    316079,316199,316349,316484,316599,316709,316824,316959,317099,317224,317339,317459,317559,317699,317844,317950,
    318059,318188,318299,318443,318569,318679,318800,318953,319059,319199,319344,319463,319599,319759,319879,320004,
    320109,320245,320349,320466,320599,320709,320839,320949,321089,321197,321299,321449,321588,321707,321839,321962,
    322074,322199,322324,322449,322574,322710,322839,322974,323094,323219,323359,323458,323594,323699,323829,323949,
    324070,324206,324308,324427,324544,324679,324804,324937,325049,325174,325279,325396,325515,325649,325779,325919,
    326039,326178,326299,326399,326549,326688,326799,326939,327074,327198,327304,327436,327589,327689,327799,327939,
    328054,328199,328319,328439,328575,328699,328839,328949,329099,329224,329357,329459,329599,329699,329839,329999,
    330124,330241,330359,330479,330599,330749,330874,330979,331108,331224,331359,331499,331649,331788,331904,332039,
    332159,332281,332399,332519,332654,332794,332919,333029,333179,333299,333449,333579,333709,333839,333949,334074,
    334199,334321,334449,334574,334678,334799,334949,335099,335222,335339,335460,335579,335719,335849,335999,336149,
    336284,336395,336531,336650,336764,336888,337007,337139,337262,337399,337517,337649,337769,337904,338024,338129,
    338249,338384,338503,338634,338744,338864,338979,339115,339234,339339,339449,339569,339689,339839,339974,340099,
    340224,340374,340509,340649,340794,340924,341049,341199,341319,341444,341597,341714,341879,342005,342158,342284,
    342413,342549,342704,342814,342949,343099,343229,343374,343518,343649,343799,343943,344079,344249,344399,344555,
    344708,344849,345014,345134,345269,345419,345558,345679,345799,345959,346085,346224,346359,346499,346649,346799]
private def bound18 : PLift (blocks PV NV 100000000 346800 296835 endpoints18 = true) :=
  ⟨by decide +kernel⟩
private theorem block18 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 296835 346800 := checkPart hp hn 296835 346800 endpoints18 bound18.down

private def endpoints19 : List ℕ := [
    346949,347084,347199,347339,347479,347615,347749,347879,348023,348159,348299,348449,348599,348739,348869,349019,
    349159,349298,349424,349524,349655,349799,349959,350097,350224,350349,350489,350624,350760,350899,351049,351179,
    351324,351449,351593,351719,351865,351999,352124,352259,352392,352519,352649,352799,352949,353099,353259,353404,
    353554,353684,353819,353969,354119,354269,354419,354568,354719,354859,354969,355119,355259,355364,355499,355639,
    355759,355879,356030,356159,356299,356438,356574,356699,356846,356999,357169,357299,357444,357579,357719,357849,
    358019,358149,358308,358439,358599,358749,358886,359039,359175,359339,359479,359600,359754,359879,360024,360159,
    360299,360433,360584,360722,360854,360999,361129,361259,361399,361549,361674,361799,361954,362099,362249,362399,
    362524,362699,362849,362999,363144,363284,363419,363559,363699,363833,363959,364088,364199,364343,364489,364632,
    364769,364899,365039,365179,365319,365429,365567,365699,365819,365954,366094,366224,366349,366485,366604,366749,
    366899,367064,367199,367359,367499,367639,367769,367899,368032,368169,368287,368423,368559,368724,368849,368984,
    369119,369249,369399,369559,369679,369819,369929,370079,370204,370327,370463,370589,370718,370849,370999,371143,
    371279,371449,371599,371719,371849,371999,372129,372294,372401,372554,372679,372809,372959,373115,373251,373379,
    373523,373674,373799,373949,374084,374219,374384,374529,374679,374849,375019,375159,375299,375449,375599,375749,
    375899,376073,376209,376359,376499,376649,376799,376969,377114,377249,377399,377574,377724,377879,378011,378181,
    378349,378479,378624,378784,378929,379079,379235,379399,379558,379694,379847,379999,380159,380319,380459,380599,
    380759,380899,381054,381190,381349,381479,381639,381785,381919,382079,382199,382359,382499,382659,382799,382944,
    383060,383219,383366,383519,383699,383859,384012,384174,384299,384454,384599,384749,384919,385049,385202,385355,
    385542,385678,385819,385964,386099,386269,386399,386579,386732,386879,387034,387199,387344,387479,387599,387779,
    387924,388075,388211,388374,388517,388679,388823,388959,389124,389279,389404,389554,389699,389869,389999,390164,
    390319,390459,390599,390761,390909,391049,391214,391373,391499,391662,391799,391949,392099,392274,392404,392579,
    392716,392874,393022,393174,393299,393449,393599,393749,393899,394059,394239,394399,394549,394705,394839,394999,
    395147,395279,395429,395574,395699,395849,395999,396164,396299,396456,396599,396759,396899,397074,397199,397349,
    397493,397646,397799,397959,398119,398249,398411,398564,398717,398859,398999,399159,399319,399449,399599,399759,
    399899,400049,400199,400364,400509,400655,400799,400949,401099,401267,401403,401559,401699,401849,401999,402151,
    402299,402457,402599,402774,402919,403079,403199,403358,403499,403647,403774,403919,404084,404249,404399,404549]
private def bound19 : PLift (blocks PV NV 100000000 404550 346800 endpoints19 = true) :=
  ⟨by decide +kernel⟩
private theorem block19 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 346800 404550 := checkPart hp hn 346800 404550 endpoints19 bound19.down

private def endpoints20 : List ℕ := [
    404699,404864,404999,405149,405299,405459,405619,405755,405908,406049,406199,406349,406503,406639,406799,406979,
    407159,407329,407489,407639,407769,407934,408074,408239,408407,408589,408730,408899,409070,409223,409399,409559,
    409739,409919,410084,410243,410399,410566,410736,410879,411059,411239,411399,411579,411739,411894,412059,412215,
    412379,412524,412691,412869,413054,413235,413389,413541,413699,413849,414017,414170,414340,414499,414674,414819,
    414974,415139,415309,415449,415619,415799,415979,416129,416279,416439,416599,416739,416890,417059,417239,417419,
    417574,417724,417899,418063,418199,418379,418559,418739,418899,419049,419219,419399,419574,419724,419899,420059,
    420224,420392,420545,420699,420849,421014,421159,421299,421464,421639,421799,421956,422099,422274,422415,422564,
    422729,422889,423039,423197,423359,423539,423719,423899,424059,424199,424374,424544,424699,424839,425016,425149,
    425319,425479,425674,425824,425979,426139,426299,426461,426614,426767,426929,427099,427259,427430,427583,427759,
    427923,428089,428249,428399,428603,428759,428939,429109,429239,429399,429559,429724,429869,430031,430199,430374,
    430529,430677,430847,430979,431149,431299,431459,431624,431774,431939,432105,432249,432439,432599,432769,432914,
    433079,433229,433399,433549,433709,433874,434059,434219,434389,434549,434719,434884,435044,435174,435309,435479,
    435629,435814,435984,436149,436314,436474,436624,436799,436967,437124,437279,437449,437613,437779,437919,438089,
    438259,438429,438599,438774,438919,439109,439279,439449,439614,439755,439919,440095,440249,440419,440579,440741,
    440911,441081,441239,441399,441574,441734,441880,442039,442199,442373,442559,442739,442900,443087,443274,443439,
    443599,443767,443939,444107,444289,444469,444639,444821,444991,445178,445339,445499,445679,445859,446039,446219,
    446399,446589,446759,446939,447133,447299,447473,447654,447813,447983,448153,448334,448499,448684,448854,449039,
    449224,449399,449579,449774,449938,450108,450261,450448,450589,450759,450907,451079,451249,451439,451604,451779,
    451944,452114,452269,452439,452599,452769,452944,453124,453287,453474,453610,453780,453959,454134,454299,454479,
    454669,454859,455039,455225,455399,455579,455724,455904,456041,456224,456399,456574,456749,456939,457094,457249,
    457424,457599,457784,457944,458119,458279,458459,458639,458829,458999,459199,459390,459559,459744,459899,460079,
    460259,460424,460589,460767,460939,461099,461260,461447,461617,461770,461959,462119,462299,462484,462659,462839,
    463029,463199,463399,463589,463759,463963,464099,464303,464484,464643,464824,464999,465170,465359,465527,465714,
    465879,466049,466199,466394,466559,466749,466919,467099,467284,467465,467649,467839,467999,468179,468359,468539,
    468719,468899,469079,469249,469403,469584,469754,469919,470084,470249,470404,470593,470759,470924,471119,471279]
private def bound20 : PLift (blocks PV NV 100000000 471280 404550 endpoints20 = true) :=
  ⟨by decide +kernel⟩
private theorem block20 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 404550 471280 := checkPart hp hn 404550 471280 endpoints20 bound20.down

private def endpoints21 : List ℕ := [
    471449,471647,471839,472004,472191,472359,472529,472699,472884,473059,473219,473384,473549,473724,473899,474095,
    474254,474435,474605,474779,474959,475119,475299,475474,475659,475839,476016,476234,476399,476579,476764,476951,
    477119,477324,477479,477679,477869,478049,478229,478413,478599,478799,479009,479179,479374,479559,479739,479939,
    480124,480317,480479,480689,480869,481049,481249,481439,481649,481844,482029,482204,482399,482599,482799,482999,
    483190,483359,483559,483749,483929,484119,484312,484499,484699,484889,485074,485247,485434,485594,485759,485939,
    486134,486318,486479,486692,486874,487049,487219,487409,487574,487763,487954,488149,488324,488519,488724,488902,
    489074,489279,489463,489644,489839,490049,490228,490399,490585,490769,490959,491149,491339,491519,491699,491894,
    492049,492239,492439,492608,492799,492999,493199,493384,493559,493739,493919,494121,494299,494479,494679,494854,
    495039,495249,495424,495599,495804,495974,496149,496331,496499,496704,496874,497079,497279,497474,497659,497849,
    498049,498239,498439,498639,498824,499004,499199,499399,499612,499799,499999,500174,500369,500530,500700,500879,
    501074,501261,501465,501635,501839,502039,502204,502399,502587,502774,502961,503149,503335,503519,503709,503879,
    504074,504279,504449,504639,504839,505024,505199,505399,505589,505779,505949,506119,506309,506494,506659,506849,
    507024,507211,507399,507599,507779,507974,508169,508344,508534,508724,508924,509079,509249,509439,509599,509795,
    509999]
private def bound21 : PLift (blocks PV NV 100000000 510000 471280 endpoints21 = true) :=
  ⟨by decide +kernel⟩
private theorem block21 {v : Weights} (hp : pos v = PV) (hn : neg v = NV) :
    Safe v 100000000 471280 510000 := checkPart hp hn 471280 510000 endpoints21 bound21.down

theorem kernel5 (v : Weights) (hp : pos v = PV) (hn : neg v = NV) :
    test v 100000000 3000 = true := by
  have h : Safe v 100000000 0 510000 :=
    join (block0 hp hn) <|
    join (block1 hp hn) <|
    join (block2 hp hn) <|
    join (block3 hp hn) <|
    join (block4 hp hn) <|
    join (block5 hp hn) <|
    join (block6 hp hn) <|
    join (block7 hp hn) <|
    join (block8 hp hn) <|
    join (block9 hp hn) <|
    join (block10 hp hn) <|
    join (block11 hp hn) <|
    join (block12 hp hn) <|
    join (block13 hp hn) <|
    join (block14 hp hn) <|
    join (block15 hp hn) <|
    join (block16 hp hn) <|
    join (block17 hp hn) <|
    join (block18 hp hn) <|
    join (block19 hp hn) <|
    join (block20 hp hn) <|
    block21 hp hn

  simp only [test,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  exact fun z hz => h z (Nat.zero_le z) hz

end FourOnes.BB.ScoreKernel
end

section
namespace FourOnes.BB
open FourOnesAnalytic Elem Elementary

def v5 : Weights := [
  (17, 99999997),
  (20, -100000003),
  (25, 99999997),
  (30, -100000003),
  (34, -100000003),
  (40, 99999997),
  (50, -100000003),
  (51, -100000003),
  (55, 99999997),
  (60, 99999997),
  (65, 99999997),
  (68, -100000003),
  (75, -100000003),
  (95, 99999997),
  (102, 99999997),
  (110, -100000003),
  (119, -13163689),
  (120, -86836318),
  (130, -200000003),
  (135, 96841183),
  (136, 3158810),
  (140, 99999997),
  (150, 199999997),
  (155, 45464529),
  (160, -45464536),
  (170, -100000003),
  (175, -100000003),
  (180, 99999997),
  (190, -200000003),
  (200, -100000003),
  (204, 99999997),
  (210, 99999997),
  (225, 32850451),
  (230, -32850458),
  (235, 23299508),
  (238, -10135829),
  (240, 86836311),
  (255, 99999997),
  (260, 89535734),
  (265, 2775814),
  (272, 53111123),
  (275, -145422685),
  (280, -100000003),
  (285, -100000003),
  (289, -48353421),
  (290, -51646586),
  (295, 99999997),
  (300, -100000003),
  (310, -45464536),
  (315, -8061202),
  (320, -12308136),
  (323, -34166140),
  (325, -100000003),
  (335, 99999997),
  (340, 199999997),
  (350, 98456645),
  (355, 1543348),
  (357, 36250971),
  (360, -36250978),
  (380, 106126079),
  (385, -6126086),
  (390, 99999997),
  (400, 45464529),
  (405, -51506035),
  (408, -56269944),
  (420, -195461229),
  (425, -42227338),
  (435, 15939499),
  (440, -15939506),
  (450, -43314721),
  (455, -89535741),
  (459, 68722189),
  (470, -4635784),
  (475, -100000003),
  (476, 23299508),
  (480, 45464529),
  (490, -46104970),
  (493, -53895037),
  (505, 99999997),
  (530, 7688442),
  (540, -96841190),
  (544, 43730056),
  (550, 145422678),
  (565, 292905),
  (570, 145370904),
  (575, 10389442),
  (578, 54479497),
  (580, 12766746),
  (590, -23299515),
  (595, 13163682),
  (600, 21379065),
  (605, -2059568),
  (610, -32483193),
  (612, -9674204),
  (615, -16126940),
  (630, -66137668),
  (635, 46229012),
  (646, 32143460),
  (650, 199676400),
  (670, -89262698),
  (675, -26539031),
  (680, -103158817),
  (697, -6552141),
  (700, -3998268),
  (705, -42352799),
  (710, -48791934),
  (714, -12955900),
  (715, -88749499),
  (720, -63749029),
  (725, -100000003),
  (731, -100000003),
  (735, 99999997),
  (745, 21212289),
  (770, -21212296),
  (775, -45464536),
  (780, -89535741),
  (795, -2775821),
  (805, 54664841),
  (820, 58586364),
  (840, 182297536),
  (850, 42227331),
  (860, 98482203),
  (867, 125266126),
  (901, -13284077),
  (905, -12361386),
  (918, -39864079),
  (950, 85129246),
  (986, 53895030),
  (1005, -40149269),
  (1020, -69798070),
  (1037, -67149549),
  (1045, -9701951),
  (1050, -198456652),
  (1075, -12007617),
  (1088, -45464536),
  (1125, -39175825),
  (1145, 22461006),
  (1160, 38879829),
  (1185, 11412084),
  (1265, -30339915),
  (1270, -46229019),
  (1285, 99999997),
  (1292, 10034711),
  (1360, 11272088),
  (1380, 25215865),
  (1425, 69499840),
  (1435, 30948490),
  (1445, 43099368),
  (1450, 156820866),
  (1525, 193313),
  (1575, 4908581),
  (1670, -65667553),
  (1675, -11032943),
  (1680, -86836318),
  (1734, -131392215),
  (1740, -8481397),
  (1755, -91299574),
  (1760, -11172509),
  (1785, -17653632),
  (1815, -60122501),
  (1836, -14719817),
  (1840, -23003526),
  (1855, 51966066),
  (1880, 3952056),
  (1895, 18553842),
  (2040, 12904317),
  (2080, 55928791),
  (2090, 56897629),
  (2100, 182619192),
  (2250, -22519827),
  (2265, 39905691),
  (2305, 809379),
  (2350, 4635777),
  (2370, 31596422),
  (2580, -49641477),
  (2590, -90383102),
  (2655, -120892200),
  (2660, -6126086),
  (2755, -26158697),
  (2770, -2370289),
  (2771, -3158817),
  (2885, 50774542),
  (2970, 3158810),
  (2975, 19840628),
  (3075, 2110069),
  (3085, 99999997),
  (3094, 23299508),
  (3100, 22316022),
  (3140, 33525521),
  (3390, 10785936),
  (3405, 8853347),
  (3585, 34172174),
  (3595, 43620658),
  (3604, 11896901),
  (3610, 19521379),
  (3630, 44779280),
  (4185, -1983086),
  (4285, -39680646),
  (4355, -152348990),
  (4520, -292912),
  (4525, -62316438),
  (4743, 9674197),
  (4745, 25396399),
  (4960, 1060123),
  (4998, 4429),
  (5000, 141449345),
  (5380, 37673000),
  (6805, 3154260),
  (6815, 3113778),
  (6820, 31404563),
  (7840, 16567598),
  (8070, 61517611),
  (8075, 40980191),
  (11260, 5431415),
  (11330, 13315),
  (13385, 74752249),
  (17250, 22461006),
  (17255, 50736216),
  (17280, 12308129),
  (17289, 53884159),
  (17580, 34145248),
  (17790, 14579717),
  (28060, 56633212),
  (28084, 72376179),
  (29852, 258935),
  (29890, 1980221),
  (34000, -380000000)]

def l5 := weights v5 100000000 3000

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem checks5 :
    (∀ v ∈ l5, (1:ℚ)/(2*3000) ≤ v.1 ∧ v.1 ≤ 10) ∧
    Elem.norm l5 ≤ 100000 ∧ balance l5 = 0 ∧
    2.885 + 1.39*loss l5/3000 ≤ lb l5*0.693147 := by
  rw [← kernelLb_eq]
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem test5 : test v5 100000000 3000 = true :=
  ScoreKernel.kernel5 v5 (by funext z; rfl) (by funext z; rfl)

end FourOnes.BB
end

section
namespace FourOnes.BB

open FourOnesAnalytic FourOnesAnalytic.Elem Finset ArithmeticFunction Chebyshev

def bbPrimes (n k : ℕ) : Finset ℕ :=
  (Ioc 0 (10*n)).filter fun p => p.Prime ∧ n < p*k

private theorem bb_T_sum (n : ℕ) (l : List (ℚ × ℚ))
    (hl : ∀ s ∈ l, (1:ℚ) ≤ s.1*n ∧ s.1 ≤ 10) :
    T l n = ∑ q ∈ Ioc 0 (10*n), (W l (q/n):ℝ) * Λ q := by
  induction l with
  | nil => simp [T,W]
  | cons s l ih =>
    obtain ⟨d,t⟩ := s
    have hd : (1:ℚ) ≤ d*n ∧ d ≤ 10 := hl (d,t) (by simp)
    have hm : ⌊d*n⌋₊ ≤ 10*n := by
      apply (Nat.cast_le (α:=ℚ)).mp
      rw [Nat.cast_mul,Nat.cast_ofNat]
      exact (Nat.floor_le (by linarith [hd.1])).trans
        (mul_le_mul_of_nonneg_right hd.2 (Nat.cast_nonneg n))
    have hh := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    rw [show T ((d,t)::l) n = t * Real.log (Nat.factorial ⌊d*n⌋₊) + T l n by simp [T],
      log_factorial_sum _ _ hm, hh, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    have he : (⌊d*n⌋₊ / q : ℕ) = (⌊d/(q/(n:ℚ))⌋:ℤ) := by
      rw [div_div_eq_mul_div, ← Nat.floor_div_natCast, Int.natCast_floor_eq_floor
        (div_nonneg (by linarith [hd.1]) (Nat.cast_nonneg q))]
    simp only [W,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,
      ← he, Int.cast_natCast]
    rw [add_mul,mul_assoc]

private theorem bb_term_error {d N t : ℚ} (hd : 1 ≤ d*N ∧ d ≤ 10) (hn : 0 < N) :
    ((N:ℝ) * ((t:ℝ)*d*Real.log d) + (d:ℝ)*t * ((N:ℝ)*Real.log N - N))
       - |(t:ℝ)| * (Real.log (10*(N:ℝ))+1) ≤
    (t:ℝ)*Real.log (Nat.factorial ⌊d*N⌋₊) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hdp : (0:ℝ) < d := by exact_mod_cast (show (0:ℚ)<d by nlinarith [hd.1])
  have hdu : (d:ℝ) ≤ 10 := by exact_mod_cast hd.2
  have h₁ := log_fact_error hd.1
  rw [Rat.cast_mul] at h₁
  have h₂ := h₁.trans (add_le_add_left
    (Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right hdu hp.le)) 1)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (abs_nonneg (t:ℝ))
  rw [← abs_mul, Real.log_mul hdp.ne' hp.ne'] at h₃
  linarith only [(abs_le.mp h₃).1]

private theorem bb_T_bound (l : List (ℚ × ℚ)) {N : ℚ} (hn : 0 < N)
    (hl : ∀ s ∈ l, 1 ≤ s.1*N ∧ s.1 ≤ 10) :
    (N:ℝ)*mass l + (balance l:ℝ)*((N:ℝ)*Real.log N-N)
      - (Elem.norm l:ℝ)*(Real.log (10*(N:ℝ))+1) ≤ T l N := by
  induction l with
  | nil => simp [T,mass,balance,Elem.norm]
  | cons s l ih =>
    obtain ⟨d,t⟩ := s
    have he := bb_term_error (t:=t) (hl (d,t) (by simp)) hn
    have hh := ih (fun s hs => hl s (List.mem_cons_of_mem _ hs))
    simp only [T,mass,balance,Elem.norm,List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,
      Rat.cast_abs] at hh ⊢
    linarith only [he,hh]

theorem bb_loss (l : List (ℚ × ℚ)) : 0 ≤ loss l ∧ loss l ≤ Elem.norm l := by
  induction l with
  | nil => simp [loss,Elem.norm]
  | cons z l ih =>
    obtain ⟨d,t⟩ := z
    simp only [loss,Elem.norm,List.map_cons,List.sum_cons] at ih ⊢
    exact ⟨add_nonneg (le_max_left _ _) ih.1, add_le_add
      (max_le (abs_nonneg _) (neg_le_abs _)) ih.2⟩

private theorem bb_floor (n : ℕ) : ⌊10*(n:ℝ)⌋₊ = 10*n := by
  rw [show 10*(n:ℝ) = ((10*n:ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast]

private theorem bb_prime_sum (n k : ℕ) (hk : 10 ≤ k) :
    (∑ p ∈ bbPrimes n k, Real.log p) = theta (10*(n:ℝ)) - theta ((n:ℝ)/k) := by
  let A := (Ioc 0 (10*n)).filter Nat.Prime
  let B := (Ioc 0 (n/k)).filter Nat.Prime
  have hs : B ⊆ A := by
    apply filter_subset_filter
    exact Ioc_subset_Ioc_right (le_trans (Nat.div_le_self n k) (by omega))
  have he : bbPrimes n k = A \ B := by
    ext p
    simp only [bbPrimes,A,B,mem_filter,mem_Ioc,mem_sdiff,Nat.le_div_iff_mul_le (by omega : 0 < k)]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun h' => (not_lt_of_ge h'.1.2) h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2,lt_of_not_ge (fun h' => h.2 ⟨⟨h.1.1.1,h'⟩,h.1.2⟩)⟩⟩
  rw [theta,theta,bb_floor,Nat.floor_div_natCast,Nat.floor_natCast,eq_sub_iff_add_eq,he]
  exact sum_sdiff hs

private theorem bb_T_upper (n k : ℕ) (hk : 10 ≤ k) (l : List (ℚ × ℚ))
    (hl : ∀ s ∈ l, (1:ℚ) ≤ s.1*n ∧ s.1 ≤ 10) (hb : balance l = 0) :
    T l n ≤ (∑ p ∈ bbPrimes n k, (W l (p/n):ℝ)*Real.log p) +
      (loss l:ℝ)*(psi (10*(n:ℝ)) - theta (10*(n:ℝ)) + theta ((n:ℝ)/k)) := by
  let I := Ioc 0 (10*n)
  have sub : bbPrimes n k ⊆ I := filter_subset _ _
  have hel (p : ℕ) (hp : p ∈ bbPrimes n k) : Λ p = Real.log p :=
    vonMangoldt_apply_prime (mem_filter.mp hp).2.1
  have hψ : psi (10*(n:ℝ)) = ∑ q ∈ I, Λ q := by
    unfold psi I
    rw [bb_floor]
  have hsum : (∑ q ∈ I \ bbPrimes n k, Λ q) =
      psi (10*(n:ℝ)) - theta (10*(n:ℝ)) + theta ((n:ℝ)/k) := by
    have h := sum_sdiff (f:=fun q => Λ q) sub
    rw [sum_congr rfl hel, bb_prime_sum n k hk, ← hψ] at h
    linarith
  have hsmall : (∑ q ∈ I \ bbPrimes n k, (W l (q/n):ℝ)*Λ q) ≤
      (loss l:ℝ)*(∑ q ∈ I \ bbPrimes n k, Λ q) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    have hw := W_bound_aux l (q/n)
    rw [hb,zero_div,zero_add] at hw
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) vonMangoldt_nonneg
  rw [hsum] at hsmall
  rw [bb_T_sum n l hl, ← sum_sdiff sub, add_comm]
  refine add_le_add ?_ hsmall
  apply sum_le_sum
  intro p hp
  rw [hel p hp]

private theorem bb_log_sqrt {x : ℝ} (hx : 10^21 ≤ x) :
    Real.log x ≤ Real.sqrt x / 400000000 := by
  have hp : 0 < x := by linarith
  have hs : 3*10^10 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) hp.le).mpr
    linarith
  have hr : 0 < Real.sqrt x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 10^10 by positivity)
  rw [Real.log_div hr.ne' (by norm_num),Real.log_sqrt hp.le,Real.log_pow] at h
  have hu := Real.log_le_log (by norm_num : (0:ℝ) < 10) (by norm_num : (10:ℝ) ≤ 2^4)
  rw [Real.log_pow] at hu
  norm_num at hu h
  linarith [Real.log_two_lt_d9]

private theorem bb_upper_error {N K L : ℝ} (hn : 10^20 ≤ N) (hk : 0 < K)
    (hl : 0 ≤ L) (hl' : L ≤ 100000) :
    100000*(Real.log (10*N)+1) +
      L*(psi (10*N) - theta (10*N) + theta (N/K)) ≤ (1.39*L/K + 0.01)*N := by
  have hp : 1 ≤ 10*N := by linarith
  have hN : 0 < N := by linarith
  have hs := bb_log_sqrt (show 10^21 ≤ 10*N by linarith)
  have h₁ := (abs_le.mp (abs_psi_sub_theta_le_sqrt_mul_log hp)).2
  have h₂ := theta_le_log4_mul_x (show 0 ≤ N/K by positivity)
  have hb : Real.log 4 ≤ 1.39 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hd := mul_le_mul_of_nonneg_right hb (show 0 ≤ N/K by positivity)
  have ht := mul_le_mul_of_nonneg_left (h₂.trans hd) hl
  rw [show L*(1.39*(N/K))=1.39*L/K*N by ring] at ht
  have he := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (10*N))
  rw [← mul_div_assoc, ← sq, Real.sq_sqrt (by linarith : 0 ≤ 10*N)] at he
  have hsmall : Real.sqrt (10*N) ≤ 10*N := by
    nlinarith only [hp,Real.sq_sqrt (show 0 ≤ 10*N by linarith),sq_nonneg (Real.sqrt (10*N)-1)]
  have hx : psi (10*N) - theta (10*N) ≤ 2*(10*N)/400000000 := by
    linarith only [h₁,he]
  have hy := (mul_le_mul_of_nonneg_left hx hl).trans
    (mul_le_mul_of_nonneg_right hl' (by linarith))
  linarith only [hn,ht,hs,hsmall,hy]

theorem bb_prime_lower (n k : ℕ) (hn : 10^20 ≤ n) (hk : 10 ≤ k) (hk' : k ≤ 1000000)
    (l : List (ℚ × ℚ)) (hl : ∀ s ∈ l, (1:ℚ)/(2*k) ≤ s.1 ∧ s.1 ≤ 10)
    (hs : Elem.norm l ≤ 100000) (hb : balance l = 0) :
    mass l * (n:ℝ) - (1.39*(loss l:ℝ)/k + 0.01)*n ≤
       ∑ p ∈ bbPrimes n k, (W l (p/n):ℝ)*Real.log p := by
  have hn' : 10^20 ≤ (n:ℝ) := by exact_mod_cast hn
  have hkn : (2:ℚ)*k ≤ n := by exact_mod_cast (show 2*k ≤ n by omega)
  have hkq : 0 < (k:ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hl' : ∀ s ∈ l, (1:ℚ) ≤ s.1*n ∧ s.1 ≤ 10 := by
    intro s h
    obtain ⟨hd,hd'⟩ := hl s h
    exact ⟨((div_le_iff₀ (by positivity)).mp hd).trans
      (mul_le_mul_of_nonneg_left hkn ((by positivity : (0:ℚ) ≤ 1/(2*k)).trans hd)),hd'⟩
  have ht := bb_T_bound l (show (0:ℚ) < n by exact_mod_cast (show 0 < n by omega)) hl'
  rw [hb,Rat.cast_zero,zero_mul,add_zero,Rat.cast_natCast] at ht
  have hnorm := mul_le_mul_of_nonneg_right (by exact_mod_cast hs : (Elem.norm l:ℝ) ≤ 100000)
    (show 0 ≤ Real.log (10*(n:ℝ))+1 by linarith [Real.log_nonneg (show 1 ≤ 10*(n:ℝ) by linarith)])
  have hu := bb_T_upper n k hk l hl' hb
  have he := bb_upper_error hn' (show 0 < (k:ℝ) by exact_mod_cast hkq)
    (show 0 ≤ (loss l:ℝ) by exact_mod_cast (bb_loss l).1)
    (by exact_mod_cast (bb_loss l).2.trans hs)
  linarith only [ht,hnorm,hu,he]

end FourOnes.BB
end

section
namespace FourOnes.BB
open FourOnes.Pade FourOnes.Pade.Polynomials FourOnesAnalytic

private theorem choose_low {p T R j : ℕ} (hp : p.Prime)
    (hj : j ≤ T) (h : j%p + p ≤ T%p + R%p) :
    p ∣ (T+R-j).choose R := by
  let _ : Fact p.Prime := ⟨hp⟩
  have e : (T+R-j)%p = (T%p+R%p-j%p)%p :=
    Nat.ModEq.sub (by omega) (by omega)
      ((Nat.mod_modEq T p).symm.add (Nat.mod_modEq R p).symm)
      (Nat.mod_modEq j p).symm
  have h₁ := Nat.mod_lt T hp.pos
  have h₂ := Nat.mod_lt R hp.pos
  have hlt : (T+R-j)%p < R%p := by
    rw [e,Nat.mod_eq_sub_mod (by omega : T%p+R%p-j%p ≥ p),
      Nat.mod_eq_of_lt (by omega : T%p+R%p-j%p-p < p)]
    omega
  have hc := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n:=T+R-j) (k:=R) (p:=p)
  rw [Nat.choose_eq_zero_of_lt hlt,zero_mul] at hc
  exact Nat.modEq_zero_iff_dvd.mp hc

private theorem scaled_high {p R j δ : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : (p+1)/2 ≤ R%p) (hj : R%p+δ-(p+1)/2 < j%p) :
    (p:ℤ) ∣ scaled (R+δ) j := by
  have hs : LowDigit.Scaled 4 (((R+δ:ℕ):ℚ)-1/2) := by
    intro n
    rw [Int.cast_ofNat]
    exact falling_minus_integral (R+δ) n
  have hv : (p:ℤ) ∣ (4*((R+δ:ℕ):ℤ)-2) - 4*((R%p+δ-(p+1)/2 : ℕ):ℤ) := by
    have hd := (Nat.mod_modEq R p).dvd
    have he : 2*((p+1)/2) = p+1 := by obtain ⟨k,hk⟩ := ho; omega
    have he' : (2:ℤ)*(((p+1)/2:ℕ):ℤ) = (p:ℤ)+1 := by exact_mod_cast he
    rw [Nat.cast_sub (by omega : (p+1)/2 ≤ R%p+δ),Nat.cast_add,Nat.cast_add]
    convert dvd_add (dvd_mul_of_dvd_right hd (4:ℤ)) (dvd_mul_left (p:ℤ) 2) using 1
    all_goals first | rfl | linarith only [he']
  obtain ⟨z,hz,hd⟩ := hs.dvd hp (by push_cast;ring) hj hv
  have he : scaled (R+δ) j = z := by
    apply Int.cast_injective (α:=ℚ)
    rw [scaled_cast,hz,Int.cast_ofNat,falling_choose]
  rwa [he]

theorem prime_coeff_A {p T R δ : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : (p+1)/2 ≤ T%p) (hr : (p+1)/2 ≤ R%p) (hδ : δ ≤ 1) (j : ℕ) :
    (p:ℤ) ∣ (A T R (R+δ)).coeff j := by
  rw [coeff_A]
  split
  next hj =>
    by_cases hi : R%p+δ-(p+1)/2 < j%p
    · exact dvd_mul_of_dvd_right (scaled_high hp ho hr hi) _
    · have he : 2*((p+1)/2) = p+1 := by obtain ⟨k,hk⟩ := ho; omega
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (choose_low hp hj (by omega))) _
  next => exact dvd_zero _

theorem prime_coeff_P {p T R : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : (p+1)/2 ≤ T%p) (hr : (p+1)/2 ≤ R%p) (j : ℕ) :
    (p:ℤ) ∣ (P T R).coeff j :=
  prime_coeff_A (δ:=1) hp ho ht hr le_rfl j

theorem prime_coeff_Q {p T R : ℕ} (hp : p.Prime) (ho : Odd p)
    (ht : (p+1)/2 ≤ T%p) (hr : (p+1)/2 ≤ R%p) (j : ℕ) :
    (p:ℤ) ∣ (Q T R).coeff j :=
  prime_coeff_A (δ:=0) hp ho hr ht (by decide) j

end FourOnes.BB
end

section
/-! ## Power series and cancellation of coefficients -/

namespace FourOnesAnalytic.Series
open Finset PowerSeries
noncomputable section

theorem half_eq (R k : ℕ) : halfChoose R k = Ring.choose ((R:ℚ)+1/2) k :=
  falling_choose _ _

theorem shift (t : ℚ) (k : ℕ) :
    ((k:ℚ)+1)*Ring.choose t (k+1) = t*Ring.choose (t-1) k := by
  simpa [nsmul_eq_mul] using
    Ring.choose_smul_choose t (show 1 ≤ k+1 by omega)

theorem back (t : ℚ) (k : ℕ) :
    (t-k)*Ring.choose t k = t*Ring.choose (t-1) k := by
  have he : (k:ℚ) * Ring.choose t k = t * (Ring.choose t k - Ring.choose (t-1) k) := by
    cases k with
    | zero => simp
    | succ k =>
      have hs : Ring.choose t (k+1) = Ring.choose (t-1) k + Ring.choose (t-1) (k+1) := by
        simpa only [sub_add_cancel] using Ring.choose_succ_succ (t-1) k
      rw [Nat.cast_succ, shift, hs]
      ring
  linarith

def rootSeries : PowerSeries ℚ := binomialSeries ℚ (1/2:ℚ)
def invSeries : PowerSeries ℚ := binomialSeries ℚ (-1/2:ℚ)

theorem inv_root : invSeries * rootSeries = 1 := by
  rw [invSeries, rootSeries, ← binomialSeries_add, show (-1/2:ℚ)+1/2 = 0 by norm_num,
    binomialSeries_zero]

theorem root_sq : rootSeries * rootSeries = 1 + X := by
  rw [rootSeries, ← binomialSeries_add, show (1/2:ℚ)+1/2 = ((1:ℕ):ℚ) by norm_num,
    binomialSeries_nat, pow_one]

theorem coeff_root (k : ℕ) : coeff k rootSeries = halfChoose 0 k := by
  simp [rootSeries, half_eq]

theorem coeff_inv (k : ℕ) : coeff k invSeries = fallingBinom (-1/2) k := by
  simp [invSeries, falling_choose]

def conv (f : ℚ → ℚ) (R n : ℕ) : ℚ :=
  ∑ p ∈ antidiagonal n,
    Ring.choose ((R:ℚ)+1/2) p.1 * f p.1 * Ring.choose (-1/2:ℚ) p.2

def Vanish (f : ℚ → ℚ) (d : ℕ) : Prop :=
  ∀ (u : ℚ) (R n : ℕ), d ≤ R → R < n → conv (fun x => f (x+u)) R n = 0

theorem vanish_one : Vanish (fun _ => 1) 0 := by
  intro u R n _ h
  simp only [conv,mul_one,← Ring.add_choose_eq n (Commute.all ((R:ℚ)+1/2) (-1/2))]
  rw [show (R:ℚ)+1/2+-1/2 = R by ring, Ring.choose_natCast, Nat.choose_eq_zero_of_lt h,
    Nat.cast_zero]

theorem conv_mul (f : ℚ → ℚ) (R n : ℕ) :
    conv (fun x => f x * x) (R+1) (n+1) =
    ((R:ℚ)+1+1/2) * conv (fun x => f (x+1)) R n := by
  rw [conv, Finset.Nat.sum_antidiagonal_succ,conv, mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
  refine sum_congr rfl fun p _ => ?_
  have h := shift ((R:ℚ)+1+1/2) p.1
  rw [show (R:ℚ)+1+1/2-1 = R+1/2 by ring] at h
  rw [show ∀ x y z w : ℚ, x*(y*z)*w = z*x*(y*w) by intros; ring, h]
  ring

theorem Vanish.mul {f : ℚ → ℚ} {d : ℕ} (h : Vanish f d) (L D : ℚ) :
    Vanish (fun x => f x * (x-L) / D) (d+1) := by
  intro u R n hr hn
  cases R with
  | zero => omega
  | succ R =>
    cases n with
    | zero => omega
    | succ n =>
      have ha := conv_mul (fun x => f (x+u)) R n
      simp only [add_assoc] at ha
      rw [h (1+u) R n (by omega) (by omega),mul_zero] at ha
      have hb := h u (R+1) (n+1) (by omega) hn
      calc
        _ = (conv (fun x => f (x+u)*x) (R+1) (n+1) +
          (u-L)*conv (fun x => f (x+u)) (R+1) (n+1)) / D := by
            unfold conv
            rw [mul_sum,← sum_add_distrib,div_eq_mul_inv _ D,sum_mul]
            refine sum_congr rfl fun p _ => ?_
            ring
        _ = 0 := by rw [ha,hb]; ring

private theorem mul_falling {P : (ℚ → ℚ) → ℕ → Prop}
    (step : ∀ {f d}, P f d → ∀ L D : ℚ, P (fun x => f x * (x-L) / D) (d+1))
    {f : ℚ → ℚ} {d : ℕ} (h : P f d) (L : ℚ) (m : ℕ) :
    P (fun x => f x * fallingBinom (x-L) m) (d+m) := by
  induction m with
  | zero => simpa [fallingBinom] using h
  | succ m ih =>
    have e : (fun x => f x * fallingBinom (x-L) (m+1)) =
        (fun x => f x * fallingBinom (x-L) m * (x-(L+m)) / ((m:ℚ)+1)) := by
      funext x
      rw [fallingBinom,fallingBinom,prod_range_succ,Nat.factorial_succ]
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [e]
    exact step ih _ _

theorem Vanish.fall_mul {f : ℚ → ℚ} {d : ℕ} (h : Vanish f d) (L : ℚ) (m : ℕ) :
    Vanish (fun x => f x * fallingBinom (x-L) m) (d+m) :=
  mul_falling Vanish.mul h L m

def cSeries (r : Window) : PowerSeries ℚ := PowerSeries.mk r.C
def qSeries (r : Window) : PowerSeries ℚ := cSeries r * invSeries

theorem q_root (r : Window) : qSeries r * rootSeries = cSeries r := by
  rw [qSeries,mul_assoc,inv_root,mul_one]

theorem coeff_c (r : Window) (n : ℕ) : coeff n (cSeries r) = r.C n := coeff_mk _ _

theorem coeff_q (r : Window) (n : ℕ) :
    coeff n (qSeries r) = ∑ k ∈ range (n+1), r.C k * fallingBinom (-1/2) (n-k) := by
  rw [qSeries,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_c,coeff_inv]

theorem q_zero (r : Window) {n : ℕ} (hn : r.R < n) : coeff n (qSeries r) = 0 := by
  have hg : Vanish (gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2)) r.R := by
    have h := (((vanish_one.fall_mul (r.L 0) (r.k-r.L 0)).fall_mul
      ((r.k+1 : ℕ):ℚ) r.K).fall_mul (r.L 1) (r.W 1)).fall_mul (r.L 2) (r.W 2)
    simp only [one_mul,zero_add,r.degree_formula] at h
    exact h
  have he := hg 0 r.R n le_rfl hn
  rw [qSeries,coeff_mul]
  simpa only [conv,add_zero,coeff_c,Window.C,half_eq,coeff_inv,falling_choose] using he

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic
namespace AtLeast

theorem neg {a : ℚ} {w : ℤ} (h : AtLeast w a) : AtLeast w (-a) := by
  simpa only [AtLeast,neg_eq_zero,padicValRat.neg]

theorem sub {a b : ℚ} {w : ℤ} (h : AtLeast w a) (g : AtLeast w b) : AtLeast w (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem int (a : ℤ) : AtLeast 0 (a:ℚ) :=
  Or.inr (by rw [padicValRat.of_int];omega)

theorem rat_one : AtLeast 0 1 := by simpa using int 1

theorem rat_two (a : ℕ) : AtLeast a ((2:ℚ)^a) := by
  have h : padicValRat 2 2 = 1 := by exact_mod_cast padicValRat.self (p := 2) (by decide)
  right
  rw [padicValRat.pow,h,mul_one]

theorem mul_right {a b : ℚ} {w : ℤ} (h : AtLeast w a) (g : AtLeast 0 b) :
    AtLeast w (a*b) := by simpa only [add_zero] using h.mul g

theorem mul_left {a b : ℚ} {w : ℤ} (h : AtLeast w a) (g : AtLeast 0 b) :
    AtLeast w (b*a) := by rw [mul_comm]; exact h.mul_right g

theorem pow {a : ℚ} (h : AtLeast 0 a) (n : ℕ) : AtLeast 0 (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact rat_one
  | succ n ih => rw [pow_succ]; exact ih.mul_right h

end AtLeast

namespace Series
open Finset PowerSeries
noncomputable section

def Approx (w : ℤ) (x y : ℚ) := AtLeast w (x-y)

namespace Approx
variable {w v : ℤ} {x y x' y' z : ℚ}
theorem refl (x : ℚ) : Approx w x x := Or.inl (sub_self _)

theorem mono (h : Approx w x y) (hw : v ≤ w) : Approx v x y :=
  AtLeast.mono h hw

theorem symm (h : Approx w x y) : Approx w y x := by
  unfold Approx at *
  rw [← neg_sub]
  exact h.neg

theorem trans (h : Approx w x y) (g : Approx w y z) : Approx w x z := by
  unfold Approx at *
  rw [← sub_add_sub_cancel x y z]
  exact h.add g

theorem right (h : Approx w x y) (g : AtLeast 0 z) : Approx w (x*z) (y*z) := by
  unfold Approx at *
  rw [← sub_mul]
  exact h.mul_right g

theorem left (h : Approx w x y) (g : AtLeast 0 z) : Approx w (z*x) (z*y) := by
  unfold Approx at *
  rw [← mul_sub]
  exact h.mul_left g

theorem mul (h : Approx w x y) (h' : Approx w x' y')
    (g : AtLeast 0 x') (f : AtLeast 0 y) : Approx w (x*x') (y*y') :=
  (h.right g).trans (h'.left f)

theorem sum {α : Type*} {s : Finset α} {f g : α → ℚ}
    (h : ∀ i ∈ s, Approx w (f i) (g i)) : Approx w (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold Approx at *
  rw [← sum_sub_distrib]
  exact AtLeast.sum h
end Approx

def term (z : ℚ) (f : PowerSeries ℚ) (k : ℕ) := coeff k f * z^k
def trunc (z : ℚ) (f : PowerSeries ℚ) (N : ℕ) := ∑ k ∈ range N, term z f k
def Good (A : ℕ) (z : ℚ) (f : PowerSeries ℚ) := ∀ k : ℕ, AtLeast (A*k:ℕ) (term z f k)

theorem term_mul (z : ℚ) (f g : PowerSeries ℚ) (n : ℕ) :
    term z (f*g) n = ∑ p ∈ antidiagonal n, term z f p.1 * term z g p.2 := by
  rw [term,coeff_mul,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp,pow_add]
  unfold term
  ring

variable {z : ℚ} {f g : PowerSeries ℚ} {A : ℕ}

theorem Good.integral (h : Good A z f) (N : ℕ) : AtLeast 0 (trunc z f N) := by
  exact AtLeast.sum (fun k _ => (h k).mono (by omega))

theorem Good.mul (h : Good A z f) (h' : Good A z g) : Good A z (f*g) := by
  intro k
  rw [term_mul]
  apply AtLeast.sum
  intro p hp
  rw [← mem_antidiagonal.mp hp,mul_add,Nat.cast_add]
  exact (h _).mul (h' _)

theorem Good.tail (h : Good A z f) {m N : ℕ} (hm : m ≤ N) :
    Approx (A*m:ℕ) (trunc z f N) (trunc z f m) := by
  unfold Approx trunc
  rw [sum_range_sub_sum_range hm]
  apply AtLeast.sum
  intro i hi
  exact (h i).mono (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (mem_filter.mp hi).2))

theorem Good.product (h : Good A z f) (h' : Good A z g) (N : ℕ) :
    Approx (A*N:ℕ) (trunc z f N * trunc z g N) (trunc z (f*g) N) := by
  let b := range N ×ˢ range N
  let p := fun a : ℕ × ℕ => a.1 + a.2 < N
  let t := fun a : ℕ × ℕ => term z f a.1 * term z g a.2
  have eq : b.filter p = (range N).biUnion antidiagonal := by
    ext a
    simp only [b,p,mem_filter,mem_product,mem_range,mem_biUnion,Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · exact fun h => ⟨_,h.2,rfl⟩
    · rintro ⟨j,hj,he⟩
      omega
  have dis : (↑(range N) : Set ℕ).PairwiseDisjoint (antidiagonal : ℕ → Finset (ℕ × ℕ)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun a hi hj =>
      hij ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  have e : trunc z (f*g) N = ∑ a ∈ b.filter p, t a := by
    rw [eq,sum_biUnion dis]
    exact sum_congr rfl fun i _ => term_mul z f g i
  have d : trunc z f N * trunc z g N = ∑ a ∈ b, t a := by
    rw [sum_product]
    simp only [trunc,t,sum_mul,mul_sum]
    exact sum_comm
  unfold Approx
  rw [e,d,← sum_filter_add_sum_filter_not b p t,add_sub_cancel_left]
  apply AtLeast.sum
  intro a ha
  have hn : N ≤ a.1+a.2 := Nat.le_of_not_lt (mem_filter.mp ha).2
  have hv := Nat.mul_le_mul_left A hn
  rw [Nat.mul_add] at hv
  exact ((h a.1).mul (h' a.2)).mono (by omega)

theorem trunc_one_X (z : ℚ) {N : ℕ} (hn : 2 ≤ N) :
    trunc z (1+X) N = 1+z := by
  have h : trunc z (1+X) 2 = 1+z := by
    simp [trunc,term,sum_range_succ,coeff_one,coeff_X]
  rw [← h]
  symm
  refine sum_subset (range_mono hn) fun i _ hi => ?_
  have h2 := mt mem_range.mpr hi
  simp [term,coeff_one,coeff_X,show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem Good.root_square (h : Good A z rootSeries) {N : ℕ} (hn : 2 ≤ N) :
    Approx (A*N:ℕ) ((trunc z rootSeries N)^2) (1+z) := by
  have d := h.product h N
  rw [root_sq,trunc_one_X z hn, ← sq] at d
  exact d

end
end Series
end FourOnesAnalytic
end

section
namespace FourOnesAnalytic.Series
open Finset PowerSeries
noncomputable section

def z (A : ℕ) := (2:ℚ)^(A+2)
def D (A : ℕ) := 1+z A
def u (A B : ℕ) := z B / D A

theorem D_pos (A : ℕ) : 0 < D A := by unfold D z; positivity
theorem D_val (A : ℕ) : padicValRat 2 (D A) = 0 := by
  simpa [unitTerm,D,z] using (unitTerm_val A 0 1).2

theorem D_int (A : ℕ) : AtLeast 0 (D A) := Or.inr (D_val A).ge

theorem D_inv_int (A : ℕ) : AtLeast 0 (D A)⁻¹ := by
  right
  rw [padicValRat.inv, D_val, neg_zero]

theorem good_root (A : ℕ) : Good A (z A) rootSeries := by
  intro k
  rw [term,coeff_root]
  exact weighted_binom A 0 k

theorem good_outer (A B : ℕ) : Good B (u A B) rootSeries := by
  intro k
  rw [term,coeff_root,u,div_eq_mul_inv,mul_pow,← mul_assoc]
  exact (weighted_binom B 0 k).mul_right ((D_inv_int A).pow _)

theorem good_inv (A : ℕ) : Good A (z A) invSeries := by
  intro k
  have he : coeff k invSeries = halfChoose 0 k * ((1-2*(k:ℤ) : ℤ):ℚ) := by
    rw [coeff_inv,falling_choose,half_eq,Nat.cast_zero,zero_add]
    push_cast
    have hb := back (1/2) k
    rw [show (1:ℚ)/2-1 = -1/2 by norm_num] at hb
    linarith
  rw [term,he,mul_right_comm]
  exact (weighted_binom A 0 k).mul_right (AtLeast.int _)

theorem good_c (r : Window) (A : ℕ) : Good A (z A) (cSeries r) := by
  intro k
  obtain ⟨g,hg⟩ := gap_integral (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) k
  rw [term,coeff_c,Window.C,hg,mul_right_comm]
  exact (weighted_binom A r.R k).mul_right (AtLeast.int _)

theorem good_q (r : Window) (A : ℕ) : Good A (z A) (qSeries r) :=
  (good_c r A).mul (good_inv A)

theorem q_value (r : Window) (A : ℕ) {N : ℕ} (hN : r.R < N) :
    r.qValue A = (D A)^r.J * trunc (z A) (qSeries r) N := by
  have he : trunc (z A) (qSeries r) (r.R+1) = trunc (z A) (qSeries r) N := by
    refine sum_subset (range_mono hN) fun i _ hi => ?_
    have h := mt mem_range.mpr hi
    rw [term,q_zero r (by omega : r.R < i),zero_mul]
  rw [← he,Window.qValue,D,trunc]
  refine congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
  rw [term,coeff_q,mul_comm,z]

theorem sign {c x : ℕ} {y : ℚ} (hx : Odd x)
    (h : Approx c ((x:ℚ)^2) (y^2)) :
    ∃ X : ℤ, (X = x ∨ X = -(x:ℤ)) ∧ Approx ((c:ℤ)-1) X y := by
  have hodd : ¬2 ∣ x := by rw [Nat.odd_iff] at hx; omega
  have hn : (x:ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hv : padicValRat 2 (x:ℚ) = 0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hodd, Nat.cast_zero]
  have h2 : padicValRat 2 2 = 1 := by exact_mod_cast padicValRat.self (p := 2) (by decide)
  have hlow : ¬ AtLeast 2 ((x:ℚ)-y) ∨ ¬ AtLeast 2 ((x:ℚ)+y) := by
    by_contra! bad
    have hz := bad.1.add bad.2
    rw [show (x:ℚ)-y+(x+y) = 2*x by ring] at hz
    have hh := hz.resolve_left (mul_ne_zero (by norm_num) hn)
    rw [padicValRat.mul (by norm_num) hn,h2,hv] at hh
    omega
  have split {a b : ℚ} (hab : AtLeast c (a*b)) (ha : ¬AtLeast 2 a) :
      AtLeast ((c:ℤ)-1) b := by
    by_cases hb : b = 0
    · exact Or.inl hb
    have hn' : a ≠ 0 := fun h => ha (Or.inl h)
    have hu : ¬ 2 ≤ padicValRat 2 a := fun h => ha (Or.inr h)
    have hv' := hab.resolve_left (mul_ne_zero hn' hb)
    rw [padicValRat.mul hn' hb] at hv'
    exact Or.inr (by omega)
  unfold Approx at h
  rw [sq_sub_sq,mul_comm] at h
  rcases hlow with hl | hl
  · refine ⟨-(x:ℤ), Or.inr rfl, ?_⟩
    rw [Approx,Int.cast_neg,Int.cast_natCast, ← neg_add']
    exact (split h hl).neg
  · refine ⟨x, Or.inl rfl, ?_⟩
    rw [Approx,Int.cast_natCast]
    rw [mul_comm] at h
    exact split h hl

theorem signed_product {A B c x N : ℕ} (ha : 12 ≤ A) (hab : A < B) (hbc : B+2 < c)
    (hsq : x^2=1+2^(A+2)+2^(B+2)+2^c) (hn : c ≤ N) :
    ∃ X : ℤ, (X=x ∨ X= -(x:ℤ)) ∧
      Approx ((c:ℤ)-1) X (trunc (z A) rootSeries N * trunc (u A B) rootSeries N) := by
  have hx : Odd x := by
    rw [← Nat.odd_pow_iff (e:=2) (by decide),hsq,Nat.odd_iff]
    obtain ⟨d,hd⟩ : ∃ d, c = d+1 := ⟨c-1,by omega⟩
    rw [hd,pow_succ 2 (A+1),pow_succ 2 (B+1),pow_succ 2 d]
    omega
  apply sign hx
  have h₁ := ((good_root A).root_square (N:=N) (by omega)).mono
    (show (c:ℤ) ≤ ↑(A*N) by exact_mod_cast hn.trans (Nat.le_mul_of_pos_left N (by omega : 0<A)))
  have h₂ := ((good_outer A B).root_square (N:=N) (by omega)).mono
    (show (c:ℤ) ≤ ↑(B*N) by exact_mod_cast hn.trans (Nat.le_mul_of_pos_left N (by omega : 0<B)))
  have hm := h₁.mul h₂ (((good_outer A B).integral N).pow _) (D_int A)
  have he : (1+z A)*(1+u A B) = D A + z B := by
    change D A * (1 + z B / D A) = _
    rw [mul_add,mul_one,mul_div_cancel₀ _ (D_pos A).ne']
  rw [mul_pow]
  apply Approx.trans _ hm.symm
  rw [he,Approx,← Nat.cast_pow,hsq]
  push_cast
  rw [D,z,z,add_sub_cancel_left]
  exact AtLeast.rat_two c

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic
namespace Series
open Finset PowerSeries
noncomputable section

theorem sum_indices (r : Window) (M : ℕ → ℕ) (f : ℕ × ℕ → ℚ) :
    (∑ p ∈ r.indices M, f p) =
    ∑ j ∈ range (r.J+1), ∑ i ∈ range (M j), f (j,i) := by
  symm
  rw [sum_sigma' (σ:=fun _ => ℕ)]
  refine sum_bij (fun a _ => (a.1,a.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simpa [mem_sigma,r.mem_indices,Nat.lt_succ_iff] using hp
  · rintro ⟨i,k⟩ _ ⟨j,l⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  · rintro ⟨j,i⟩ h
    refine ⟨⟨j,i⟩,?_,rfl⟩
    simpa [mem_sigma,r.mem_indices,Nat.lt_succ_iff] using h
  · exact fun _ _ => rfl

def outer (r : Window) (A B j : ℕ) : ℚ :=
  term (u A B) rootSeries j * D A ^ r.J

theorem outer_at (r : Window) (A B j : ℕ) :
    AtLeast (B*j:ℕ) (outer r A B j) :=
  (good_outer A B j).mul_right ((D_int A).pow _)

theorem row_term (r : Window) (A B j i : ℕ) (hj : j ≤ r.J) :
    r.term A B (j,i) = outer r A B j * term (z A) (cSeries r) i := by
  have he : u A B ^ j * D A ^ r.J = z B ^ j * D A ^ (r.J-j) := by
    rw [u,div_pow,div_eq_mul_inv,mul_assoc,← pow_sub_mul_pow (D A) hj]
    rw [mul_comm (D A ^ (r.J - j)), ← mul_assoc (D A ^ j)⁻¹]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (D_pos A).ne'),one_mul]
  rw [outer,term,mul_assoc _ (u A B ^ j),he,coeff_root,term,coeff_c,Window.C]
  unfold Window.term coeffTerm D z
  dsimp only
  ring

theorem expand (r : Window) (A B : ℕ) (M : ℕ → ℕ) :
    (∑ p ∈ r.indices M, r.term A B p) =
    ∑ j ∈ range (r.J+1), outer r A B j * trunc (z A) (cSeries r) (M j) := by
  rw [sum_indices]
  refine sum_congr rfl fun j hj => ?_
  rw [trunc,mul_sum]
  exact sum_congr rfl fun i _ => row_term r A B j i (Nat.le_of_lt_succ (mem_range.mp hj))

def precision (r : Window) (A : ℕ) : ℤ := ↑(A*(r.k+r.K)) - (6:ℤ)

theorem inner_tail (r : Window) {A B N : ℕ}
    (hN : (A:ℚ)*r.N = (B:ℚ)+2) (hb : ∀ j ≤ r.J, r.U j < N) :
    Approx (precision r A)
      (trunc (u A B) rootSeries (r.J+1) * D A ^ r.J * trunc (z A) (cSeries r) N)
      (∑ p ∈ r.indices (fun j => r.U j+1), r.term A B p) := by
  rw [expand,trunc,sum_mul,sum_mul]
  apply Approx.sum
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hj2 := h.trans r.rows
  have hw := r.weight hN h (Nat.lt_succ_self _)
  rw [Nat.add_mul] at hw
  have rem := (good_c r A).tail (hb j h)
  unfold Approx at *
  rw [outer,← mul_sub]
  apply ((outer_at r A B j).mul rem).mono
  unfold precision
  omega

theorem outer_tail (r : Window) {A B N : ℕ}
    (hN : (A:ℚ)*r.N = (B:ℚ)+2) (ht : r.t ≤ (r.J:ℚ)+1) (hJ : r.J < N) :
    Approx (precision r A)
      (trunc (u A B) rootSeries N * D A ^ r.J * trunc (z A) (cSeries r) N)
      (trunc (u A B) rootSeries (r.J+1) * D A ^ r.J * trunc (z A) (cSeries r) N) := by
  have hw := r.outer_tail hN ht (Nat.lt_succ_self _)
  have h := (good_outer A B).tail hJ
  exact ((h.right ((D_int A).pow _)).right ((good_c r A).integral N)).mono
    (by unfold precision; omega)

theorem full_product (r : Window) {A B c N : ℕ} {X Q : ℤ} (ha : 12 ≤ A)
    (hw : A*(r.k+r.K) ≤ c) (hn : c ≤ N) (hR : r.R < N)
    (hq : (Q:ℚ) = r.qValue A)
    (hx : Approx ((c:ℤ)-1) X (trunc (z A) rootSeries N * trunc (u A B) rootSeries N)) :
    Approx (precision r A) ((X*Q:ℤ):ℚ)
      (trunc (u A B) rootSeries N * D A ^ r.J * trunc (z A) (cSeries r) N) := by
  rw [Int.cast_mul]
  apply Approx.trans ((hx.right (AtLeast.int Q)).mono (by unfold precision;omega))
  rw [hq,q_value r A hR]
  have e := (good_q r A).product (good_root A) N
  rw [q_root] at e
  have hl := e.left (((good_outer A B).integral N).mul_right ((D_int A).pow r.J))
  have hn' := Nat.le_mul_of_pos_left N (by omega : 0<A)
  convert hl.mono (show precision r A ≤ (A*N:ℕ) by unfold precision;omega) using 1
  ring

theorem row_t {A B c : ℕ} (s : Setup A B c) :
    s.r.t * ((B:ℚ)+2) ≤ c := by
  have h := s.chosen
  change (Window.rowData s.index).1 * ((B:ℚ)+2) ≤ c
  rcases h with ⟨h,_,hc,_⟩|⟨h,_,hc,_⟩|⟨h,_,hc,_⟩|⟨h,_,hc,_⟩|⟨h,_,hc,_⟩|⟨h,_,hc,_⟩ <;>
    rw [h] <;> norm_num [Window.rowData] <;> try exact_mod_cast hc
  have hc' : (3:ℚ)*((B:ℚ)+2) ≤ 2*c := by exact_mod_cast hc
  linarith

theorem row_weight {A B c : ℕ} (s : Setup A B c) (hN : (A:ℚ)*s.r.N = (B:ℚ)+2) :
    A * (s.r.k+s.r.K) ≤ c := by
  have h := (s.r.upper_bounds 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero,sub_zero,← s.r.retained_range.2.2] at h
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) A)
  rw [← mul_assoc,hN,mul_comm _ s.r.t,← Nat.cast_mul] at h'
  exact_mod_cast h'.trans (row_t s)

end
end Series
open Series

theorem seriesInput : SeriesInput := by
  intro A B c x ha hab hbc hsq s P Q values
  let N := c+s.r.R+s.r.J+s.r.U 0+s.r.U 1+s.r.U 2+1
  have hN : (A:ℚ)*s.r.N = (B:ℚ)+2 :=
    mul_div_cancel₀ _ (by exact_mod_cast (show A ≠ 0 by omega))
  have ht : s.r.t ≤ (s.r.J:ℚ)+1 := Window.ofRow_outer s.index _ s.big
  have hn : c ≤ N := by unfold N;omega
  have hR : s.r.R < N := by unfold N;omega
  have hJ : s.r.J < N := by unfold N;omega
  have hb : ∀ j ≤ s.r.J, s.r.U j < N := by
    intro j hj
    have hh := hj.trans s.r.rows
    have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hj' with rfl|rfl|rfl <;> unfold N <;> omega
  obtain ⟨X,hX,hx⟩ := signed_product ha hab hbc hsq hn
  refine ⟨X,hX,?_⟩
  exact (full_product s.r ha (row_weight s hN) hn hR values.2 hx).trans
    ((Series.outer_tail s.r hN ht hJ).trans (inner_tail s.r hN hb))

end FourOnesAnalytic
end

section
namespace FourOnesAnalytic.Series
open Finset PowerSeries
noncomputable section

def Mirror (f : ℚ → ℚ) (d : ℕ) : Prop :=
  (∀ u : ℚ, Vanish (fun x => f (u-x)) d) ∧
  ∀ (u : ℚ) (R n m : ℕ), d ≤ R → n+m=R →
    conv (fun x => f (x+u)) R n = conv (fun x => f (R+1/2-x+u)) R m

theorem mirror_one : Mirror (fun _ => 1) 0 := by
  refine ⟨fun _ => vanish_one, ?_⟩
  intro u R n m _ h
  simp only [conv,mul_one,← Ring.add_choose_eq _ (Commute.all ((R:ℚ)+1/2) (-1/2))]
  rw [show (R:ℚ)+1/2+-1/2 = R by ring, Ring.choose_natCast, Ring.choose_natCast,
    Nat.choose_symm_of_eq_add h.symm]

theorem conv_back (f : ℚ → ℚ) (R m : ℕ) :
    conv (fun x => f x * ((R:ℚ)+1+1/2-x)) (R+1) m =
    ((R:ℚ)+1+1/2) * conv f R m := by
  rw [conv,conv,mul_sum]
  simp only [Nat.cast_add,Nat.cast_one]
  refine sum_congr rfl fun p _ => ?_
  have he := back ((R:ℚ)+1+1/2) p.1
  rw [show (R:ℚ)+1+1/2-1 = R+1/2 by ring] at he
  rw [show ∀ x y z w : ℚ, x*(y*z)*w = z*x*(y*w) by intros; ring, he]
  ring

theorem Mirror.step {f : ℚ → ℚ} {d : ℕ} (h : Mirror f d)
    (u : ℚ) (R n m : ℕ) (hr : d ≤ R) (he : n+m=R+1) :
    conv (fun x => f (x+u)*x) (R+1) n =
      conv (fun x => f ((R:ℚ)+1+1/2-x+u)*((R:ℚ)+1+1/2-x)) (R+1) m := by
  rw [conv_back]
  cases n with
  | zero =>
    have h' := h.1 ((R:ℚ)+1+1/2+u) 0 R m hr (by omega)
    simp only [add_zero] at h'
    have e : (fun x => f ((R:ℚ)+1+1/2-x+u)) =
        (fun x => f ((R:ℚ)+1+1/2+u-x)) := by
      funext x; congr 1; ring
    rw [e,h']
    simp [conv]
  | succ n =>
    rw [conv_mul]
    have e : (fun x => f ((R:ℚ)+1+1/2-x+u)) =
        (fun x => f ((R:ℚ)+1/2-x+(1+u))) := by
      funext x; congr 1; ring
    rw [e]
    simp only [add_assoc]
    exact congrArg (_ * ·) (h.2 (1+u) R n m hr (by omega))

theorem conv_linear (f g : ℚ → ℚ) (R m : ℕ) (u L D : ℚ) :
    conv (fun x => f x * (g x+u-L) / D) R m =
    (conv (fun x => f x * g x) R m + (u-L)*conv f R m)/D := by
  unfold conv
  rw [mul_sum,← sum_add_distrib,div_eq_mul_inv _ D,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem Mirror.mul {f : ℚ → ℚ} {d : ℕ} (h : Mirror f d) (L D : ℚ) :
    Mirror (fun x => f x * (x-L) / D) (d+1) := by
  constructor
  · intro u
    have e : (fun x => f (u-x)*(u-x-L)/D) = (fun x => f (u-x)*(x-(u-L))/(-D)) := by
      funext x
      rw [div_neg]
      ring
    rw [e]
    exact (h.1 u).mul _ _
  intro u R n m hr he
  cases R with
  | zero => omega
  | succ R =>
    have a := h.2 u (R+1) n m (by omega) he
    have b := h.step u R n m (by omega) he
    simp only [Nat.cast_succ] at a ⊢
    rw [conv_linear (fun x => f (x+u)) (fun x => x),
        conv_linear (fun x => f ((R:ℚ)+1+1/2-x+u)) (fun x => (R:ℚ)+1+1/2-x),a,b]

theorem Mirror.fall_mul {f : ℚ → ℚ} {d : ℕ} (h : Mirror f d) (L : ℚ) (m : ℕ) :
    Mirror (fun x => f x * fallingBinom (x-L) m) (d+m) :=
  mul_falling Mirror.mul h L m

def revCoeff (r : Window) (d : ℕ) : ℚ := halfChoose r.R d *
  gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) ((r.R:ℚ)+1/2-d)

theorem q_rev (r : Window) {n m : ℕ} (hn : n+m=r.R) :
    coeff n (qSeries r) = ∑ d ∈ range (m+1), revCoeff r d * fallingBinom (-1/2) (m-d) := by
  have hg : Mirror (gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2)) r.R := by
    have h := (((mirror_one.fall_mul (r.L 0) (r.k-r.L 0)).fall_mul
      ((r.k+1 : ℕ):ℚ) r.K).fall_mul (r.L 1) (r.W 1)).fall_mul (r.L 2) (r.W 2)
    simp only [one_mul,zero_add,r.degree_formula] at h
    exact h
  have he := hg.2 0 r.R n m le_rfl hn
  rw [coeff_q]
  simpa only [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,add_zero,Window.C,
    revCoeff,half_eq,falling_choose] using he

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Finset PowerSeries
noncomputable section

theorem fall_bound (t : ℚ) (h : |t| ≤ 1) (k : ℕ) : |fallingBinom t k| ≤ 1 := by
  induction k with
  | zero => simp [fallingBinom]
  | succ k ih =>
    have he : fallingBinom t (k+1) = fallingBinom t k * (t-k) / ((k:ℚ)+1) := by
      rw [fallingBinom,fallingBinom,prod_range_succ,Nat.factorial_succ]
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [he, abs_div, abs_mul,abs_of_pos (show 0 < (k:ℚ)+1 by positivity)]
    apply (div_le_iff₀ (by positivity : (0:ℚ) < k+1)).mpr
    exact mul_le_mul ih (by rw [abs_le] at h ⊢; constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) k])
      (abs_nonneg _) (by norm_num)

theorem z_ge (A : ℕ) : 1 ≤ z A := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)

theorem D_pow {n : ℕ} (A : ℕ) (hn : n ≤ 2) : D A ^ n ≤ (2:ℚ)^(2*(A+3)) := by
  have hm : 1 ≤ D A := by unfold D;linarith [z_ge A]
  have hd : D A ≤ (2:ℚ)^(A+3) := by
    rw [pow_succ 2 (A+2),D]
    change 1 + z A ≤ z A * 2
    linarith [z_ge A]
  rw [mul_comm 2 (A+3),pow_mul]
  exact (pow_le_pow_right₀ hm hn).trans (pow_le_pow_left₀ (D_pos A).le hd _)

theorem bound_sum {f : ℕ → ℚ} {Y H : ℚ} {n : ℕ} (hy : 0 ≤ Y)
    (h : ∀ i < n, |f i| * Y ≤ H) :
    |∑ i ∈ range n, f i| * Y ≤ (n:ℚ)*H := by
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs f (range n)) hy).trans
  rw [sum_mul]
  simpa only [card_range,nsmul_eq_mul] using
    sum_le_card_nsmul (range n) (fun i => |f i| * Y) H (fun i hi => h i (mem_range.mp hi))

theorem q_bound (r : Window) (A : ℕ) {X H : ℚ} (hx : 0 ≤ X) (hh : 0 ≤ H)
    (h : ∀ d ≤ r.R, |revCoeff r d| * z A ^ (r.R-d) * X ≤ H) :
    |trunc (z A) (qSeries r) (r.R+1)| * X ≤ ((r.R:ℚ)+1)^2*H := by
  rw [sq,mul_assoc,trunc,← Nat.cast_one (R:=ℚ),← Nat.cast_add]
  apply bound_sum hx
  intro i hi
  have hi' : i ≤ r.R := by omega
  have hz := z_ge A
  rw [term,q_rev r (Nat.add_sub_of_le hi'), abs_mul,abs_of_nonneg
    (pow_nonneg (by linarith : 0 ≤ z A) _),mul_assoc]
  have hy := mul_nonneg (pow_nonneg (by linarith : 0 ≤ z A) i) hx
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ((r.R-i+1:ℕ):ℚ) ≤ (r.R+1:ℕ) by exact_mod_cast (by omega : r.R-i+1 ≤ r.R+1)) hh)
  apply bound_sum hy
  intro d hd
  have hv : i ≤ r.R-d := by omega
  rw [abs_mul]
  apply le_trans _ (h d (by omega))
  rw [mul_assoc |revCoeff r d| (z A ^ (r.R-d))]
  have hf := fall_bound (-1/2) (by norm_num) (r.R-i-d)
  apply mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hf (abs_nonneg (revCoeff r d)))
    _ hy (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hv) hx

theorem q_value_bound (r : Window) (A : ℕ) {X H : ℚ} (hx : 0 ≤ X) (hh : 0 ≤ H)
    (h : ∀ d ≤ r.R, |revCoeff r d| * z A ^ (r.R-d) * X ≤ H) :
    X * |r.qValue A| ≤ ((r.R:ℚ)+1)^2 * ((2:ℚ)^(2*(A+3))*H) := by
  rw [q_value r A (Nat.lt_succ_self r.R),abs_mul,
    abs_of_nonneg (pow_nonneg (D_pos A).le _)]
  calc
    _ = (D A)^r.J * (|trunc (z A) (qSeries r) (r.R+1)| * X) := by ring
    _ ≤ (2:ℚ)^(2*(A+3)) * (((r.R:ℚ)+1)^2*H) := mul_le_mul
      (D_pow A r.rows) (q_bound r A hx hh h) (mul_nonneg (abs_nonneg _) hx) (by positivity)
    _ = _ := by ring

theorem L_bound (r : Window) {j : ℕ} (hj : j ≤ r.J) : r.L j ≤ 2^r.K := by
  have hu := (r.upper_bounds j hj).1
  have hi := (r.room j hj)
  have ht := mul_le_mul_of_nonneg_left (show r.t-(j:ℚ) ≤ 4 by linarith [r.top, Nat.cast_nonneg (α:=ℚ) j]) (by linarith [r.large] : 0 ≤ r.N)
  have he : (r.U j:ℚ) ≤ 2^r.K := by linarith [(r.scale_iff r.K).mp le_rfl]
  exact le_trans (show r.L j ≤ r.U j by omega) (by exact_mod_cast he)

theorem p_value_bound (r : Window) (A B : ℕ) {H : ℚ} (hh : 0 ≤ H)
    (h : ∀ j ≤ r.J, ∀ i < r.L j, |r.C i| * z A ^ i * z B ^ j ≤ H) :
    |r.pValue A B| ≤ 3 * (2:ℚ)^r.K * ((2:ℚ)^(2*(A+3))*H) := by
  let T := (2:ℚ)^(2*(A+3))*H
  have ht : 0 ≤ T := by unfold T; positivity
  have point (j : ℕ) (hj : j ≤ r.J) (i : ℕ) (hi : i < r.L j) :
      |r.term A B (j,i)| ≤ T := by
    have hf : |halfChoose 0 j| ≤ 1 := fall_bound _ (by norm_num) _
    have he : r.term A B (j,i) =
        D A ^ (r.J-j) * halfChoose 0 j * (r.C i * z A ^ i * z B ^ j) := by
      unfold Window.term coeffTerm Window.C D z
      dsimp only
      ring
    have hb := z_ge B
    have ha := z_ge A
    rw [he,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (D_pos A).le _)]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · simpa only [mul_one] using mul_le_mul (D_pow A (show r.J-j ≤ 2 by have := r.rows;omega))
        hf (abs_nonneg _) (by positivity)
    · rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ z A) _),
        abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ z B) _)]
      exact h j hj i hi
  rw [Window.pValue,sum_indices,mul_assoc]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hr : ((r.J+1:ℕ):ℚ) ≤ 3 := by exact_mod_cast (show r.J+1 ≤ 3 by have := r.rows;omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right hr
    (mul_nonneg (by positivity : (0:ℚ) ≤ 2^r.K) ht))
  conv_rhs => rw [← card_range (r.J+1),← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hl : (r.L j:ℚ) ≤ 2^r.K := by exact_mod_cast L_bound r hj'
  apply le_trans _ (mul_le_mul_of_nonneg_right hl ht)
  conv_rhs => rw [← card_range (r.L j),← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i hi => point j hj' i (mem_range.mp hi)

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic
namespace Series
noncomputable section

def cost (r : Window) (A : ℕ) : ℚ := (2:ℚ)^(2*r.K+2) * (2:ℚ)^(2*(A+3))

def Budget {A B c : ℕ} (s : Setup A B c) (y : ℚ) : Prop :=
  (cost s.r A * y) ^ (1000*A) ≤
    ((2:ℚ)^(A*s.r.k))^(1000*A) * (2:ℚ)^(gain s.index * (B+2))

def CoefficientInput : Prop :=
  ∀ A B c : ℕ, 12≤A → A<B → B+2<c → ∀ s : Setup A B c,
    (∀ j ≤ s.r.J, ∀ i < s.r.L j, Budget s (|s.r.C i| * z A ^ i * z B ^ j)) ∧
    (∀ d ≤ s.r.R, Budget s (|revCoeff s.r d| * z A ^ (s.r.R-d) * 2^(c/2+1)))

theorem budget_le {A B c Ω : ℕ} {s : Setup A B c} {y : ℚ} (ha : 12 ≤ A)
    (hg : Growth s Ω) (h : Budget s y) :
    y ≤ (2:ℚ)^(A*s.r.k)*Ω / cost s.r A := by
  apply (le_div_iff₀ (by unfold cost; positivity : 0 < cost s.r A)).mpr
  rw [mul_comm]
  apply le_of_pow_le_pow_left₀ (by omega : 1000*A ≠ 0) (by positivity)
  rw [mul_pow ((2:ℚ)^(A*s.r.k))]
  unfold Growth at hg
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by positivity))

theorem count {A B c : ℕ} (s : Setup A B c) :
    ((s.r.R:ℚ)+1)^2 + 3 * (2:ℚ)^s.r.K < 2^(2*s.r.K+2) := by
  have hR : (s.r.R:ℚ) < s.r.N := Window.ofRow_degree_lt s.index _ s.big
  have hl := s.r.large
  have hu := (s.r.scale_iff s.r.K).mp le_rfl
  have he : (s.r.R:ℚ)+1 ≤ 2^s.r.K := by linarith
  have hh : (1:ℚ) < 2^s.r.K := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  rw [pow_add,mul_comm 2 s.r.K,pow_mul]
  nlinarith [mul_pos (by positivity : (0:ℚ) < 2^s.r.K) (sub_pos.mpr hh)]

theorem root_upper {x c : ℕ} (hx : x^2 < 2^(c+1)) : (x:ℚ) ≤ 2^(c/2+1) := by
  have hm : x ≤ 2^(c/2+1) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (Nat.zero_le _)
    rw [← pow_mul]
    exact hx.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast hm

theorem comparison (coeffs : CoefficientInput) : SizeInput := by
  intro A B c x ha hab hbc hx s P Q Ω values hg
  let H := (2:ℚ)^(A*s.r.k)*Ω / cost s.r A
  have ho : 0 < Ω := by
    by_contra! he
    have he' : Ω = 0 := by omega
    have hp : 0 < 2^(gain s.index * (B+2)) := by positivity
    unfold Growth at hg
    rw [he',zero_pow (by omega : 1000*A ≠ 0)] at hg
    omega
  have hh : 0 < H := by unfold H cost; positivity
  have hp := p_value_bound s.r A B hh.le
    (fun j hj i hi => budget_le ha hg ((coeffs A B c ha hab hbc s).1 j hj i hi))
  have hq := q_value_bound s.r A (Nat.cast_nonneg x) hh.le (fun d hd =>
    le_trans (mul_le_mul_of_nonneg_left (root_upper hx)
      (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [z_ge A]) _)))
      (budget_le ha hg ((coeffs A B c ha hab hbc s).2 d hd)))
  have hb : (x:ℚ)*|(Q:ℚ)|+|(P:ℚ)| < (2:ℚ)^(A*s.r.k)*Ω := by
    rw [values.1,values.2]
    apply (add_le_add hq hp).trans_lt
    rw [← add_mul]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (count s)
      (by positivity : 0 < (2:ℚ)^(2*(A+3))*H))
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by unfold cost;positivity : 0 < cost s.r A).ne'
  have ep : |(P:ℚ)| = (P.natAbs:ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have eq : |(Q:ℚ)| = (Q.natAbs:ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [ep,eq] at hb
  exact_mod_cast hb

end
end Series
end FourOnesAnalytic
end

section
namespace FourOnesAnalytic.Series
open Real
noncomputable section

def minA (i : Fin 6) : ℚ := if i=0 then 18 else if i=1 then 16 else 14

def theta (i : Fin 6) : ℚ :=
  if i.val=0 ∨ i.val=4 then 1.924 else if i.val=1 ∨ i.val=5 then 1.5 else if i.val=2 then 1 else 0.75

variable {A B c : ℕ} (s : Setup A B c)

theorem row_min : minA s.index ≤ (A:ℚ)+2 ∧ minA s.index ≤ 18 ∧
    (c:ℚ)/2 ≤ theta s.index * ((B:ℚ)+2) := by
  have h := s.chosen
  rcases h with ⟨h,ha,_,hc⟩|⟨h,ha,_,hc⟩|⟨h,ha,_,hc⟩|⟨h,ha,_,hc⟩|⟨h,ha,_,hc,_⟩|⟨h,ha,_,hc,_⟩ <;>
    rw [h] <;> norm_num [minA,theta,Fin.ext_iff,Fin.val_ofNat] <;> constructor
  all_goals
    first
    | exact_mod_cast (by omega)
    | have hm := Nat.cast_le (α:=ℚ) |>.mpr hc
      push_cast at hm
      linarith

theorem setupN (ha : 12 ≤ A) : (A:ℚ)*s.r.N = (B:ℚ)+2 :=
  mul_div_cancel₀ _ (by exact_mod_cast (show A ≠ 0 by omega))

def scaleLoss (s : Setup A B c) (y β : ℚ) : ℚ :=
  (gain s.index:ℚ) / 1000 - 0.010 - minA s.index * y + (minA s.index - 2)*β

def logBound (s : Setup A B c) (y β : ℚ) : ℚ :=
  s.r.N*(scaleLoss s y β + 0.0017) + ((s.r.K:ℚ)+3)^2

theorem margin (ha : 12 ≤ A) {y β : ℚ} {i e : ℕ}
    (hy : y ≤ β - 1/10)
    (hi : (i:ℚ) ≤ s.r.N * (y + 1/131072))
    (he : (e:ℚ) ≤ ((B:ℚ)+2)*(s.r.t-β)+1) :
    logBound s y β + ((A:ℚ)+2)*i + e + (2*s.r.K+2:ℚ) + 2*((A:ℚ)+3) ≤
      (A:ℚ)*s.r.k + s.r.N*((gain s.index:ℚ)/1000) := by
  have hN : 0 < s.r.N := by linarith [s.r.large]
  have hm := s.r.strict_margin (by positivity : (0:ℚ) ≤ (A:ℚ)+2) (row_min s).1 (row_min s).2.1
  have hu := (s.r.retained_weight (by omega : 0 < A) (setupN s ha)).1
  have h₁ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (A:ℚ)+2)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr (row_min s).1)) hN.le
  rw [← setupN s ha] at he hu
  unfold logBound scaleLoss
  linarith only [hm,hu,h₁,h₂,he,hN]

theorem budget_of_log (ha : 12 ≤ A) {y β : ℚ} {i e : ℕ} {v : ℚ}
    (hy : y ≤ β - 1/10)
    (hi : (i:ℚ) ≤ s.r.N * (y + 1/131072))
    (he : (e:ℚ) ≤ ((B:ℚ)+2)*(s.r.t-β)+1)
    (hv : v ≠ 0)
    (h : logb 2 |(v:ℝ)| ≤ (logBound s y β : ℝ)) :
    Budget s (|v| * z A ^ i * 2^e) := by
  have hm := margin s ha hy hi he
  have hm' := Rat.cast_mono (K:=ℝ) hm
  have hN := congrArg (fun x : ℚ => (x:ℝ)) (setupN s ha)
  push_cast at hN hm'
  have h' : logb 2 |(v:ℝ)| + ((A:ℝ)+2)*i + e + (2*s.r.K+2:ℝ) + 2*((A:ℝ)+3) ≤
      (A:ℝ)*s.r.k + (s.r.N:ℝ)*((gain s.index:ℝ)/1000) := by
    linarith only [hm',h]
  have h'' := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 1000*(A:ℝ))
  have heq := congrArg (fun x : ℝ => (gain s.index:ℝ)*x) hN
  have hn : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  unfold Budget z cost
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.logb_pow, Real.logb_mul,
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  push_cast
  linarith only [h'', heq]

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Real Finset
noncomputable section

def entH (v : ℚ) : ℝ := (v:ℝ) * logb 2 |(v:ℝ)|
def entE (v w : ℚ) : ℝ := entH v - entH w - entH (v-w)
def entF (r : Window) (y : ℚ) : ℝ :=
  entE r.total y + ∑ j ∈ range (r.J+1), entE (y-(r.t-j-r.w j)) (r.w j)

def template (i : Fin 6) := Window.ofRow i 8000000 le_rfl
def level (i : Fin 6) (y β : ℚ) : ℚ :=
  (gain i : ℚ) / 1000 - 0.010 - minA i * y + (minA i-2)*β

def MeshInput : Prop :=
  ∀ (i : Fin 6) (m : ℕ), m ≤ 600000 →
    let r := template i
    let y := (m:ℚ)/200000
    (∀ j ≤ r.J, y ≤ r.t-j-r.w j → entF r y ≤ level i y (r.t-j)) ∧
    (y ≤ r.total → entF r y ≤ level i y (r.t-theta i))

def Near (r : Window) (i : ℕ) (y : ℚ) : Prop :=
  0 ≤ y ∧ r.N*y ≤ (i:ℚ) ∧ (i:ℚ) ≤ r.N*(y + 1/200000) + 2

theorem Near.upper {r : Window} {i : ℕ} {y : ℚ} (h : Near r i y) :
    (i:ℚ) ≤ r.N*(y + 1/131072) := by
  linarith [h.2.2,r.large]

def estimate (r : Window) (v : ℚ) (y : ℚ) : Prop :=
  logb 2 |(v:ℝ)| ≤ (r.N:ℝ)*(entF r y + 0.0017) + ((r.K:ℝ)+3)^2

def EntropyInput : Prop :=
  ∀ (r : Window), r.total ≤ 9/10 →
    (∀ j ≤ r.J, ∀ i < r.L j, r.C i ≠ 0 →
       ∀ y : ℚ, Near r i y → estimate r (r.C i) y) ∧
    (∀ d ≤ r.R, revCoeff r d ≠ 0 →
       ∀ y : ℚ, Near r (r.R-d) y → estimate r (revCoeff r d) y)

theorem mesh_round (r : Window) {i : ℕ} {b : ℚ} (hb : 0 ≤ b) (hb' : b ≤ 3)
    (hi : (i:ℚ) ≤ r.N*b + 2) :
    ∃ m : ℕ, m ≤ 600000 ∧ (m:ℚ)/200000 ≤ b ∧ Near r i ((m:ℚ)/200000) := by
  have hp : 0 < r.N := by linarith [r.large]
  let x := min ((i:ℚ)/r.N) b
  have hx : 0 ≤ x := le_min (by positivity) hb
  have hu : x ≤ b := min_le_right _ _
  have hl : r.N*x ≤ (i:ℚ) :=
    (le_div_iff₀' hp).mp (min_le_left _ _)
  have ht : (i:ℚ) ≤ r.N*x+2 := by
    unfold x
    rcases le_total ((i:ℚ)/r.N) b with h|h
    · rw [min_eq_left h, mul_div_cancel₀ _ hp.ne']
      linarith
    · rw [min_eq_right h]; exact hi
  let m := ⌊x*200000⌋₊
  have hm : (m:ℚ) ≤ x*200000 := Nat.floor_le (by positivity)
  have hl' : x*200000 < (m:ℚ)+1 := Nat.lt_floor_add_one _
  have hy : (m:ℚ)/200000 ≤ x := by linarith
  refine ⟨m,by exact_mod_cast (show (m:ℚ) ≤ 600000 by linarith),hy.trans hu,
    by positivity,(mul_le_mul_of_nonneg_left hy hp.le).trans hl,?_⟩
  have hM := mul_lt_mul_of_pos_left hl' hp
  linarith only [ht,hM,r.large]

theorem direct_round (r : Window) {j i : ℕ} (hj : j ≤ r.J) (hi : i < r.L j) :
    ∃ m : ℕ, m ≤ 600000 ∧ (m:ℚ)/200000 ≤ r.t-j-r.w j ∧ Near r i ((m:ℚ)/200000) := by
  have hw := r.widths j hj
  have hj' : (j:ℚ) ≤ r.J := by exact_mod_cast hj
  apply mesh_round
  · linarith [r.last]
  · linarith [r.top, Nat.cast_nonneg (α:=ℚ) j]
  · have hi' : (i:ℚ)+1 ≤ r.L j := by exact_mod_cast hi
    linarith [(r.lower_bounds j hj).2]

theorem table_ranges (i : Fin 6) : (template i).total ≤ 9/10 ∧
    (template i).total ≤ (template i).t-theta i-1/10 := by
  fin_cases i <;> norm_num [template,Window.ofRow,Window.total,Window.width,
    Window.rowData,Window.rowWidth,theta,Fin.ext_iff,Fin.val_ofNat]

theorem reverse_round (r : Window) (h : r.total ≤ 9/10) (d : ℕ) :
    ∃ m : ℕ, m ≤ 600000 ∧ (m:ℚ)/200000 ≤ r.total ∧ Near r (r.R-d) ((m:ℚ)/200000) := by
  have hR := r.degree_bounds.2
  have hN := r.large
  have hi : ((r.R-d:ℕ):ℚ) ≤ r.R := by exact_mod_cast Nat.sub_le _ _
  apply mesh_round _ _ (by linarith) (by linarith)
  have ht : r.total ≥ 1/10 := by
    have hw : ∀ j, 0 ≤ r.width j := by
      intro j
      unfold Window.width
      split
      · next h => linarith [(r.widths j h).1]
      · exact le_rfl
    have h0 : 1/10 ≤ r.width 0 := by
      rw [Window.width,if_pos (Nat.zero_le _)]
      exact (r.widths 0 (Nat.zero_le _)).1
    unfold Window.total
    linarith [hw 1,hw 2]
  linarith

variable {A B c : ℕ} (s : Setup A B c)

theorem estimate_level {v y β : ℚ} (h : estimate s.r v y)
    (h' : entF (template s.index) y ≤ level s.index y β) :
    logb 2 |(v:ℝ)| ≤ (logBound s y β : ℝ) := by
  have hF : entF s.r y ≤ (scaleLoss s y β:ℝ) := h'
  have hp : 0 ≤ (s.r.N:ℝ) := Rat.cast_nonneg.mpr (by linarith [s.r.large])
  unfold logBound
  push_cast
  apply h.trans
  gcongr

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Real Finset
noncomputable section

theorem budget_zero {A B c : ℕ} (s : Setup A B c) (ha : 12 ≤ A) : Budget s 0 := by
  unfold Budget
  rw [mul_zero,zero_pow (by omega : 1000*A ≠ 0)]
  positivity

theorem coefficient_of_entropy (entropy : EntropyInput) (mesh : MeshInput) :
    CoefficientInput := by
  intro A B c ha _ _ s
  have htot : s.r.total ≤ 9/10 := (table_ranges s.index).1
  obtain ⟨hdirect,hrev⟩ := entropy s.r htot
  constructor
  · intro j hj i hi
    by_cases hv : s.r.C i = 0
    · rw [hv,abs_zero,zero_mul,zero_mul]
      exact budget_zero s ha
    obtain ⟨m,hm,hb,hy⟩ := direct_round s.r hj hi
    have he := hdirect j hj i hi hv _ hy
    have hm' := (mesh s.index m hm).1 j hj hb
    have hlog := estimate_level s (β:=s.r.t-j) he hm'
    have hwidth := (s.r.widths j hj).1
    rw [show z B ^ j = (2:ℚ)^((B+2)*j) from (pow_mul _ _ _).symm]
    apply budget_of_log s ha _ hy.upper _ hv hlog
    · linarith
    · push_cast
      linarith
  intro d hd
  by_cases hv : revCoeff s.r d = 0
  · rw [hv,abs_zero,zero_mul,zero_mul]
    exact budget_zero s ha
  obtain ⟨m,hm,hb,hy⟩ := reverse_round s.r htot d
  have he := hrev d hd hv _ hy
  have hm' := (mesh s.index m hm).2 hb
  have hlog := estimate_level s he hm'
  apply budget_of_log s ha _ hy.upper _ hv hlog
  · exact hb.trans (table_ranges s.index).2
  · have hc : ((c/2:ℕ):ℚ)*2 ≤ c := by exact_mod_cast Nat.div_mul_le_self _ _
    have hc' := (row_min s).2.2
    change ((c/2+1:ℕ):ℚ) ≤ ((B:ℚ)+2)*(s.r.t-(s.r.t-theta s.index))+1
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem size_of_entropy (entropy : EntropyInput) (mesh : MeshInput) : SizeInput :=
  comparison (coefficient_of_entropy entropy mesh)

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Real Finset
noncomputable section

theorem join_fall (x : ℚ) (m K : ℕ) :
    fallingBinom x m * fallingBinom (x-(m+1:ℕ)) K * (x-m) * (K.factorial:ℚ) =
      fallingBinom x (m+1+K) * ((m+1+K).descFactorial (K+1) : ℚ) := by
  have hp : ∏ i ∈ range (m+1+K), (x-i) = (∏ i ∈ range m, (x-i)) * (x-m) *
      ∏ i ∈ range K, (x-(m+1:ℕ)-i) := by
    rw [prod_range_add,prod_range_succ]
    refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
    rw [Nat.cast_add]
    ring
  have he := Nat.factorial_mul_descFactorial (show K+1 ≤ m+1+K by omega)
  rw [show m+1+K-(K+1)=m by omega] at he
  have hf : ((m+1+K).descFactorial (K+1) : ℚ) =
      ((m+1+K).factorial:ℚ) / m.factorial := by
    rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero m : (m.factorial:ℚ) ≠ 0),mul_comm]
    exact_mod_cast he
  have hn : (K.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn' : ((m+1+K).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [fallingBinom,fallingBinom,fallingBinom,hp,hf]
  field_simp

theorem restore (x : ℚ) (m K : ℕ) (hx : 1/2 ≤ |x-m|) (hw : m+1+K ≤ 2^K) :
    |fallingBinom x m * fallingBinom (x-(m+1:ℕ)) K| ≤ (2:ℚ)^(K*(K+1)+1) * |fallingBinom x (m+1+K)| := by
  have hm : ((m+1+K).descFactorial (K+1):ℚ) ≤ (2:ℚ)^(K*(K+1)) := by
    rw [pow_mul]
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hw (K+1))
  have hf : 1 ≤ (K.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos K
  have he := congrArg abs (join_fall x m K)
  rw [abs_mul,abs_mul _ (x-m),abs_mul _ ((m+1+K).descFactorial (K+1):ℚ),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) K.factorial),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) ((m+1+K).descFactorial (K+1)))] at he
  have hlo := mul_le_mul_of_nonneg_left
    (show (1:ℚ)/2 ≤ |x-m| * K.factorial from
      (by simpa using mul_le_mul hx hf (by norm_num) (abs_nonneg _)))
    (abs_nonneg (fallingBinom x m * fallingBinom (x-(m+1:ℕ)) K))
  rw [← mul_assoc _ |x-m|,he] at hlo
  have hhi := mul_le_mul_of_nonneg_left hm (abs_nonneg (fallingBinom x (m+1+K)))
  rw [pow_succ]
  linarith

def split (r : Window) (Y : ℚ) : ℚ :=
  fallingBinom (Y-r.L 0) (r.k-r.L 0) * fallingBinom (Y-(r.k+1:ℕ)) r.K

theorem restore_window (r : Window) {Y : ℚ} (hY : 1/2 ≤ |Y-r.k|) :
    |split r Y| ≤ (2:ℚ)^(r.K*(r.K+1)+1) * |fallingBinom (Y-r.L 0) (r.W 0)| := by
  have hl := r.retained_range.1.le
  have hw : r.k-r.L 0+1+r.K = r.W 0 := by
    have := r.width_endpoint 0 (Nat.zero_le _)
    have := r.retained_range.2.2
    omega
  have he : r.W 0 ≤ 2^r.K := by
    have hu := (r.width_bounds 0 (Nat.zero_le _)).2
    have hh := (r.widths 0 (Nat.zero_le _)).2
    have hN : 0 < r.N := by linarith [r.large]
    exact_mod_cast (show (r.W 0:ℚ) ≤ 2^r.K by
      linarith [mul_lt_mul_of_pos_left hh hN,(r.scale_iff r.K).mp le_rfl,r.large])
  have h := restore (Y-r.L 0) (r.k-r.L 0) r.K
    (by rw [Nat.cast_sub hl,sub_sub_sub_cancel_right];exact hY) (by omega)
  rw [hw, Nat.cast_add, Nat.cast_sub hl,
      show Y-r.L 0-((r.k:ℚ)-r.L 0+↑(1:ℕ)) = Y-↑(r.k+1:ℕ) by push_cast;ring] at h
  exact h

def LogLE (v : ℚ) (b : ℝ) : Prop := v ≠ 0 → logb 2 |(v:ℝ)| ≤ b

theorem LogLE.mul {v w : ℚ} {a b : ℝ} (h : LogLE v a) (g : LogLE w b) : LogLE (v*w) (a+b) := by
  intro hn
  have hv := left_ne_zero_of_mul hn
  have hw := right_ne_zero_of_mul hn
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw
  rw [Rat.cast_mul,abs_mul,logb_mul (abs_ne_zero.mpr hv') (abs_ne_zero.mpr hw')]
  exact add_le_add (h hv) (g hw)

theorem LogLE.transfer {v w : ℚ} {a : ℝ} {k : ℕ} (h : LogLE w a)
    (g : |v| ≤ (2:ℚ)^k*|w|) : LogLE v (a+k) := by
  intro hv
  have hw : w ≠ 0 := by
    intro he
    rw [he,abs_zero,mul_zero] at g
    exact (abs_pos.mpr hv).not_ge g
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw
  have hr := Rat.cast_mono (K:=ℝ) g
  push_cast at hr
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (abs_pos.mpr hv') hr).trans
  rw [logb_mul (by positivity) (abs_ne_zero.mpr hw'),logb_pow,logb_self_eq_one (by norm_num)]
  linarith [h hw]

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Finset Real
noncomputable section

def allowance (N : ℚ) (K : ℕ) : ℝ := (N:ℝ)*0.000425 + (K:ℝ)+1

def FactorInput : Prop :=
  ∀ (N : ℚ) (K : ℕ), 8000000 ≤ N → 4*N ≤ 2^K →
  ∀ (V : ℚ) (s : ℕ) (p q : ℚ),
    |p| ≤ 3 → |q| ≤ 3 → |p-q| ≤ 3 →
    |V-N*p| ≤ N/200000+8 →
    |(s:ℚ)-N*q| ≤ N/200000+8 →
    |V-s-N*(p-q)| ≤ N/200000+8 →
    LogLE (fallingBinom V s) ((N:ℝ)*entE p q + allowance N K)

theorem total_lo (r : Window) : 0 ≤ r.total := by
  have hw : ∀ j, 0 ≤ r.width j := by
    intro j
    unfold Window.width
    split
    · next h => linarith [(r.widths j h).1]
    · exact le_rfl
  unfold Window.total
  exact add_nonneg (add_nonneg (hw _) (hw _)) (hw _)

def ax (r : Window) (y : ℚ) (j : ℕ) := entE (y-(r.t-j-r.w j)) (r.w j)

theorem full_factor (bound : FactorInput) (r : Window) {y Y δ : ℚ} {i j : ℕ}
    (hy : Near r i y) (hu : y ≤ 3) (hj : j ≤ r.J)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hY : Y = i+δ) :
    LogLE (fallingBinom (Y-r.L j) (r.W j)) ((r.N:ℝ)*ax r y j + allowance r.N r.K) := by
  apply bound r.N r.K r.large ((r.scale_iff _).mp le_rfl)
  all_goals
    obtain ⟨hw,hw'⟩ := r.widths j hj
    have hJ : (j:ℚ) ≤ r.J := by exact_mod_cast hj
    have h₀ := Nat.cast_nonneg (α:=ℚ) j
    obtain ⟨hy₀,hy₁,hy₂⟩ := hy
    obtain ⟨h₁,h₂⟩ := r.lower_bounds j hj
    obtain ⟨h₃,h₄⟩ := r.width_bounds j hj
  all_goals rw [abs_le]
  all_goals constructor <;> linarith [r.top,r.last,r.large]

theorem padded_factor (bound : FactorInput) (r : Window) {y Y δ : ℚ} {i : ℕ}
    (hy : Near r i y) (hu : y ≤ 3) (j : ℕ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hY : Y = i+δ) :
    LogLE (fallingBinom (Y-r.L j) (r.W j))
      ((r.N:ℝ)*(if j ≤ r.J then ax r y j else 0) + allowance r.N r.K) := by
  split
  · next hj => exact full_factor bound r hy hu hj hd hd' hY
  · next hj =>
    intro _
    have hn : 0 ≤ (r.N:ℝ) := Rat.cast_nonneg.mpr (by linarith [r.large])
    simp [Window.W,hj,fallingBinom,allowance]
    positivity

theorem log_gap (bound : FactorInput) (r : Window) {y Y δ : ℚ} {i : ℕ}
    (hy : Near r i y) (hu : y ≤ 3) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hY : Y = i+δ) (hk : 1/2 ≤ |Y-r.k|) :
    LogLE (gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) Y)
      ((r.N:ℝ)*(∑ j ∈ range (r.J+1), ax r y j) +
        3*allowance r.N r.K + ↑(r.K*(r.K+1)+1:ℕ)) := by
  have h := fun j => padded_factor bound r hy hu j hd hd' hY
  have h₀ := (h 0).transfer (restore_window r hk)
  have he := (h₀.mul (h 1)).mul (h 2)
  have hr := r.rows
  have es : (∑ j ∈ range (r.J+1), ax r y j) =
      (if 0 ≤ r.J then ax r y 0 else 0) + (if 1 ≤ r.J then ax r y 1 else 0)
      + (if 2 ≤ r.J then ax r y 2 else 0) := by
    have hc : r.J = 0 ∨ r.J = 1 ∨ r.J = 2 := by omega
    rcases hc with hc|hc|hc <;> rw [hc] <;> norm_num [sum_range_succ]
  rw [es]
  convert he using 1
  · rfl
  ring

theorem joined (bound : FactorInput) (r : Window) {y Y δ : ℚ} {i n : ℕ}
    (hy : Near r i y) (hu : y ≤ 3) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hY : Y = i+δ) (hk : 1/2 ≤ |Y-r.k|)
    (h : LogLE (halfChoose r.R n) ((r.N:ℝ)*entE r.total y + allowance r.N r.K)) :
    ∀ v : ℚ, v = halfChoose r.R n *
      gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) Y →
      v ≠ 0 → estimate r v y := by
  rintro _ rfl hn
  have g := h.mul (log_gap bound r hy hu hd hd' hY hk) hn
  unfold estimate entF
  unfold allowance ax at g
  push_cast at g ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) r.K]

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Finset Real
noncomputable section

theorem direct_half (bound : FactorInput) (r : Window) (ht : r.total ≤ 9/10)
    {y : ℚ} {i : ℕ} (hy : Near r i y) (hu : y ≤ 3) :
    LogLE (halfChoose r.R i) ((r.N:ℝ)*entE r.total y + allowance r.N r.K) := by
  apply bound r.N r.K r.large ((r.scale_iff _).mp le_rfl) ((r.R:ℚ)+1/2) i
  all_goals
    obtain ⟨h₀,h₁,h₂⟩ := hy
    obtain ⟨h₃,h₄⟩ := r.degree_bounds
    rw [abs_le]
    constructor <;> linarith [r.large,total_lo r]

theorem reverse_half (bound : FactorInput) (r : Window) (ht : r.total ≤ 9/10)
    {y : ℚ} {d : ℕ} (hd : d ≤ r.R) (hy : Near r (r.R-d) y) (hu : y ≤ 3) :
    LogLE (halfChoose r.R d) ((r.N:ℝ)*entE r.total y + allowance r.N r.K) := by
  have he : entE r.total y = entE r.total (r.total-y) := by
    unfold entE
    rw [sub_sub_cancel]
    ring
  rw [he]
  apply bound r.N r.K r.large ((r.scale_iff _).mp le_rfl) ((r.R:ℚ)+1/2) d
  all_goals
    obtain ⟨h₀,h₁,h₂⟩ := hy
    rw [Nat.cast_sub hd] at h₁ h₂
    obtain ⟨h₃,h₄⟩ := r.degree_bounds
    rw [abs_le]
    constructor <;> linarith [r.large,total_lo r]

theorem direct_lt (r : Window) {j i : ℕ} (hj : j ≤ r.J) (hi : i < r.L j) : i < r.k := by
  by_cases h : j = 0
  · rw [h] at hi
    exact hi.trans r.retained_range.1
  · have := r.disjoint (show 0<j by omega) hj
    have := r.room j hj
    have := r.retained_range
    omega

theorem direct_estimate (bound : FactorInput) (r : Window) (ht : r.total ≤ 9/10)
    {j i : ℕ} (hj : j ≤ r.J) (hi : i < r.L j) (hv : r.C i ≠ 0)
    {y : ℚ} (hy : Near r i y) : estimate r (r.C i) y := by
  have hk := direct_lt r hj hi
  have hu : y ≤ 3 := by
    have h₁ := (r.upper_bounds 0 (Nat.zero_le _)).1
    have h₂ : (i:ℚ) < r.U 0 := by exact_mod_cast hk.trans r.retained_range.2.1
    rw [Nat.cast_zero,sub_zero] at h₁
    apply le_trans _ r.top
    exact le_of_mul_le_mul_left (hy.2.1.trans (h₂.le.trans h₁)) (by linarith [r.large])
  have hdist : 1/2 ≤ |(i:ℚ)-r.k| := by
    have hm : (i:ℚ)+1 ≤ r.k := by exact_mod_cast hk
    linarith [neg_le_abs ((i:ℚ)-r.k)]
  exact joined bound r hy hu le_rfl (by norm_num) (add_zero _).symm hdist
    (direct_half bound r ht hy hu) (r.C i) rfl hv

theorem reverse_estimate (bound : FactorInput) (r : Window) (ht : r.total ≤ 9/10)
    {d : ℕ} (hd : d ≤ r.R) (hv : revCoeff r d ≠ 0)
    {y : ℚ} (hy : Near r (r.R-d) y) : estimate r (revCoeff r d) y := by
  have hu : y ≤ 3 := by
    have h₁ : ((r.R-d:ℕ):ℚ) ≤ r.R := by exact_mod_cast Nat.sub_le _ _
    have hl := (hy.2.1.trans h₁).trans (r.degree_lt ht).le
    apply le_of_mul_le_mul_left _ (by linarith [r.large] : 0 < r.N)
    linarith [r.large]
  have he : (r.R:ℚ)+1/2-d = ((r.R-d:ℕ):ℚ)+1/2 := by rw [Nat.cast_sub hd];ring
  have hdist : 1/2 ≤ |(r.R:ℚ)+1/2-d-r.k| := by
    rw [he]
    rcases le_or_gt r.k (r.R-d) with h|h
    · have hl : (r.k:ℚ) ≤ (r.R-d:ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have hl : ((r.R-d:ℕ):ℚ)+1 ≤ r.k := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
  exact joined bound r hy hu (by norm_num) le_rfl he hdist
    (reverse_half bound r ht hd hy hu) (revCoeff r d) rfl hv

theorem entropy_of_factor (bound : FactorInput) : EntropyInput := by
  intro r ht
  exact ⟨fun _ hj _ hi hv _ hy => direct_estimate bound r ht hj hi hv hy,
    fun _ hd hv _ hy => reverse_estimate bound r ht hd hv hy⟩

theorem size_of_factor (bound : FactorInput) (mesh : MeshInput) : SizeInput :=
  size_of_entropy (entropy_of_factor bound) mesh

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Real
noncomputable section

private def H (x : ℝ) := x * log x

private theorem Hneg (x : ℝ) : H (-x) = -H x := by simp [H]

private theorem log2_lower : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div (by norm_num) (by norm_num), log_one] at h
  linarith

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y - H x ≤ y - x := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [H,hy.le]
  have hl := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at hm
  exact hm

private theorem small_cross {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y ≤ 1/131072) : |H x+H y| ≤ 18/131072 * log 2 := by
  have he : log ((2:ℝ)^18)⁻¹ = -18*log 2 := by
    rw [log_inv,log_pow];norm_num
  have hp : 0 < ((2:ℝ)^18)⁻¹ := by positivity
  have h₁ := tangent hx hp
  have h₂ := tangent hy hp
  rw [he] at h₁ h₂
  norm_num at h₁ h₂
  have ht := mul_le_mul_of_nonneg_left hs (by linarith [log2_lower] : 0 ≤ 18*log 2-1)
  rw [abs_le]
  constructor
  · linarith
  · have a := mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx (by linarith : x ≤ 1))
    have b := mul_nonpos_of_nonneg_of_nonpos hy (log_nonpos hy (by linarith : y ≤ 1))
    unfold H;linarith [log2_lower]

private theorem Hmon {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : H x ≤ x * log y := by
  rcases hx.eq_or_lt with he|he
  · subst x; simp [H]
  exact mul_le_mul_of_nonneg_left (log_le_log he h) hx

private theorem small_pos {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 4)
    (hxy : x ≤ y) (hd : y-x ≤ 1/131072) : |H y - H x| ≤ 18/131072 * log 2 := by
  have hd' := sub_nonneg.mpr hxy
  have hl := (abs_le.mp (small_cross hd' le_rfl (by linarith))).1
  have hz : H 0 = 0 := by simp [H]
  rw [abs_le]
  constructor
  · have h₁ := Hmon hx hxy
    have h₂ := Hmon hd' (by linarith : y-x ≤ y)
    rw [show H y = y*log y from rfl]
    linarith
  · have he : log 4 = 2*log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow];norm_num
    have hb := mul_le_mul_of_nonneg_left hd (by linarith [log2_lower] : 0 ≤ 2*log 2)
    rcases (hx.trans hxy).eq_or_lt with h|h
    · subst y; have : x = 0 := by linarith
      subst x;rw [sub_self];linarith [log2_lower]
    · have hc := tangent hx h
      have hu := mul_le_mul_of_nonneg_right (log_le_log h hy) hd'
      rw [he] at hu
      rw [show H y = y*log y from rfl]
      linarith [log2_lower]

private theorem Hclose {x y : ℝ} (hx : -4 ≤ x) (hy : y ≤ 4)
    (hxy : x ≤ y) (hd : y-x ≤ 1/131072) : |H y - H x| ≤ 18/131072 * log 2 := by
  rcases le_total 0 x with h|h
  · exact small_pos h hy hxy hd
  rcases le_total 0 y with g|g
  · have e := small_cross g (neg_nonneg.mpr h) (by linarith)
    rwa [Hneg,← sub_eq_add_neg] at e
  have e := small_pos (neg_nonneg.mpr g) (neg_le.mpr hx) (neg_le_neg hxy) (by linarith)
  rwa [Hneg,Hneg,neg_sub_neg] at e

theorem entH_close {x y : ℚ} (hx : |x| ≤ 4) (hy : |y| ≤ 4) (hd : |x-y| ≤ 1/131072) :
    |entH x - entH y| ≤ 18/131072 := by
  have hx' := Rat.cast_mono (K:=ℝ) hx
  have hy' := Rat.cast_mono (K:=ℝ) hy
  have hd' := Rat.cast_mono (K:=ℝ) hd
  push_cast at hx' hy' hd'
  unfold entH logb
  rw [log_abs,log_abs,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos (by linarith [log2_lower] : 0 < log 2),div_le_iff₀ (by linarith [log2_lower])]
  rcases le_total (y:ℝ) (x:ℝ) with h|h
  · exact Hclose (abs_le.mp hy').1 (abs_le.mp hx').2 h (abs_le.mp hd').2
  · rw [abs_sub_comm]
    exact Hclose (abs_le.mp hx').1 (abs_le.mp hy').2 h (by linarith [(abs_le.mp hd').1])

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Real Finset
noncomputable section

def Rounded : Prop :=
  ∀ (V : ℚ) (s : ℕ), ∃ p : ℚ, |p-V| ≤ 1 ∧
    LogLE (fallingBinom V s) (entE p s + logb 2 ((s:ℝ)+1))

theorem Hscale (a x : ℚ) (ha : 0 < a) :
    entH (a*x) = (a:ℝ)*entH x + (a:ℝ)*x*logb 2 a := by
  by_cases hx : x = 0
  · simp [hx,entH]
  have ha' : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  simp only [entH,logb_abs,Rat.cast_mul,logb_mul ha'.ne' hx']
  ring

theorem Escale (a x y : ℚ) (ha : 0 < a) :
    entE (a*x) (a*y) = (a:ℝ)*entE x y := by
  rw [entE,entE,← mul_sub,Hscale _ _ ha,Hscale _ _ ha,Hscale _ _ ha,Rat.cast_sub]
  ring

theorem near_log {N x y : ℚ} (hn : 8000000 ≤ N) (hy : |y| ≤ 3)
    (hx : |x-N*y| ≤ N/200000+9) :
    |entH (x/N) - entH y| ≤ 18/131072 := by
  have hp : 0 < N := by linarith
  have hδ : |x/N-y| ≤ 1/131072 := by
    rw [div_sub' hp.ne', abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  exact entH_close (by rw [abs_le] at *;constructor <;> linarith) (by linarith) hδ

theorem factor_of_rounded (h : Rounded) : FactorInput := by
  intro N K hn hk V s p q hp hq hd h₁ h₂ h₃
  obtain ⟨v,hv,hh⟩ := h V s
  have hN : 0 < N := by linarith
  have hN' : 0 < (N:ℝ) := Rat.cast_pos.mpr hN
  have ha := near_log hn hp (x:=v) (by
    rw [abs_le] at hv h₁ ⊢;constructor <;>linarith)
  have hb := near_log hn hq (x:=s) (by linarith)
  have hc := near_log hn hd (x:=v-s) (by
    rw [abs_le] at hv h₃ ⊢;constructor <;>linarith)
  rw [sub_div] at hc
  have he : entE (v/N) (s/N) ≤ entE p q + 0.000425 := by
    unfold entE
    linarith [(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hc).1]
  have hm := mul_le_mul_of_nonneg_left he hN'.le
  rw [← Escale _ _ _ hN,mul_div_cancel₀ _ hN.ne',mul_div_cancel₀ _ hN.ne'] at hm
  have hs : (s:ℚ)+1 ≤ 2^K := by
    have hq' := mul_le_mul_of_nonneg_left (abs_le.mp hq).2 hN.le
    linarith [(abs_le.mp h₂).2]
  have hs' := Rat.cast_mono (K:=ℝ) hs
  push_cast at hs'
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hs'
  rw [logb_pow, logb_self_eq_one (by norm_num)] at hl
  intro hv'
  unfold allowance
  linarith [hh hv']

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Real Finset
noncomputable section

def mass (a b i : ℕ) := a^i * b^(a+b-i) * (a+b).choose i

theorem increasing {a b i : ℕ} (hi : i < a) : mass a b i ≤ mass a b (i+1) := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < i+1)
  have h : b*(i+1) ≤ a*(a+b-i) := by
    exact (Nat.mul_le_mul_left b hi).trans (by rw [mul_comm b];exact Nat.mul_le_mul_left _ (by omega))
  have hs : a+b-i = (a+b-(i+1))+1 := by omega
  have g := Nat.mul_le_mul_left (a^i*b^(a+b-(i+1))*(a+b).choose i) h
  unfold mass
  calc
    _ = a^i*b^(a+b-(i+1))*(a+b).choose i * (b*(i+1)) := by rw [hs,pow_succ];ring
    _ ≤ _ := g
    _ = a^i*b^(a+b-(i+1))*a * ((a+b).choose i * (a+b-i)) := by ring
    _ = _ := by rw [← Nat.choose_succ_right_eq,pow_succ a];ring

theorem to_mode (a b i : ℕ) (hi : i ≤ a) : mass a b i ≤ mass a b a := by
  have e : ∀ j ≥ i, j ≤ a → mass a b i ≤ mass a b j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => intro;exact le_rfl
    | succ j _ ih => intro h;exact (ih (by omega)).trans (increasing h)
  exact e a hi le_rfl

theorem mode (a b i : ℕ) (hi : i ≤ a+b) : mass a b i ≤ mass a b a := by
  rcases le_total i a with h|h
  · exact to_mode _ _ _ h
  have eq (j : ℕ) (hj : j ≤ a+b) : mass a b j = mass b a (a+b-j) := by
    rw [mass,mass,add_comm b a,Nat.sub_sub_self hj,Nat.choose_symm hj,mul_comm (a^j)]
  rw [eq i hi,eq a (by omega),Nat.add_sub_cancel_left]
  exact to_mode _ _ _ (by omega)

theorem mass_bounds (a b : ℕ) :
    mass a b a ≤ (a+b)^(a+b) ∧ (a+b)^(a+b) ≤ (a+b+1)*mass a b a := by
  have hm : (a+b)^(a+b) = ∑ i ∈ range (a+b+1), mass a b i := by
    simp [add_pow,mass]
  rw [hm]
  constructor
  · exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  · simpa using sum_le_card_nsmul (range (a+b+1)) (mass a b) (mass a b a)
      (fun i hi => mode a b i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem choose_entropy {n k : ℕ} (h : k ≤ n) :
    logb 2 (n.choose k:ℝ) ≤ entE n k ∧
    entE n k ≤ logb 2 (n.choose k:ℝ) + logb 2 ((n:ℝ)+1) := by
  have hp (i : ℕ) : (0:ℝ) < (i:ℝ)^i := by cases i <;> simp; positivity
  have hn := Nat.choose_ne_zero h
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm := mass_bounds k (n-k)
  rw [mass,Nat.add_sub_of_le h] at hm
  have ha := Nat.cast_le (α:=ℝ) |>.mpr hm.1
  have hb := Nat.cast_le (α:=ℝ) |>.mpr hm.2
  push_cast at ha hb
  have hp₁ := hp k
  have hp₂ := hp (n-k)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) ha
  have hu := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (hp n) hb
  simp (disch := positivity) only [logb_mul,logb_pow] at hl hu
  rw [entE,← Nat.cast_sub h]
  simp only [entH,Rat.cast_natCast,logb_abs]
  constructor <;> linarith

end
end FourOnesAnalytic.Series
end

section
namespace FourOnes.BB
open Real FourOnesAnalytic.Series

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

end FourOnes.BB

end

section
namespace FourOnes.BB
open FourOnes.Pade.Polynomials Real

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

end FourOnes.BB
end

section
namespace FourOnes.BB

open FourOnesAnalytic FourOnesAnalytic.Elem Finset

theorem mass_of_data {k : ℕ} (hk : 10 ≤ k) (hk' : k ≤ 1000000)
    (l : List (ℚ × ℚ)) (hl : ∀ s ∈ l, (1:ℚ)/(2*k) ≤ s.1 ∧ s.1 ≤ 10)
    (hs : Elem.norm l ≤ 100000) (hb : Elem.balance l = 0)
    (hm : (2.885:ℝ) + 1.39*(Elem.loss l:ℝ)/k ≤ Elem.mass l)
    (hw : ∀ n : ℕ, 10^20 ≤ n → ∀ p ∈ bbPrimes n k, 0 < Elem.W l (p/n) →
      Elem.W l (p/n) ≤ 1 ∧ (p+1)/2 ≤ (5*n)%p ∧ (p+1)/2 ≤ (17*n)%p) : Mass := by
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

end FourOnes.BB
end

section
namespace FourOnes.BB
open FourOnesAnalytic FourOnesAnalytic.Elem FourOnesAnalytic.Elementary Real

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

end FourOnes.BB
end

section
namespace FourOnes.Sparse
open Polynomial Finset
noncomputable section

def D (p : ℤ[X]) : ℤ[X] := X * derivative p

theorem coeff_D (p : ℤ[X]) (j : ℕ) : (D p).coeff j = (j:ℤ) * p.coeff j := by
  cases j with
  | zero => simp [D]
  | succ j =>
    rw [D, coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

theorem D_sq (p : ℤ[X]) : 2 * (p^2 * D p) = D (p^2) * p := by
  unfold D
  rw [sq, derivative_mul]
  ring

theorem coeff_prod {q f : ℤ[X]} {r j : ℕ} (hr : 0 < r)
    (h : ∀ i, 0 < i → i ≤ j → i ≠ r → q.coeff i = 0) :
    (q*f).coeff j = q.coeff 0 * f.coeff j +
      (if r ≤ j then q.coeff r * f.coeff (j-r) else 0) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => q.coeff i * f.coeff k)]
  split
  · have hs : ({0,r} : Finset ℕ) ⊆ range (j+1) := by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rw [mem_range]
      omega
    rw [← sum_subset hs (by
      intro i hi hi'
      simp only [mem_insert,mem_singleton] at hi'
      rw [mem_range] at hi
      rw [h i (by omega) (by omega) (by omega), zero_mul]), sum_pair (by omega), Nat.sub_zero]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) (by
      intro i hi hi'
      rw [mem_range] at hi
      rw [h i (by omega) (by omega) (by omega), zero_mul]), Nat.sub_zero, add_zero]

theorem recurrence {p : ℤ[X]} {r j : ℕ} (hr : 0 < r) (h0 : (p^2).coeff 0 = 1)
    (h : ∀ i, 0 < i → i ≤ j → i ≠ r → (p^2).coeff i = 0) :
    2 * (j:ℤ) * p.coeff j =
      if r ≤ j then (3*(r:ℤ)-2*j) * (p^2).coeff r * p.coeff (j-r) else 0 := by
  have hd : ∀ i, 0 < i → i ≤ j → i ≠ r → (D (p^2)).coeff i = 0 := by
    intro i hi hi' hir
    rw [coeff_D, h i hi hi' hir, mul_zero]
  have e := congrArg (fun f : ℤ[X] => f.coeff j) (D_sq p)
  rw [coeff_ofNat_mul, coeff_prod hr h, coeff_prod hr hd, h0, coeff_D, coeff_D,
    coeff_D, coeff_D, h0] at e
  split
  · rename_i hj
    rw [if_pos hj, if_pos hj, Nat.cast_sub hj] at e
    linear_combination e
  · rename_i hj
    rw [if_neg hj, if_neg hj] at e
    linear_combination e

theorem support_low {p : ℤ[X]} {r n : ℕ} (hr : 0 < r) (h0 : (p^2).coeff 0 = 1)
    (h : ∀ i, 0 < i → i ≤ n → i ≠ r → (p^2).coeff i = 0) :
    ∀ j ≤ n, p.coeff j ≠ 0 → r ∣ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj hjp
    by_cases hj0 : j = 0
    · rw [hj0]; exact dvd_zero _
    have hjpos : 0 < j := by omega
    have hne : 2 * (j:ℤ) * p.coeff j ≠ 0 :=
      mul_ne_zero (by positivity) hjp
    rw [recurrence hr h0 (fun i hi hi' => h i hi (hi'.trans hj))] at hne
    split at hne
    · have hd := ih (j-r) (by omega) (by omega) (right_ne_zero_of_mul hne)
      simpa [Nat.sub_add_cancel (show r ≤ j by omega)] using dvd_add hd (dvd_refl r)
    · exact (hne rfl).elim

theorem second {p : ℤ[X]} {j n : ℕ} (hn : p.natDegree = n) (hj : j < n)
    (hz : ∀ k, j < k → k < n → p.coeff k = 0) :
    (p^2).coeff (n+j) = 2 * p.coeff n * p.coeff j := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i k => p.coeff i * p.coeff k)]
  have hs : ({n,j} : Finset ℕ) ⊆ range (n+j+1) := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rw [mem_range]
    omega
  rw [← sum_subset hs (by
    intro i hi hi'
    simp only [mem_insert,mem_singleton] at hi'
    rcases lt_trichotomy i j with hl|hl|hl
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n+j-i), mul_zero]
    · omega
    · by_cases hi : i < n
      · rw [hz i hl hi, zero_mul]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i), zero_mul]),
    sum_pair (by omega), Nat.add_sub_cancel_left, Nat.add_sub_cancel]
  ring

theorem high {p : ℤ[X]} {n i : ℕ} (hn : p.natDegree = n)
    (hi : 0 < i) (hi' : i < n) (hip : p.coeff i ≠ 0) (ht : p.coeff n ≠ 0) :
    ∃ t, n < t ∧ t < 2*n ∧ (p^2).coeff t ≠ 0 := by
  let S := (range n).filter (fun j => p.coeff j ≠ 0)
  have hs : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_range.mpr hi',hip⟩⟩
  let j := S.max' hs
  have hj := mem_filter.mp (S.max'_mem hs)
  have hj' : j < n := mem_range.mp hj.1
  have hij : i ≤ j := S.le_max' i (mem_filter.mpr ⟨mem_range.mpr hi',hip⟩)
  have hz : ∀ k, j < k → k < n → p.coeff k = 0 := by
    intro k hkj hkn
    by_contra hk
    exact (not_le_of_gt hkj) (S.le_max' k (mem_filter.mpr ⟨mem_range.mpr hkn,hk⟩))
  refine ⟨n+j, by omega, by omega, ?_⟩
  rw [second hn hj' hz]
  exact mul_ne_zero (mul_ne_zero (by norm_num) ht) hj.2

theorem impossible_low {p : ℤ[X]} {r n : ℕ} (hn : p.natDegree = n)
    (hr : 0 < r) (hrn : r < n) (ht : p.coeff n ≠ 0) (h0 : (p^2).coeff 0 = 1)
    (h : ∀ i, 0 < i → i ≤ n → i ≠ r → (p^2).coeff i = 0)
    (hrp : 0 < (p^2).coeff r) (hpos : ∀ j, 0 ≤ (p^2).coeff j) : False := by
  have hd := support_low hr h0 h
  have hdn := hd n le_rfl ht
  have hd' := Nat.dvd_sub hdn (dvd_refl r)
  have hr' := Nat.le_of_dvd (by omega : 0 < n-r) hd'
  have hz : ∀ k, n-r < k → k < n → p.coeff k = 0 := by
    intro k hk hk'
    by_contra h'
    have hv := Nat.le_of_dvd (by omega : 0 < n-k) (Nat.dvd_sub hdn (hd k hk'.le h'))
    omega
  have hxy := hpos (n+(n-r))
  rw [second hn (by omega : n-r < n) hz, mul_assoc] at hxy
  have hxy' : 0 ≤ p.coeff n * p.coeff (n-r) := by omega
  have he := recurrence hr h0 h
  rw [if_pos hrn.le] at he
  have hs : 3*(r:ℤ)-2*n ≤ 0 := by omega
  have hp : 0 < 2 * (n:ℤ) * (p.coeff n)^2 :=
    mul_pos (by omega) (sq_pos_of_ne_zero ht)
  have hq := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hs hrp.le) hxy'
  have hlin : 2 * (n:ℤ) * (p.coeff n)^2 =
      (3*(r:ℤ)-2*n) * (p^2).coeff r * (p.coeff n * p.coeff (n-r)) := by
    linear_combination p.coeff n * he
  rw [hlin] at hp
  exact (not_lt_of_ge hq) hp

theorem many {p : ℤ[X]} {n i : ℕ} (hn : p.natDegree = n)
    (hi : 0 < i) (hi' : i < n) (hip : p.coeff i ≠ 0) (ht : p.coeff n ≠ 0)
    (h0 : (p^2).coeff 0 = 1) (hpos : ∀ j, 0 ≤ (p^2).coeff j) :
    ∃ r s t, 0 < r ∧ r ≤ n ∧ 0 < s ∧ s ≤ n ∧ s ≠ r ∧ n < t ∧ t < 2*n ∧
      (p^2).coeff r ≠ 0 ∧ (p^2).coeff s ≠ 0 ∧ (p^2).coeff t ≠ 0 := by
  obtain ⟨t,ht1,ht2,ht3⟩ := high hn hi hi' hip ht
  have he : ∃ r, 0 < r ∧ r < n ∧ (p^2).coeff r ≠ 0 := by
    by_contra! h
    have hd := support_low (by omega : 0 < n) h0
      (n:=n) (fun k hk hkn hkn' => h k hk (by omega)) i hi'.le hip
    exact (not_le_of_gt hi') (Nat.le_of_dvd hi hd)
  obtain ⟨r,hr,hrn,hrp⟩ := he
  have he' : ∃ s, 0 < s ∧ s ≤ n ∧ s ≠ r ∧ (p^2).coeff s ≠ 0 := by
    by_contra! h
    exact impossible_low hn hr hrn ht h0 h (lt_of_le_of_ne (hpos r) hrp.symm) hpos
  obtain ⟨s,hs,hsn,hsr,hsp⟩ := he'
  exact ⟨r,s,t,hr,hrn.le,hs,hsn,hsr,ht1,ht2,hrp,hsp,ht3⟩

end
end FourOnes.Sparse
end

section
namespace FourOnes.Sparse
open Polynomial

private theorem sum_not_pow {a b : ℕ} (hab : a < b) (k : ℕ) :
    (2:ℕ)^a + 2^b ≠ 2^k := by
  intro h
  have hab' := Nat.pow_lt_pow_right (by decide : 1 < 2) hab
  have hb : b < k := by
    by_contra! h'
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h'
    have hp : 0 < (2:ℕ)^a := by positivity
    omega
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  rw [pow_succ] at hle
  omega

private theorem double_low {a b : ℕ} (hab : a < b) (c : ℕ) :
    ((2:ℤ)^a + 2^b)^2 ≠ 4 * 2^c := by
  intro h
  have he : ((2:ℕ)^a + 2^b)^2 = 4 * 2^c := by exact_mod_cast h
  have hd : 2^a + 2^b ∣ (2:ℕ)^(2+c) := by
    rw [pow_add, show (2:ℕ)^2 = 4 by decide, ← he, sq]
    exact dvd_mul_right _ _
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact sum_not_pow hab k hk

private theorem double_high {a b : ℕ} (hab : a < b) (c : ℕ) :
    ((2:ℤ)^c)^2 ≠ 4 * (2^a + 2^b) := by
  intro h
  have he : ((2:ℕ)^c)^2 = 4 * (2^a + 2^b) := by exact_mod_cast h
  have hd : 2^a + 2^b ∣ (2:ℕ)^(c*2) := by
    rw [pow_mul, he]
    exact dvd_mul_left _ _
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  exact sum_not_pow hab k hk

theorem simple_root {p : ℤ[X]} {n : ℕ} (hn : p.natDegree = n) (hn' : 0 < n)
    (h : ∀ i, 0 < i → i < n → p.coeff i = 0) :
    p^2 = C ((p.coeff 0)^2) + C (2*p.coeff 0*p.coeff n)*X^n +
        C ((p.coeff n)^2)*X^(2*n) := by
  have hp : p = C (p.coeff 0) + C (p.coeff n) * X^n := by
    ext j
    rw [coeff_add, coeff_C, coeff_C_mul_X_pow]
    split
    · rename_i hj; rw [hj, if_neg (by omega : 0 ≠ n), add_zero]
    · rename_i hj
      split
      · rename_i hj'; rw [hj', zero_add]
      · rename_i hj'
        by_cases h' : j < n
        · rw [h j (by omega) h', zero_add]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j), zero_add]
  conv => lhs; rw [hp]
  rw [map_pow, map_mul, map_mul, show C (2:ℤ) = 2 by simp, map_pow, Nat.mul_comm 2 n, pow_mul]
  ring

theorem simple_coeff {p : ℤ[X]} {n : ℕ} (hn : p.natDegree = n) (hn' : 0 < n)
    (h : ∀ i, 0 < i → i < n → p.coeff i = 0)
    (h0 : (p^2).coeff 0 = 1) :
    ((p^2).coeff n)^2 = 4 * (p^2).coeff (2*n) ∧
      ∀ i, 0 < i → (p^2).coeff i ≠ 0 → i = n ∨ i = 2*n := by
  rw [simple_root hn hn' h] at h0 ⊢
  have hnz : n ≠ 0 := by omega
  have h2z : 2*n ≠ 0 := by omega
  have h2n : 2*n ≠ n := by omega
  simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, ite_true,
      if_neg hnz.symm,if_neg h2z.symm, add_zero] at h0
  constructor
  · simp only [coeff_add, coeff_C, coeff_C_mul_X_pow, ite_true,
      if_neg hnz,if_neg h2z,if_neg h2n,if_neg h2n.symm,
      add_zero, zero_add]
    rw [mul_pow, mul_pow, h0]
    ring
  · intro i hi hip
    by_contra! h'
    rw [coeff_add, coeff_add, coeff_C, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
      if_neg hi.ne', if_neg h'.1, if_neg h'.2, zero_add,zero_add] at hip
    exact hip rfl

theorem split_powers {a b c n A B D : ℕ} (hab : a < b) (hbc : b < c)
    (hn : 0 < n) (hA : A = n ∨ A = 2*n) (hB : B = n ∨ B = 2*n) (hD : D = n ∨ D = 2*n)
    (h : ((if n = A then (2:ℤ)^a else 0) + (if n = B then 2^b else 0)
          + (if n = D then 2^c else 0))^2 =
        4 * ((if 2*n = A then (2:ℤ)^a else 0) + (if 2*n = B then 2^b else 0)
          + (if 2*n = D then 2^c else 0))) : False := by
  have h2n : 2*n ≠ n := by omega
  rcases hA with rfl|rfl <;> rcases hB with rfl|rfl <;> rcases hD with rfl|rfl <;>
    simp only [ite_true, if_neg h2n, if_neg h2n.symm,
      zero_add, add_zero, mul_zero] at h
  · exact (by positivity : ((2:ℤ)^a+2^b+2^c)^2 ≠ 0) h
  · exact double_low hab c h
  · exact double_low (hab.trans hbc) b h
  · exact double_high hbc a h
  · exact double_low hbc a h
  · exact double_high (hab.trans hbc) b h
  · exact double_high hab c h
  · rw [zero_pow (by decide : 2 ≠ 0)] at h
    exact (by positivity : 4 * ((2:ℤ)^a+2^b+2^c) ≠ 0) h.symm

theorem nonsquare {a b c A B D : ℕ} (hab : a < b) (hbc : b < c)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) (p : ℤ[X]) :
    p^2 ≠ 1 + C (2^a) * X^A + C (2^b) * X^B + C (2^c) * X^D := by
  intro he
  have hc (j : ℕ) : (p^2).coeff j =
      (if j = 0 then 1 else 0) + (if j = A then 2^a else 0) +
        (if j = B then 2^b else 0) + (if j = D then 2^c else 0) := by
    rw [he, coeff_add, coeff_add, coeff_add, coeff_one, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow, coeff_C_mul_X_pow]
  have h0 : (p^2).coeff 0 = 1 := by
    rw [hc, if_pos rfl, if_neg hA.ne, if_neg hB.ne, if_neg hD.ne]
    ring
  have ha : 0 < (2:ℤ)^a := by positivity
  have hb : 0 < (2:ℤ)^b := by positivity
  have hd : 0 < (2:ℤ)^c := by positivity
  have hpos (j : ℕ) : 0 ≤ (p^2).coeff j := by
    rw [hc]; split_ifs <;> omega
  have hiff (j : ℕ) (hj : 0 < j) : (p^2).coeff j ≠ 0 ↔ j=A ∨ j=B ∨ j=D := by
    rw [hc, if_neg hj.ne']
    split_ifs <;> omega
  have ha' := (hiff A hA).mpr (.inl rfl)
  have hb' := (hiff B hB).mpr (.inr (.inl rfl))
  have hd' := (hiff D hD).mpr (.inr (.inr rfl))
  let n := p.natDegree
  have hdeg : (p^2).natDegree = 2*n := natDegree_pow p 2
  have hn : 0 < n := by
    by_contra! hz
    exact ha' (coeff_eq_zero_of_natDegree_lt (by omega))
  have hp : p^2 ≠ 0 := by
    intro h
    rw [h, coeff_zero] at h0
    omega
  have htop : (p^2).coeff (2*n) ≠ 0 := by
    rw [← hdeg, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  have ht : p.coeff n ≠ 0 := by
    rw [show n = p.natDegree from rfl, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by intro h; rw [h] at hp; simp at hp)
  have hint : ∀ i, 0 < i → i < n → p.coeff i = 0 := by
    intro i hi hi'
    by_contra hi''
    obtain ⟨r,s,t,hr,hr',hs,hs',hrs,ht',ht'',hrp,hsp,htp⟩ :=
      many (show p.natDegree = n from rfl) hi hi' hi'' ht h0 hpos
    have h₁ := (hiff r hr).mp hrp
    have h₂ := (hiff s hs).mp hsp
    have h₃ := (hiff t (by omega)).mp htp
    have h₄ := (hiff (2*n) (by omega)).mp htop
    omega
  obtain ⟨hrel,hns⟩ := simple_coeff (show p.natDegree = n from rfl) hn hint h0
  rw [hc, hc, if_neg hn.ne', if_neg (by omega : 2*n ≠ 0),
    zero_add, zero_add] at hrel
  exact split_powers hab hbc hn (hns A hA ha') (hns B hB hb') (hns D hD hd') hrel

end FourOnes.Sparse
end

section
namespace FourOnes.Sparse
open Polynomial Finset
noncomputable section

private theorem small_prefix {α : Type} {s : Finset α} (w : α → ℤ) (e : α → ℕ)
    {m L : ℕ} (hw : (∑ i ∈ s, |w i|) < 2^L)
    (h : ∀ i ∈ s, e i + L < m) :
    2 * |∑ i ∈ s, w i * 2^e i| < 2^m := by
  by_cases hs : s.Nonempty
  · obtain ⟨i,hi⟩ := hs
    have hm := h i hi
    calc
      _ ≤ 2 * ∑ i ∈ s, |w i * 2^e i| :=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ((∑ i ∈ s, |w i|) * 2^(m-L-1)) := by
        rw [sum_mul]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^e j)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (by have := h j hj; omega)) (abs_nonneg _)
      _ < 2 * ((2:ℤ)^L * 2^(m-L-1)) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_succ', show L+(m-L-1)+1=m by omega]
  · rw [not_nonempty_iff_eq_empty.mp hs,sum_empty,abs_zero,mul_zero]
    positivity

private theorem split_weight {a b : ℤ} {m c : ℕ} (h : a+b=0 ∨ a+b=2^c)
    (ha : 2 * |a| < 2^m) (hb : (2:ℤ)^m ∣ b) : a=0 ∨ b=0 := by
  have p : 0 < (2:ℤ)^m := by positivity
  by_cases hh : (2:ℤ)^m ∣ a+b
  · left
    have hd : (2:ℤ)^m ∣ a := by simpa using dvd_sub hh hb
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos p]
      omega)
  right
  rcases h with h|h
  · exact (hh (by rw [h]; exact dvd_zero _)).elim
  have hc : c < m := by
    by_contra! h'
    exact hh (by rw [h]; exact pow_dvd_pow _ h')
  have hv : 0 < (2:ℤ)^c := by positivity
  have hw := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hc
  rw [pow_succ] at hw
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hb (by
    rw [← Int.ofNat_lt, Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos p, abs_lt]
    have hz := le_abs_self a
    have hz' := neg_le_abs a
    omega)

theorem lift_sum {α : Type} (s : Finset α) (w : α → ℤ) (e d : α → ℕ)
    {L c : ℕ} (hw : (∑ i ∈ s, |w i|) < 2^L)
    (hd : ∀ i ∈ s, 0 < d i)
    (hg : ∀ i ∈ s, ∀ j ∈ s, e i ≤ e j → e j ≤ e i + L → d i = d j)
    (h : (∑ i ∈ s, w i * 2^e i) = 0 ∨ (∑ i ∈ s, w i * 2^e i) = 2^c) :
    ∃ D : ℕ, 0 < D ∧
      (∑ i ∈ s, C (w i * 2^e i) * X^d i) = C (∑ i ∈ s, w i * 2^e i) * X^D := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨a,ha,ha'⟩ := exists_min_image s e hs
      by_cases hdiff : (s.filter (fun i => d i ≠ d a)).Nonempty
      · obtain ⟨b,hb,hb'⟩ := exists_min_image _ e hdiff
        obtain ⟨hbs,hba⟩ := mem_filter.mp hb
        let l := s.filter (fun i => e i < e b)
        let u := s.filter (fun i => ¬ e i < e b)
        have hu : u ⊂ s := by
          apply filter_ssubset.mpr
          exact ⟨a,ha,by
            have hmin := ha' b hbs
            have hg' := hg a ha b hbs hmin
            by_contra! he
            exact hba (hg' (by omega)).symm⟩
        have hl : ∀ i ∈ l, d i = d a := by
          intro i hi
          obtain ⟨his,hib⟩ := mem_filter.mp hi
          by_contra h'
          exact (not_le_of_gt hib) (hb' i (mem_filter.mpr ⟨his,h'⟩))
        have hm : ∀ t : Finset α, t ⊆ s → (∑ i ∈ t, |w i|) < 2^L := by
          intro t ht
          exact (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => abs_nonneg _)).trans_lt hw
        have hsm := small_prefix w e (hm l (filter_subset _ _)) (m:=e b) (by
          intro i hi
          obtain ⟨his,hib⟩ := mem_filter.mp hi
          by_contra! hh
          exact hba ((hg i his b hbs hib.le hh).symm.trans (hl i hi)))
        have hdiv : (2:ℤ)^e b ∣ ∑ i ∈ u, w i * 2^e i := by
          apply dvd_sum
          intro i hi
          exact dvd_mul_of_dvd_right (pow_dvd_pow _ (not_lt.mp (mem_filter.mp hi).2)) _
        have split (β : Type) [AddCommMonoid β] (f : α → β) :
            ∑ i ∈ s, f i = ∑ i ∈ l, f i + ∑ i ∈ u, f i :=
          (sum_filter_add_sum_filter_not s (fun i => e i < e b) f).symm
        rw [split ℤ _] at h
        have he := split_weight h hsm hdiv
        have hrec := ih u hu (hm u hu.1) (fun i hi => hd i (hu.1 hi))
          (fun i hi j hj => hg i (hu.1 hi) j (hu.1 hj)) (by
            rcases he with he|he
            · rwa [he, zero_add] at h
            · exact Or.inl he)
        obtain ⟨D,hD,hrec⟩ := hrec
        have heq : (∑ i ∈ l, C (w i * 2^e i) * X^d i) =
            C (∑ i ∈ l, w i * 2^e i) * X^d a := by
          rw [map_sum, sum_mul]
          exact sum_congr rfl (fun i hi => by rw [hl i hi])
        rw [split ℤ[X] _, split ℤ _, heq,hrec]
        rcases he with he|he
        · exact ⟨D,hD,by rw [he,map_zero,zero_mul,zero_add,zero_add]⟩
        · exact ⟨d a,hd a ha,by rw [he,map_zero,zero_mul,add_zero,add_zero]⟩
      · refine ⟨d a,hd a ha,?_⟩
        rw [map_sum,sum_mul]
        apply sum_congr rfl
        intro i hi
        have hv : d i = d a := by
          by_contra hh
          exact hdiff ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩
        rw [hv]
    · exact ⟨1,by decide,by simp [not_nonempty_iff_eq_empty.mp hs]⟩

private theorem direction_int {k U V : ℤ} (hk : 1 ≤ k) (hU : 24*k^2 < U) (hV : 0 < V) :
    ∃ u v : ℕ, 0 < u ∧ ∀ p q : ℤ, |q| ≤ 2*k → |p*U+q*V| ≤ 6*k →
      p*u+q*v = 0 := by
  have hU' : 6*k < U := by nlinarith
  have h0 : ∀ p : ℤ, |p*U| ≤ 6*k → p = 0 := by
    intro p hp
    by_contra h
    have hh : 1 ≤ |p| := by have := abs_pos.mpr h; omega
    rw [abs_mul, abs_of_pos (by omega : 0 < U)] at hp
    nlinarith
  by_cases h : ∃ p q : ℤ, 0 < q ∧ q ≤ 2*k ∧ |p*U+q*V| ≤ 6*k
  · obtain ⟨p,q,hq,hq',he⟩ := h
    have hp : p ≤ 0 := by
      by_contra! h'
      have h'' : 1 ≤ p := h'
      have := (abs_le.mp he).2
      nlinarith
    refine ⟨q.toNat,(-p).toNat,by omega,?_⟩
    intro x y hy he'
    rw [Int.toNat_of_nonneg hq.le, Int.toNat_of_nonneg (by omega : 0 ≤ -p)]
    have hdet := FourOnesAnalytic.edges_collinear (by omega) hU hy
      (by rwa [abs_of_pos hq] : |q| ≤ 2*k) he' he
    linear_combination hdet
  · refine ⟨1,0,by decide,?_⟩
    intro p q hq he
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hq'|hq'|hq'
      · apply False.elim
        exact h ⟨-p,-q,by omega,by rw [abs_of_neg hq'] at hq; exact hq,
          by rw [neg_mul,neg_mul,← neg_add,abs_neg]; exact he⟩
      · exact hq'
      · exact (h ⟨p,q,hq',by rw [abs_of_pos hq'] at hq; exact hq,he⟩).elim
    rw [hq0,zero_mul,add_zero] at he
    simp [h0 p he]

def weight (U V : ℕ) (i : ℕ × ℕ) := i.1*U + i.2*V

theorem direction {k U V : ℕ} (hk : 1 ≤ k) (hU : 24*k^2 < U) (hV : 0 < V) :
    ∃ u v : ℕ, 0 < u ∧ ∀ i j : ℕ × ℕ, i.2 ≤ 2*k → j.2 ≤ 2*k →
      weight U V i ≤ weight U V j → weight U V j ≤ weight U V i + 6*k →
      weight u v i = weight u v j := by
  obtain ⟨u,v,hu,h⟩ := direction_int (k:=k) (U:=U) (V:=V)
    (by exact_mod_cast hk) (by exact_mod_cast hU) (by exact_mod_cast hV)
  refine ⟨u,v,hu,?_⟩
  intro i j hi hj he he'
  unfold weight at *
  have h₁ : (i.1:ℤ)*U+i.2*V ≤ j.1*U+j.2*(V:ℤ) := by exact_mod_cast he
  have h₂ : (j.1:ℤ)*U+j.2*V ≤ i.1*U+i.2*V+6*(k:ℤ) := by exact_mod_cast he'
  have hv := h (i.1-j.1) (i.2-j.2) (by rw [abs_le]; omega)
    (by rw [abs_le]; constructor <;> linarith)
  have heq : (i.1:ℤ)*u+i.2*v = j.1*u+j.2*(v:ℤ) := by linarith
  exact_mod_cast heq

end
end FourOnes.Sparse
end

section
namespace FourOnes.Sparse
open Polynomial Finset
noncomputable section

abbrev Idx := ℕ × ℕ
abbrev QIdx := (Idx × Idx) ⊕ (Idx ⊕ Bool)

def terms (s : Finset Idx) : Finset QIdx :=
  (s ×ˢ s).disjSum (s.disjSum (univ : Finset Bool))

def ix : QIdx → Idx
  | .inl (i,j) => (i.1+j.1,i.2+j.2)
  | .inr (.inl i) => i
  | .inr (.inr true) => (1,0)
  | .inr (.inr false) => (1,1)

def wt (w : Idx → ℤ) : QIdx → ℤ
  | .inl (i,j) => w i * w j
  | .inr (.inl i) => 2 * w i
  | .inr (.inr _) => -4

theorem terms_bound {s : Finset Idx} {k : ℕ} (hk : 1 ≤ k)
    (hs : ∀ i ∈ s, 0 < i.1 ∧ i.2 ≤ k) :
    ∀ i ∈ terms s, 0 < (ix i).1 ∧ (ix i).2 ≤ 2*k := by
  intro i hi
  rcases i with ⟨i,j⟩|i|b
  · rw [terms,inl_mem_disjSum,mem_product] at hi
    have := hs i hi.1
    have := hs j hi.2
    simp only [ix]
    omega
  · rw [terms,inr_mem_disjSum,inl_mem_disjSum] at hi
    have := hs i hi
    simp only [ix]
    omega
  · cases b <;> simp only [ix] <;> omega

theorem terms_size (s : Finset Idx) (w : Idx → ℤ) :
    (∑ i ∈ terms s, |wt w i|) = (1 + ∑ i ∈ s, |w i|)^2 + 7 := by
  rw [terms,sum_disjSum,sum_disjSum,sum_product,Fintype.sum_bool]
  simp only [wt,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℤ) < 2),
    abs_of_pos (by norm_num : (0:ℤ) < 4)]
  rw [← sum_mul_sum, ← mul_sum]
  ring

variable {R : Type} [CommRing R]

def atom (φ : ℤ →+* R) (x : R) (U V u v : ℕ) (i : Idx) (c : ℤ) :=
  φ (c * 2^weight U V i) * x^weight u v i

theorem atom_mul (φ : ℤ →+* R) (x : R) (U V u v : ℕ) (i j : Idx) (c d : ℤ) :
    atom φ x U V u v (i.1+j.1,i.2+j.2) (c*d) =
    atom φ x U V u v i c * atom φ x U V u v j d := by
  have h (a b : ℕ) :
      weight a b (i.1+j.1,i.2+j.2) = weight a b i + weight a b j := by
    unfold weight; ring
  rw [atom,h,h,pow_add,pow_add,atom,atom]
  simp only [map_mul]
  ring

theorem atom_double (φ : ℤ →+* R) (x : R) (U V u v : ℕ) (i : Idx) (c : ℤ) :
    atom φ x U V u v i (2*c) = 2 * atom φ x U V u v i c := by
  unfold atom
  rw [mul_assoc, map_mul, map_ofNat, mul_assoc]

theorem atom_base (φ : ℤ →+* R) (x : R) (U V u v j : ℕ) :
    atom φ x U V u v (1,j) (-4) = -(φ (2^(U+j*V+2)) * x^(u+j*v)) := by
  unfold atom weight
  simp only [one_mul]
  rw [pow_add _ _ 2, show (2:ℤ)^2=4 by norm_num, mul_comm (-4), mul_neg, map_neg, neg_mul]

theorem sum_square (φ : ℤ →+* R) (x : R) (U V u v : ℕ) (s : Finset Idx) (w : Idx → ℤ) :
    (1 + ∑ i ∈ s, atom φ x U V u v i (w i))^2 =
      1 + φ (2^(U+2)) * x^u + φ (2^(U+V+2)) * x^(u+v) +
        ∑ i ∈ terms s, atom φ x U V u v (ix i) (wt w i) := by
  rw [terms,sum_disjSum,sum_disjSum,sum_product,Fintype.sum_bool]
  simp only [ix,wt,atom_mul,atom_double,atom_base,zero_mul,add_zero,one_mul]
  rw [← sum_mul_sum, ← mul_sum]
  ring

theorem no_sum {s : Finset (ℕ × ℕ)} {w : ℕ × ℕ → ℤ} {k U V c : ℕ}
    (hk : 1 ≤ k) (hU : 24*k^2 < U) (hV : 0 < V) (hc : U+V+2 < c)
    (hs : ∀ i ∈ s, 0 < i.1 ∧ i.2 ≤ k)
    (hw : (1 + ∑ i ∈ s, |w i|)^2+8 < 2^(6*k)) :
    (1 + ∑ i ∈ s, w i * 2^(i.1*U+i.2*V))^2 ≠ 1 + 2^(U+2) + 2^(U+V+2) + 2^c := by
  intro he
  obtain ⟨u,v,hu,hdir⟩ := direction hk hU hV
  have hq := sum_square (RingHom.id ℤ) 1 U V u v s w
  simp only [atom, RingHom.id_apply, one_pow, mul_one] at hq
  change (1 + ∑ i ∈ s, w i * 2^(weight U V i))^2 = _ at he
  rw [he] at hq
  have hsum := (add_left_cancel hq).symm
  have hbound := terms_bound hk hs
  obtain ⟨D,hD,hpoly⟩ := lift_sum (terms s) (wt w)
    (fun i => weight U V (ix i)) (fun i => weight u v (ix i))
    (L:=6*k) (c:=c) (by rw [terms_size]; exact lt_trans (by simp) hw)
    (by
      intro i hi
      exact Nat.add_pos_left (Nat.mul_pos (hbound i hi).1 hu) _)
    (fun i hi j hj => hdir _ _ (hbound i hi).2 (hbound j hj).2)
    (Or.inr hsum)
  rw [hsum] at hpoly
  have hformal := sum_square (C : ℤ →+* ℤ[X]) X U V u v s w
  unfold atom at hformal
  rw [hpoly] at hformal
  exact nonsquare (by omega : U+2 < U+V+2) hc hu (by omega : 0 < u+v) hD _ hformal

end
end FourOnes.Sparse
end

section
namespace FourOnes
open FourOnesAnalytic
def GapInput : Prop := ∀ x a b c, Large x a b c →
  a-2 ≤ 24*((c-3)/(2*(a-2))+1)^2

lemma cubic (gap : GapInput) {x a b c : ℕ} (h : Large x a b c) :
    (a-2)^3 < 54*c^2 := by
  obtain ⟨_,hab,hbc,_⟩ := h.1
  have hk : 2*(a-2)*((c-3)/(2*(a-2))+1) ≤ c-3+2*(a-2) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  calc
    _ ≤ 6*(c-3+2*(a-2))^2 := cubic_bound (gap x a b c h) hk
    _ < 6*(3*c)^2 := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega) (by decide)) (by decide)
    _ = _ := by ring

end FourOnes
end

section
namespace FourOnes

abbrev Cut (x c k U V t : ℕ) : Prop :=
  t ≤ c-1 ∧ t < (k+1)*U ∧ 3*k < t ∧ x < 2^(t-1) ∧
    ∀ i j : ℕ, j ≤ i → i ≤ k → i*U+j*V < t → i*U+j*V < t-3*k

def CutInput : Prop :=
  ∀ x a b c : ℕ, Large x a b c →
    ∀ k U V : ℕ, k=(c-3)/(2*U)+1 → U=a-2 → V=b-a → 24*k^2 < U →
    ∃ t : ℕ, Cut x c k U V t

def Extraction : Prop :=
  ∀ x a b c : ℕ, Large x a b c →
    ∀ k U V : ℕ, k=(c-3)/(2*U)+1 → U=a-2 → V=b-a → 24*k^2 < U →
    ∃ (S : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℤ),
      (∀ i ∈ S, 0 < i.1 ∧ i.2 ≤ k) ∧
      (1 + ∑ i ∈ S, |f i|)^2+8 < (2:ℤ)^(6*k) ∧
      (1 + ∑ i ∈ S, f i*(2:ℤ)^(i.1*U+i.2*V))^2=(x:ℤ)^2
end FourOnes
end

section
/-! ## The gap in the binomial expansion -/

namespace FourOnes.Sparse

theorem gap (ex : FourOnes.Extraction) : FourOnes.GapInput := by
  intro x a b c h
  obtain ⟨ha, hab, hbc, hs⟩ := h.1
  let U := a-2
  let V := b-a
  let k := (c-3)/(2*U)+1
  change U ≤ 24*k^2
  by_contra! hU
  obtain ⟨s,w,hi,hw,he⟩ := ex x a b c h k U V rfl rfl rfl hU
  have hV : 0 < V := by unfold V; omega
  have ha' : U+2 = a := by unfold U; omega
  have hb' : U+V+2 = b := by unfold V; omega
  apply no_sum (Nat.succ_pos _) hU hV (by omega : U+V+2 < c) hi hw
  rw [he,ha',hb']
  exact_mod_cast hs

end FourOnes.Sparse
end

section
namespace FourOnes

private theorem emptyBlock (M D U V k : ℕ) (hspace : D*(k+2) < U) :
    ∃ n : Fin (k+2), ∀ i j : ℕ, j ≤ k → i*U+j*V < M+D*n.val →
      i*U+j*V < M+D*n.val-D := by
  by_contra! h
  have bad : ∀ n : Fin (k+2), ∃ p : ℕ × Fin (k+1),
      (p.1*U+p.2.val*V < M+D*n.val) ∧ M+D*n.val-D ≤ p.1*U+p.2.val*V := by
    intro n
    obtain ⟨i,j,hj,h₁,h₂⟩ := h n
    exact ⟨⟨i,⟨j,Nat.lt_succ_of_le hj⟩⟩,h₁,h₂⟩
  let f := fun n => Classical.choose (bad n)
  have distinct : ∀ m n : Fin (k+2), m.val < n.val → (f m).2 ≠ (f n).2 := by
    intro m n hmn he
    have h₁ := Classical.choose_spec (bad m)
    have h₂ := Classical.choose_spec (bad n)
    change (f m).1*U+(f m).2.val*V < _ ∧ _ ≤ (f m).1*U+(f m).2.val*V at h₁
    change (f n).1*U+(f n).2.val*V < _ ∧ _ ≤ (f n).1*U+(f n).2.val*V at h₂
    rw [he] at h₁
    have hmn' := Nat.mul_le_mul_left D (show m.val+1 ≤ n.val from hmn)
    rw [Nat.mul_succ] at hmn'
    have hi : (f m).1 < (f n).1 := by
      by_contra! h'
      have := Nat.mul_le_mul_right U h'
      omega
    have hi' := Nat.mul_le_mul_right U (show (f m).1+1 ≤ (f n).1 from hi)
    rw [Nat.succ_mul] at hi'
    have hn := Nat.mul_le_mul_left D (show n.val ≤ k+1 by omega)
    rw [show k+2 = k+1+1 by omega,Nat.mul_succ] at hspace
    omega
  have inj : Function.Injective (fun n => (f n).2) := by
    intro m n he
    rcases lt_trichotomy m.val n.val with hmn|hmn|hmn
    · exact (distinct m n hmn he).elim
    · exact Fin.ext hmn
    · exact (distinct n m hmn he.symm).elim
  have hcard := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_fin] at hcard
  omega

private theorem cutRoot {x a b c t : ℕ} (h : Expansion x a b c)
    (ht : c/2+2 ≤ t) : x < 2^(t-1) := by
  obtain ⟨ha,hab,hbc,hs⟩ := h
  have h₁ := Nat.pow_le_pow_right (by decide : 0<2) (show a+1 ≤ b from hab)
  have h₂ := Nat.pow_le_pow_right (by decide : 0<2) (show b+1 ≤ c from hbc)
  have h₃ := Nat.pow_lt_pow_right (by decide : 1<2) (show 0 < a by omega)
  rw [pow_succ] at h₁ h₂
  rw [pow_zero] at h₃
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←pow_mul]
  have h₄ : x^2 < 2^(c+1) := by rw [pow_succ 2 c]; omega
  exact h₄.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem gapChoice : CutInput := by
  intro x a b c h k U V hk hu _hv hbig
  obtain ⟨ha,hab,hbc,_⟩ := h.1
  have hk₁ : 1 ≤ k := by rw [hk]; exact Nat.succ_pos _
  have hU : 0 < U := by omega
  have hc : c-3 < 2*(k*U) := by
    rw [show 2*(k*U)=k*(2*U) by ring]
    exact Nat.lt_mul_of_div_lt (by omega) (by omega)
  have hk₂ : k ≤ k^2 := by nlinarith
  have hs : 3*k*(k+2) < U := by nlinarith
  obtain ⟨n,hn⟩ := emptyBlock (c/2+2) (3*k) U V k hs
  have hmax : 3*k*n.val ≤ 6*k^2 := by
    exact (Nat.mul_le_mul_left (3*k) (show n.val ≤ k+1 by omega)).trans (by nlinarith)
  refine ⟨c/2+2+3*k*n.val,by omega,?_,by omega,cutRoot h.1 (by omega),?_⟩
  · rw [Nat.succ_mul k U]
    omega
  · intro i j hj hi
    exact hn i j (hj.trans hi)

end FourOnes
end

section
namespace FourOnes
namespace GapTrunc
open Finset Polynomial FourOnes.Pade FourOnes.Pade.Polynomials
noncomputable section

def rows (k : ℕ) : Finset (ℕ × ℕ) :=
  ((range (k+1)) ×ˢ (range (k+1))).filter (fun p => 0 < p.1 ∧ p.2 ≤ p.1)

theorem mem_rows {p : ℕ × ℕ} {k : ℕ} :
    p ∈ rows k ↔ 0 < p.1 ∧ p.2 ≤ p.1 ∧ p.1 ≤ k := by
  simp only [rows,mem_filter,mem_product,mem_range]
  omega

theorem sum_rows (k : ℕ) (f : ℕ × ℕ → ℤ) :
    (∑ p ∈ rows k, f p) =
      ∑ i ∈ range k, ∑ j ∈ range (i+1+1), f (i+1,j) := by
  symm
  rw [sum_sigma' (σ:=fun _ => ℕ)]
  refine sum_bij (fun a _ => (a.1+1,a.2)) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    simp only [mem_sigma,mem_range,mem_rows] at *
    omega
  · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ h
    simp only [Prod.mk.injEq,Nat.add_right_cancel_iff] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  · rintro ⟨i,j⟩ h
    simp only [mem_rows] at h
    refine ⟨⟨i-1,j⟩,?_,?_⟩
    · simp only [mem_sigma,mem_range];omega
    · change (i-1+1,j) = (i,j)
      rw [Nat.sub_add_cancel h.1]
  · exact fun _ _ => rfl

def cf (p : ℕ × ℕ) : ℤ := scaled 1 p.1 * (p.1.choose p.2 : ℤ)
def weight (U V : ℕ) (p : ℕ × ℕ) := p.1*U + p.2*V
def arg (U V : ℕ) : ℤ := 2^U*(1+2^V)
def low (k U V t : ℕ) : Finset (ℕ × ℕ) := (rows k).filter (fun p => weight U V p < t)
def evalTerm (U V : ℕ) (p : ℕ × ℕ) : ℤ := cf p * 2^weight U V p
def small (k U V t : ℕ) : ℤ := 1 + ∑ p ∈ low k U V t, evalTerm U V p

theorem scaled_const : scaled 1 0 = 1 := by
  apply Int.cast_injective (α:=ℚ)
  rw [scaled_cast,Ring.choose_zero_right,pow_zero,one_mul,Int.cast_one]

theorem half_bound (i : ℕ) : |Ring.choose (1/2:ℚ) (i+1)| ≤ 1/2 := by
  rw [← falling_choose]
  induction i with
  | zero => norm_num [fallingBinom]
  | succ i ih =>
    have he (k : ℕ) : fallingBinom (1/2) (k+1) =
        fallingBinom (1/2) k * (1/2-k) / ((k:ℚ)+1) := by
      rw [fallingBinom,fallingBinom,prod_range_succ,Nat.factorial_succ]
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [he (i+1),abs_div,abs_mul,abs_of_pos (by positivity : (0:ℚ)<(i+1:ℕ)+1)]
    apply (div_le_iff₀ (by positivity)).mpr
    apply mul_le_mul ih _ (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) (i+1)]

theorem scaled_bound (i : ℕ) : |scaled 1 (i+1)| ≤ 2*4^i := by
  apply (Int.cast_le (R:=ℚ)).mp
  rw [Int.cast_abs,scaled_cast,Nat.cast_one,show (1:ℚ)-1/2=1/2 by norm_num,abs_mul,
    abs_of_pos (by positivity : (0:ℚ) < 4^(i+1))]
  push_cast
  apply (mul_le_mul_of_nonneg_right (half_bound i) (by positivity : (0:ℚ) ≤ 4^(i+1))).trans
  rw [pow_succ]
  linarith

theorem row_bound (i : ℕ) :
    (∑ j ∈ range (i+1+1), |cf (i+1,j)|) ≤ 4*(8:ℤ)^i := by
  simp only [cf,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) _),← mul_sum]
  rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  apply (mul_le_mul_of_nonneg_right (scaled_bound i) (by positivity : (0:ℤ) ≤ 2^(i+1))).trans
  rw [pow_succ,show (8:ℤ) = 4*2 by norm_num,mul_pow]
  exact le_of_eq (by ring)

theorem mass (k : ℕ) :
    1 + (∑ p ∈ rows k, |cf p|) ≤ (8:ℤ)^k := by
  rw [sum_rows]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    linarith [row_bound k,show (0:ℤ) ≤ 8^k by positivity]

theorem mass_strict {k : ℕ} (hk : 0 < k) (U V t : ℕ) :
    1 + (∑ p ∈ low k U V t, |cf p|) < (2:ℤ)^(3*k) := by
  have h := sum_le_sum_of_subset_of_nonneg
    (show low k U V t ⊆ rows k from filter_subset _ _) (f:=fun p => |cf p|)
    (fun p _ _ => abs_nonneg _)
  rw [pow_mul,show (2:ℤ)^3 = 8 by norm_num]
  apply lt_of_le_of_lt (add_le_add_right h 1)
  cases k with
  | zero => omega
  | succ k =>
    have hh := mass k
    rw [sum_rows] at hh
    rw [sum_rows,sum_range_succ,pow_succ]
    linarith [row_bound k,show (0:ℤ)<8^k by positivity]

theorem norm_bound {k : ℕ} (hk : 0 < k) (U V t : ℕ) :
    (1 + (∑ p ∈ low k U V t, |cf p|))^2+8 < (2:ℤ)^(6*k) := by
  have hl := mass_strict hk U V t
  have hu : 8 ≤ (2:ℤ)^(3*k) := by
    exact le_trans (by decide : (8:ℤ) ≤ 2^3)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hm : 0 ≤ 1 + (∑ p ∈ low k U V t, |cf p|) :=
    add_nonneg (by decide) (sum_nonneg fun _ _ => abs_nonneg _)
  rw [show 6*k = 3*k*2 by ring,pow_mul]
  nlinarith [pow_le_pow_left₀ hm (show
    1 + (∑ p ∈ low k U V t, |cf p|) ≤ (2:ℤ)^(3*k)-1 by omega) 2]

theorem expand_row (U V i : ℕ) :
    scaled 1 i * arg U V ^ i = ∑ j ∈ range (i+1), evalTerm U V (i,j) := by
  rw [arg,mul_pow,add_comm (1:ℤ),add_pow,mul_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [evalTerm,cf,weight,one_pow,mul_one,pow_add,pow_mul,mul_comm i U,mul_comm j V]
  ring

theorem expand (k U V : ℕ) :
    eval (arg U V) (F k) = 1 + ∑ p ∈ rows k, evalTerm U V p := by
  rw [F,A,eval_finsetSum,sum_range_succ',sum_rows]
  simp only [eval_mul,eval_C,eval_pow,eval_X,Nat.choose_zero_right,Nat.cast_one,
    one_mul,scaled_const,pow_zero,mul_one]
  rw [add_comm]
  exact congrArg (1 + ·) (sum_congr rfl fun i _ => expand_row U V (i+1))

theorem discard (k U V t : ℕ) :
    (2:ℤ)^t ∣ eval (arg U V) (F k) - small k U V t := by
  rw [expand,small,add_sub_add_left_eq_sub]
  have he := sum_filter_add_sum_filter_not (rows k)
    (fun p => weight U V p < t) (evalTerm U V)
  rw [← he,low,add_sub_cancel_left]
  apply dvd_sum
  intro p hp
  exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (Nat.le_of_not_lt (mem_filter.mp hp).2)) _

theorem odd_F (k V : ℕ) {U : ℕ} (hu : 0 < U) : Odd (eval (arg U V) (F k)) := by
  have h : (2:ℤ) ∣ ∑ p ∈ rows k, evalTerm U V p := by
    apply dvd_sum
    intro p hp
    have hm := Nat.mul_pos (mem_rows.mp hp).1 hu
    exact dvd_mul_of_dvd_right (dvd_pow_self 2 (show weight U V p ≠ 0 by unfold weight; omega)) _
  rw [expand,Int.odd_iff]
  omega

theorem root_mod {x a b c k U V t : ℕ} (h : Large x a b c) (hu : U=a-2) (hv : V=b-a)
    (ht : Cut x c k U V t) :
    (2:ℤ)^(t+1) ∣ eval (arg U V) (F k) ^ 2 - (x:ℤ)^2 := by
  obtain ⟨ha,hab,_,hs⟩ := h.1
  have he : (x:ℤ)^2 = 1+4*arg U V + 2^c := by
    rw [← Nat.cast_pow,hs]
    push_cast
    have hm : (4:ℤ)*2^U = 2^a := by
      rw [show (4:ℤ) = 2^2 by norm_num, ← pow_add,show 2+U=a by omega]
    have hb : (2:ℤ)^a*2^V = 2^b := by rw [← pow_add,show a+V=b by omega]
    rw [arg,← mul_assoc (4:ℤ),hm,mul_add,mul_one,hb,add_assoc 1]
  have hr := eval_dvd (x:=arg U V) (root k)
  rw [eval_pow,eval_X,eval_sub,eval_pow,eval_add,eval_one,eval_mul,eval_C,eval_X] at hr
  have hd : (2:ℤ)^(t+1) ∣ arg U V ^ (k+1) := by
    rw [arg,mul_pow,← pow_mul,mul_comm U]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ht.2.1) _
  rw [he,← sub_sub]
  exact dvd_sub (dvd_trans hd hr) (pow_dvd_pow 2 (by have := ht.1; have := h.2; omega))

theorem small_bound {x c k U V t : ℕ} (hk : 0 < k) (ht : Cut x c k U V t) :
    |small k U V t| < (2:ℤ)^(t-1) := by
  have hgap := ht.2.2.2.2
  have hlarge := ht.2.2.1
  let e := t-3*k-1
  have h₁ : 1 ≤ (2:ℤ)^e := one_le_pow₀ (by decide)
  calc
    _ ≤ |(1:ℤ)| + |∑ p ∈ low k U V t, evalTerm U V p| := abs_add_le _ _
    _ ≤ (2:ℤ)^e + ∑ p ∈ low k U V t, |evalTerm U V p| :=
      add_le_add (by simpa using h₁) (abs_sum_le_sum_abs _ _)
    _ ≤ (2:ℤ)^e + ∑ p ∈ low k U V t, |cf p| * (2:ℤ)^e := by
      apply add_le_add_right
      apply sum_le_sum
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨_,h₀,h₁⟩ := mem_rows.mp hp
      have g := hgap p.1 p.2 h₀ h₁ hp'
      have he : weight U V p ≤ e := by unfold weight e;omega
      rw [evalTerm,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^weight U V p)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) he) (abs_nonneg _)
    _ = (1 + ∑ p ∈ low k U V t, |cf p|) * (2:ℤ)^e := by
      rw [add_mul,one_mul,sum_mul]
    _ < (2:ℤ)^(3*k) * 2^e :=
      mul_lt_mul_of_pos_right (mass_strict hk U V t) (by positivity)
    _ = _ := by rw [← pow_add,show 3*k+e=t-1 by unfold e;omega]

theorem small_root {x a b c k U V t : ℕ} (h : Large x a b c) (hk : 0 < k)
    (hu : U=a-2) (hv : V=b-a) (ht : Cut x c k U V t) :
    (small k U V t)^2 = (x:ℤ)^2 := by
  obtain ⟨ha,hab,hbc,hs⟩ := h.1
  have hsmall : (small k U V t).natAbs + (x:ℤ).natAbs < ((2:ℤ)^t).natAbs := by
    have hm := small_bound hk ht
    have hx' : (x:ℤ)< 2^(t-1) := by exact_mod_cast ht.2.2.2.1
    have he : (2:ℤ)^t = 2^(t-1)*2 := by
      rw [← pow_succ,Nat.sub_add_cancel (by have := ht.2.2.1;omega)]
    apply (Nat.cast_lt (α:=ℤ)).mp
    rw [Nat.cast_add,Int.natCast_natAbs,Int.natCast_natAbs,Int.natCast_natAbs,
      abs_of_nonneg (Int.natCast_nonneg x),abs_of_nonneg (by positivity : (0:ℤ) ≤ 2^t),he]
    linarith
  have hi := FourOnesAnalytic.truncation_eq (odd_F k V (by omega : 0<U))
    (root_mod h hu hv ht) (discard k U V t) hsmall
  rcases hi with he | he <;> rw [he]
  exact neg_sq _

end
end GapTrunc
open GapTrunc

theorem extraction : Extraction := by
  intro x a b c h k U V hk hu hv hbig
  obtain ⟨t,ht⟩ := gapChoice x a b c h k U V hk hu hv hbig
  have hk' : 0 < k := by rw [hk];exact Nat.succ_pos _
  refine ⟨low k U V t,cf,?_,norm_bound hk' U V t,small_root h hk' hu hv ht⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_rows.mp (Finset.mem_filter.mp hp).1
  exact ⟨h₁,h₂.trans h₃⟩

end FourOnes
end

section
/-! ## Finite checks for the coefficient bounds -/

namespace FourOnesAnalytic.Series.Grid
open Finset Real MeshLog

def num (v : ℚ) : ℕ := ⌊|v| * 200000⌋₊

abbrev OnGrid (v : ℚ) : Prop := |v| * 200000 = (num v:ℚ) ∧ num v ≤ 1200000

def hCap (v : ℚ) : ℚ :=
  v * ((if 0 ≤ v then hi (num v) else lo (num v) : ℤ) : ℚ) / 100000

abbrev Valid (p q : ℚ) : Prop := OnGrid p ∧ OnGrid (-q) ∧ OnGrid (q-p)

def eCap (p q : ℚ) : ℚ :=
  hCap p + hCap (-q) + hCap (q-p)

def grid (x : ℕ) : ℚ := (x:ℚ)/200000

def ok (r : Window) (y : ℚ) : Bool :=
  decide (Valid r.total y) && (List.range (r.J+1)).all fun j =>
    decide (Valid (y-(r.t-j-r.w j)) (r.w j))

def fCap (r : Window) (y : ℚ) : ℚ :=
  eCap r.total y + ∑ j ∈ range (r.J+1), eCap (y-(r.t-j-r.w j)) (r.w j)

theorem h_bound {v : ℚ} (hv : OnGrid v) :
    entH v ≤ (hCap v:ℝ) := by
  by_cases he : v = 0
  · simp [he,entH,hCap]
  have hp : 0 < num v := by
    have hn : 0 < (num v:ℚ) := by rw [← hv.1]; positivity
    exact_mod_cast hn
  have eq : |(v:ℝ)| = (num v:ℝ)/200000 := by
    rw [eq_div_iff (by norm_num : (200000:ℝ) ≠ 0)]
    exact_mod_cast hv.1
  unfold entH hCap
  rw [eq]
  obtain ⟨hl,hu⟩ := logInterval _ hp hv.2
  split
  · rename_i hn
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu (by exact_mod_cast hn)
  · rename_i hn
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonpos_left hl (by exact_mod_cast (not_le.mp hn).le)

theorem e_bound {p q : ℚ} (hv : Valid p q) :
    entE p q ≤ (eCap p q:ℝ) := by
  have hn (x : ℚ) : entH (-x) = -entH x := by simp [entH]
  have h1 := h_bound hv.2.1
  have h2 := h_bound hv.2.2
  rw [hn] at h1
  rw [← neg_sub p q,hn,neg_sub] at h2
  unfold entE eCap
  push_cast
  linarith [h_bound hv.1]

theorem f_bound {r : Window} {y : ℚ} (hv : ok r y = true) :
    entF r y ≤ (fCap r y:ℝ) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hv
  unfold entF fCap
  push_cast
  refine add_le_add (e_bound hv.1) (sum_le_sum ?_)
  intro j hj
  exact e_bound (hv.2 j (mem_range.mp hj))

end FourOnesAnalytic.Series.Grid
end

section
namespace MeshTree

def run (pass : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => pass lo ((lo+hi)/2) hi
  | fuel+1, lo, hi =>
      let x := (lo+hi)/2
      if pass lo x hi then true
      else if lo < hi then run pass fuel lo x && run pass fuel (x+1) hi
      else false

theorem combineRun {p : ℕ → ℕ → ℕ → Bool} {k l r : ℕ}
    (h : l<r) (a : run p k l ((l+r)/2) = true)
    (b : run p k ((l+r)/2+1) r = true) :
    run p (k+1) l r = true := by
  rw [run]
  split
  · rfl
  · simp [a, b]

theorem run_sound {pass : ℕ → ℕ → ℕ → Bool} {fuel lo hi : ℕ}
    (h : run pass fuel lo hi = true) (m : ℕ) (hm : lo ≤ m) (hm' : m ≤ hi) :
    ∃ a x b, lo ≤ a ∧ a ≤ m ∧ m ≤ b ∧ b ≤ hi ∧ a ≤ x ∧ x ≤ b ∧ pass a x b = true := by
  induction fuel generalizing lo hi with
  | zero =>
    exact ⟨lo,(lo+hi)/2,hi,le_rfl,hm,hm',le_rfl,by omega,by omega,h⟩
  | succ fuel ih =>
    rw [run] at h
    split at h
    · rename_i hp
      exact ⟨lo,(lo+hi)/2,hi,le_rfl,hm,hm',le_rfl,by omega,by omega,hp⟩
    split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨hl,hr⟩ := h
      by_cases hm₀ : m ≤ (lo+hi)/2
      · obtain ⟨a,x,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ih hl hm hm₀
        exact ⟨a,x,b,h₁,h₂,h₃,by omega,h₅,h₆,h₇⟩
      · obtain ⟨a,x,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ih hr (by omega) hm'
        exact ⟨a,x,b,by omega,h₂,h₃,h₄,h₅,h₆,h₇⟩
    · contradiction

theorem chain (f : ℕ → ℝ) {a x b m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : a ≤ m) (hb : m ≤ b) (hx : a ≤ x) (hx' : x ≤ b)
    (step : ∀ i, a ≤ i → i < b → |f (i+1) - f i| ≤ δ) :
    |f m - f x| ≤ (↑(b-a) : ℝ) * δ := by
  have aux : ∀ i j, a ≤ i → i ≤ j → j ≤ b → |f j - f i| ≤ (↑(j-i) : ℝ) * δ := by
    intro i j hi hij hj
    have h := dist_le_Ico_sum_of_dist_le (f := f) (d := fun _ => δ) hij
      (fun hk hk' => by rw [dist_comm, Real.dist_eq]; exact step _ (hi.trans hk) (hk'.trans_le hj))
    rw [dist_comm, Real.dist_eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
    exact h
  rcases le_total x m with h|h
  · exact (aux x m hx h hb).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ)
  · rw [abs_sub_comm]
    exact (aux m x ha h hx').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ)

end MeshTree
end

section
namespace FourOnesAnalytic.Series.Grid

def pass (i : Fin 6) (a x b : ℕ) : Bool :=
  let r := template i
  let u := fCap r (grid x) + ((b-a:ℕ):ℚ)*0.0012
  ok r (grid x) && ((List.range (r.J+1)).all fun j =>
    decide (grid a ≤ r.t-j-r.w j → u ≤ level i (grid b) (r.t-j))) &&
    decide (grid a ≤ r.total → u ≤ level i (grid b) (r.t-theta i))

def run (i : Fin 6) : Bool := MeshTree.run (pass i) 20 0 600000

end FourOnesAnalytic.Series.Grid
end

section
namespace FourOnesAnalytic.Series.Grid
set_option maxHeartbeats 120000000
set_option maxRecDepth 32000

private def cell0_0 : PLift (MeshTree.run (pass 0) 17 0 75000 = true) := ⟨by decide +kernel⟩
private def cell0_75001 : PLift (MeshTree.run (pass 0) 16 75001 112500 = true) := ⟨by decide +kernel⟩
private def cell0_112501 : PLift (MeshTree.run (pass 0) 16 112501 150000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell0_150001 : PLift (MeshTree.run (pass 0) 14 150001 159375 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)) ?_)
  all_goals decide +kernel⟩
private def cell0_159376 : PLift (MeshTree.run (pass 0) 14 159376 168750 = true) := ⟨by decide +kernel⟩
private def cell0_168751 : PLift (MeshTree.run (pass 0) 15 168751 187500 = true) := ⟨by decide +kernel⟩
private def cell0_187501 : PLift (MeshTree.run (pass 0) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell0_225001 : PLift (MeshTree.run (pass 0) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell0_300001 : PLift (MeshTree.run (pass 0) 16 300001 337500 = true) := ⟨by decide +kernel⟩
private def cell0_337501 : PLift (MeshTree.run (pass 0) 15 337501 356250 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell0_356251 : PLift (MeshTree.run (pass 0) 15 356251 375000 = true) := ⟨by decide +kernel⟩
private def cell0_375001 : PLift (MeshTree.run (pass 0) 17 375001 450000 = true) := ⟨by decide +kernel⟩
private def cell0_450001 : PLift (MeshTree.run (pass 0) 17 450001 525000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell0_525001 : PLift (MeshTree.run (pass 0) 14 525001 534375 = true) := ⟨by decide +kernel⟩
private def cell0_534376 : PLift (MeshTree.run (pass 0) 14 534376 543750 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)) ?_)
  all_goals decide +kernel⟩
private def cell0_543751 : PLift (MeshTree.run (pass 0) 15 543751 562500 = true) := ⟨by decide +kernel⟩
private def cell0_562501 : PLift (MeshTree.run (pass 0) 16 562501 600000 = true) := ⟨by decide +kernel⟩
private theorem row0 : run 0 = true :=
  (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell0_0.down
    (MeshTree.combineRun (by decide) cell0_75001.down
    cell0_112501.down))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell0_150001.down
    cell0_159376.down)
    cell0_168751.down)
    cell0_187501.down)
    cell0_225001.down))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell0_300001.down
    (MeshTree.combineRun (by decide) cell0_337501.down
    cell0_356251.down))
    cell0_375001.down)
    (MeshTree.combineRun (by decide) cell0_450001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell0_525001.down
    cell0_534376.down)
    cell0_543751.down)
    cell0_562501.down))))
private def cell1_0 : PLift (MeshTree.run (pass 1) 17 0 75000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell1_75001 : PLift (MeshTree.run (pass 1) 17 75001 150000 = true) := ⟨by decide +kernel⟩
private def cell1_150001 : PLift (MeshTree.run (pass 1) 16 150001 187500 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_))
  all_goals decide +kernel⟩
private def cell1_187501 : PLift (MeshTree.run (pass 1) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell1_225001 : PLift (MeshTree.run (pass 1) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell1_300001 : PLift (MeshTree.run (pass 1) 16 300001 337500 = true) := ⟨by decide +kernel⟩
private def cell1_337501 : PLift (MeshTree.run (pass 1) 16 337501 375000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)) ?_)
  all_goals decide +kernel⟩
private def cell1_375001 : PLift (MeshTree.run (pass 1) 17 375001 450000 = true) := ⟨by decide +kernel⟩
private def cell1_450001 : PLift (MeshTree.run (pass 1) 18 450001 600000 = true) := ⟨by decide +kernel⟩
private theorem row1 : run 1 = true :=
  (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell1_0.down
    cell1_75001.down)
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell1_150001.down
    cell1_187501.down)
    cell1_225001.down))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell1_300001.down
    cell1_337501.down)
    cell1_375001.down)
    cell1_450001.down))
private def cell2_0 : PLift (MeshTree.run (pass 2) 16 0 37500 = true) := ⟨by decide +kernel⟩
private def cell2_37501 : PLift (MeshTree.run (pass 2) 16 37501 75000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell2_75001 : PLift (MeshTree.run (pass 2) 15 75001 93750 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell2_93751 : PLift (MeshTree.run (pass 2) 15 93751 112500 = true) := ⟨by decide +kernel⟩
private def cell2_112501 : PLift (MeshTree.run (pass 2) 16 112501 150000 = true) := ⟨by decide +kernel⟩
private def cell2_150001 : PLift (MeshTree.run (pass 2) 17 150001 225000 = true) := ⟨by decide +kernel⟩
private def cell2_225001 : PLift (MeshTree.run (pass 2) 15 225001 243750 = true) := ⟨by decide +kernel⟩
private def cell2_243751 : PLift (MeshTree.run (pass 2) 15 243751 262500 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell2_262501 : PLift (MeshTree.run (pass 2) 14 262501 271875 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell2_271876 : PLift (MeshTree.run (pass 2) 14 271876 281250 = true) := ⟨by decide +kernel⟩
private def cell2_281251 : PLift (MeshTree.run (pass 2) 15 281251 300000 = true) := ⟨by decide +kernel⟩
private def cell2_300001 : PLift (MeshTree.run (pass 2) 19 300001 600000 = true) := ⟨by decide +kernel⟩
private theorem row2 : run 2 = true :=
  (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell2_0.down
    cell2_37501.down)
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell2_75001.down
    cell2_93751.down)
    cell2_112501.down))
    (MeshTree.combineRun (by decide) cell2_150001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell2_225001.down
    cell2_243751.down)
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell2_262501.down
    cell2_271876.down)
    cell2_281251.down))))
    cell2_300001.down)
private def cell3_0 : PLift (MeshTree.run (pass 3) 18 0 150000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_)
  all_goals decide +kernel⟩
private def cell3_150001 : PLift (MeshTree.run (pass 3) 16 150001 187500 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_))
  all_goals decide +kernel⟩
private def cell3_187501 : PLift (MeshTree.run (pass 3) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell3_225001 : PLift (MeshTree.run (pass 3) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell3_300001 : PLift (MeshTree.run (pass 3) 19 300001 600000 = true) := ⟨by decide +kernel⟩
private theorem row3 : run 3 = true :=
  (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell3_0.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell3_150001.down
    cell3_187501.down)
    cell3_225001.down))
    cell3_300001.down)
private def cell4_0 : PLift (MeshTree.run (pass 4) 17 0 75000 = true) := ⟨by decide +kernel⟩
private def cell4_75001 : PLift (MeshTree.run (pass 4) 16 75001 112500 = true) := ⟨by decide +kernel⟩
private def cell4_112501 : PLift (MeshTree.run (pass 4) 15 112501 131250 = true) := ⟨by decide +kernel⟩
private def cell4_131251 : PLift (MeshTree.run (pass 4) 14 131251 140625 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_))
  all_goals decide +kernel⟩
private def cell4_140626 : PLift (MeshTree.run (pass 4) 12 140626 142969 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell4_142970 : PLift (MeshTree.run (pass 4) 12 142970 145313 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_)
  all_goals decide +kernel⟩
private def cell4_145314 : PLift (MeshTree.run (pass 4) 13 145314 150000 = true) := ⟨by decide +kernel⟩
private def cell4_150001 : PLift (MeshTree.run (pass 4) 14 150001 159375 = true) := ⟨by decide +kernel⟩
private def cell4_159376 : PLift (MeshTree.run (pass 4) 13 159376 164063 = true) := ⟨by decide +kernel⟩
private def cell4_164064 : PLift (MeshTree.run (pass 4) 13 164064 168750 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell4_168751 : PLift (MeshTree.run (pass 4) 10 168751 169336 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell4_169337 : PLift (MeshTree.run (pass 4) 10 169337 169922 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_)
  all_goals decide +kernel⟩
private def cell4_169923 : PLift (MeshTree.run (pass 4) 11 169923 171094 = true) := ⟨by decide +kernel⟩
private def cell4_171095 : PLift (MeshTree.run (pass 4) 12 171095 173438 = true) := ⟨by decide +kernel⟩
private def cell4_173439 : PLift (MeshTree.run (pass 4) 13 173439 178125 = true) := ⟨by decide +kernel⟩
private def cell4_178126 : PLift (MeshTree.run (pass 4) 14 178126 187500 = true) := ⟨by decide +kernel⟩
private def cell4_187501 : PLift (MeshTree.run (pass 4) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell4_225001 : PLift (MeshTree.run (pass 4) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell4_300001 : PLift (MeshTree.run (pass 4) 16 300001 337500 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell4_337501 : PLift (MeshTree.run (pass 4) 14 337501 346875 = true) := ⟨by decide +kernel⟩
private def cell4_346876 : PLift (MeshTree.run (pass 4) 13 346876 351563 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_))
  all_goals decide +kernel⟩
private def cell4_351564 : PLift (MeshTree.run (pass 4) 13 351564 356250 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell4_356251 : PLift (MeshTree.run (pass 4) 15 356251 375000 = true) := ⟨by decide +kernel⟩
private def cell4_375001 : PLift (MeshTree.run (pass 4) 17 375001 450000 = true) := ⟨by decide +kernel⟩
private def cell4_450001 : PLift (MeshTree.run (pass 4) 17 450001 525000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_))
  all_goals decide +kernel⟩
private def cell4_525001 : PLift (MeshTree.run (pass 4) 13 525001 529688 = true) := ⟨by decide +kernel⟩
private def cell4_529689 : PLift (MeshTree.run (pass 4) 13 529689 534375 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_))
  all_goals decide +kernel⟩
private def cell4_534376 : PLift (MeshTree.run (pass 4) 14 534376 543750 = true) := ⟨by decide +kernel⟩
private def cell4_543751 : PLift (MeshTree.run (pass 4) 15 543751 562500 = true) := ⟨by decide +kernel⟩
private def cell4_562501 : PLift (MeshTree.run (pass 4) 16 562501 600000 = true) := ⟨by decide +kernel⟩
private theorem row4 : run 4 = true :=
  (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell4_0.down
    (MeshTree.combineRun (by decide) cell4_75001.down
    (MeshTree.combineRun (by decide) cell4_112501.down
    (MeshTree.combineRun (by decide) cell4_131251.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell4_140626.down
    cell4_142970.down)
    cell4_145314.down)))))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell4_150001.down
    (MeshTree.combineRun (by decide) cell4_159376.down
    cell4_164064.down))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell4_168751.down
    cell4_169337.down)
    cell4_169923.down)
    cell4_171095.down)
    cell4_173439.down)
    cell4_178126.down))
    cell4_187501.down)
    cell4_225001.down))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell4_300001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell4_337501.down
    (MeshTree.combineRun (by decide) cell4_346876.down
    cell4_351564.down))
    cell4_356251.down))
    cell4_375001.down)
    (MeshTree.combineRun (by decide) cell4_450001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell4_525001.down
    cell4_529689.down)
    cell4_534376.down)
    cell4_543751.down)
    cell4_562501.down))))
private def cell5_0 : PLift (MeshTree.run (pass 5) 16 0 37500 = true) := ⟨by decide +kernel⟩
private def cell5_37501 : PLift (MeshTree.run (pass 5) 15 37501 56250 = true) := ⟨by decide +kernel⟩
private def cell5_56251 : PLift (MeshTree.run (pass 5) 14 56251 65625 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell5_65626 : PLift (MeshTree.run (pass 5) 12 65626 67969 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell5_67970 : PLift (MeshTree.run (pass 5) 12 67970 70313 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell5_70314 : PLift (MeshTree.run (pass 5) 13 70314 75000 = true) := ⟨by decide +kernel⟩
private def cell5_75001 : PLift (MeshTree.run (pass 5) 17 75001 150000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell5_150001 : PLift (MeshTree.run (pass 5) 15 150001 168750 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell5_168751 : PLift (MeshTree.run (pass 5) 13 168751 173438 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell5_173439 : PLift (MeshTree.run (pass 5) 13 173439 178125 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell5_178126 : PLift (MeshTree.run (pass 5) 14 178126 187500 = true) := ⟨by decide +kernel⟩
private def cell5_187501 : PLift (MeshTree.run (pass 5) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell5_225001 : PLift (MeshTree.run (pass 5) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell5_300001 : PLift (MeshTree.run (pass 5) 16 300001 337500 = true) := ⟨by decide +kernel⟩
private def cell5_337501 : PLift (MeshTree.run (pass 5) 14 337501 346875 = true) := ⟨by decide +kernel⟩
private def cell5_346876 : PLift (MeshTree.run (pass 5) 13 346876 351563 = true) := ⟨by decide +kernel⟩
private def cell5_351564 : PLift (MeshTree.run (pass 5) 13 351564 356250 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell5_356251 : PLift (MeshTree.run (pass 5) 15 356251 375000 = true) := ⟨by decide +kernel⟩
private def cell5_375001 : PLift (MeshTree.run (pass 5) 17 375001 450000 = true) := ⟨by decide +kernel⟩
private def cell5_450001 : PLift (MeshTree.run (pass 5) 18 450001 600000 = true) := ⟨by decide +kernel⟩
private theorem row5 : run 5 = true :=
  (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell5_0.down
    (MeshTree.combineRun (by decide) cell5_37501.down
    (MeshTree.combineRun (by decide) cell5_56251.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell5_65626.down
    cell5_67970.down)
    cell5_70314.down))))
    cell5_75001.down)
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell5_150001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell5_168751.down
    cell5_173439.down)
    cell5_178126.down))
    cell5_187501.down)
    cell5_225001.down))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell5_300001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell5_337501.down
    (MeshTree.combineRun (by decide) cell5_346876.down
    cell5_351564.down))
    cell5_356251.down))
    cell5_375001.down)
    cell5_450001.down))

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem computed : ∀ i : Fin 6, run i = true := by
  intro i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
    revert i
    decide +kernel
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5

end FourOnesAnalytic.Series.Grid
end

section
namespace FourOnesAnalytic.Series
open Finset

theorem entF_close (r : Window) (ht : r.total ≤ 9/10) {x y : ℚ}
    (hx : 0 ≤ x) (hx' : x ≤ 3) (hy : 0 ≤ y) (hy' : y ≤ 3)
    (hd : |x-y| ≤ 1/131072) : |entF r x - entF r y| ≤ 0.0012 := by
  have h₀ := entH_close (by rw [abs_le];constructor <;> linarith : |x| ≤ 4)
    (by rw [abs_le];constructor <;> linarith : |y| ≤ 4) hd
  have h₁ := entH_close
    (by rw [abs_le];constructor <;> linarith [total_lo r] : |r.total-x| ≤ 4)
    (by rw [abs_le];constructor <;> linarith [total_lo r] : |r.total-y| ≤ 4)
    (by rw [sub_sub_sub_cancel_left,abs_sub_comm];exact hd)
  have hmain : |entE r.total x - entE r.total y| ≤ 36/131072 := by
    unfold entE
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₀).1,(abs_le.mp h₀).2,(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have hj (j : ℕ) (h : j ∈ range (r.J+1)) :
      |ax r x j - ax r y j| ≤ 36/131072 := by
    have hj := Nat.le_of_lt_succ (mem_range.mp h)
    have hj' : (j:ℚ) ≤ r.J := by exact_mod_cast hj
    have hw := r.widths j hj
    have hj₀ := Nat.cast_nonneg (α:=ℚ) j
    have hclose (u : ℚ) (hu : 0 ≤ u) (hu' : u ≤ 3) :
        |entH (x-u) - entH (y-u)| ≤ 18/131072 := by
      apply entH_close
      · rw [abs_le];constructor <;> linarith
      · rw [abs_le];constructor <;> linarith
      · rw [sub_sub_sub_cancel_right];exact hd
    have ha := hclose (r.t-j-r.w j) (by linarith [r.last]) (by linarith [r.top])
    have hb := hclose (r.t-j) (by linarith [r.last]) (by linarith [r.top])
    unfold ax entE
    rw [show x-(r.t-j-r.w j)-r.w j=x-(r.t-j) by ring,
      show y-(r.t-j-r.w j)-r.w j=y-(r.t-j) by ring,abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  have he := (abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul (range (r.J+1)) (fun j => |ax r x j - ax r y j|) (36/131072:ℝ) hj)
  rw [card_range,nsmul_eq_mul] at he
  have hr : ((r.J+1:ℕ):ℝ) ≤ 3 := by exact_mod_cast (by have := r.rows;omega : r.J+1 ≤ 3)
  unfold entF
  rw [add_sub_add_comm,← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  change |entE r.total x - entE r.total y| + |∑ j ∈ range (r.J+1), (ax r x j - ax r y j)| ≤ _
  linarith

theorem entF_step (i : Fin 6) (m : ℕ) (hm : m < 600000) :
    |entF (template i) (((m+1:ℕ):ℚ)/200000) - entF (template i) ((m:ℚ)/200000)| ≤
      0.0012 := by
  have hu : (m:ℚ)+1 ≤ 600000 := by exact_mod_cast hm
  refine entF_close _ (table_ranges i).1 (by positivity) ?_ (by positivity) ?_ ?_
  all_goals push_cast
  · linarith
  · linarith
  · rw [abs_le];constructor <;> linarith

end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series
open Real Finset
noncomputable section

theorem nat_upper {V : ℚ} {s n : ℕ} (_h : s ≤ n)
    (hp : ∏ i ∈ range s, |V-i| ≤ ∏ i ∈ range s, ((n-i:ℕ):ℚ)) :
    |fallingBinom V s| ≤ (n.choose s:ℚ) := by
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [fallingBinom,abs_div,abs_of_pos hf,abs_prod,div_le_iff₀ hf,mul_comm,← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  exact hp

theorem top_bound {V : ℚ} {s n : ℕ} (hs : (s:ℚ) ≤ V) (hn : V ≤ n) :
    |fallingBinom V s| ≤ (n.choose s:ℚ) := by
  have he : s ≤ n := by exact_mod_cast hs.trans hn
  apply nat_upper he
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro i hi
  have hi' : i ≤ s := (mem_range.mp hi).le
  have hi'' : (i:ℚ) ≤ s := by exact_mod_cast hi'
  rw [Nat.cast_sub (hi'.trans he),abs_le]
  constructor <;> linarith

theorem neg_bound {V : ℚ} {s m : ℕ} (hv : V ≤ 0) (hm : -V ≤ m) :
    |fallingBinom V s| ≤ ((m+s).choose s:ℚ) := by
  apply nat_upper (by omega : s ≤ m+s)
  rw [← prod_range_reflect (fun i => (((m+s)-i:ℕ):ℚ))]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro i hi
  have he := mem_range.mp hi
  rw [show m+s-(s-1-i) = m+(i+1) by omega,abs_le]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) i]

theorem interior_bound {V : ℚ} {s m : ℕ} (h : m ≤ s) (h₁ : V ≤ m) (h₂ : (m:ℚ) < V+1) :
    |fallingBinom V s| ≤ (s.choose m:ℚ)⁻¹ := by
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc : (0:ℚ) < s.choose m := by exact_mod_cast Nat.pos_of_ne_zero (Nat.choose_ne_zero h)
  have ht : ∏ i ∈ range m, |V-i| ≤ (m.factorial:ℚ) := by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,
      ← prod_range_reflect (fun i => ((i+1:ℕ):ℚ))]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i hi
    have hi' := mem_range.mp hi
    have hlt : (i:ℚ)+1 ≤ m := by exact_mod_cast hi'
    rw [show m-1-i+1=m-i by omega,Nat.cast_sub hi'.le,abs_le]
    constructor <;> linarith
  have ht' : ∏ i ∈ range (s-m), |V-(m+i:ℕ)| ≤ ((s-m).factorial:ℚ) := by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    rw [abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) i]
  rw [fallingBinom,abs_div,abs_of_pos hf,abs_prod,div_le_iff₀ hf,← div_eq_inv_mul,le_div_iff₀ hc]
  have he : ∏ i ∈ range s, |V-i| ≤ (m.factorial:ℚ)*(s-m).factorial := by
    conv_lhs => rw [← Nat.add_sub_of_le h,prod_range_add]
    exact mul_le_mul ht ht' (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_right he hc.le).trans
  rw [mul_comm,← mul_assoc]
  exact le_of_eq (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h)

theorem entH_neg (x : ℚ) : entH (-x) = -entH x := by simp [entH]
theorem entE_neg (x y : ℚ) : entE (-x) y = entE (x+y) y := by
  rw [entE,entE,entH_neg,add_sub_cancel_right,show -x-y=-(x+y) by ring,entH_neg]
  ring
theorem entE_swap (x y : ℚ) : entE x y = -entE y x := by
  rw [entE,entE,← neg_sub y x,entH_neg]
  ring

theorem log_nat_upper {V : ℚ} {s n : ℕ} (h : s ≤ n)
    (hv : |fallingBinom V s| ≤ (n.choose s:ℚ)) :
    LogLE (fallingBinom V s) (entE n s + logb 2 ((s:ℝ)+1)) := by
  intro hn
  have hm := Rat.cast_mono (K:=ℝ) hv
  push_cast at hm
  have hn' : (fallingBinom V s:ℝ) ≠ 0 := by exact_mod_cast hn
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (abs_pos.mpr hn') hm
  have h₀ : 0 ≤ logb 2 ((s:ℝ)+1) := by
    simpa using logb_le_logb_of_le (by norm_num : (1:ℝ)<2) zero_lt_one
      (by linarith [Nat.cast_nonneg (α:=ℝ) s] : (1:ℝ) ≤ (s:ℝ)+1)
  exact (hl.trans (choose_entropy h).1).trans (le_add_of_nonneg_right h₀)

theorem rounded : Rounded := by
  intro V s
  by_cases h : V ≤ 0
  · let m := ⌈-V⌉₊
    have hm : -V ≤ (m:ℚ) := Nat.le_ceil _
    have hm' : (m:ℚ) < -V+1 := Nat.ceil_lt_add_one (by linarith)
    refine ⟨-(m:ℚ),by rw [abs_le];constructor <;> linarith,?_⟩
    rw [entE_neg,← Nat.cast_add]
    exact log_nat_upper (by omega) (neg_bound h hm)
  let m := ⌈V⌉₊
  have hm : V ≤ (m:ℚ) := Nat.le_ceil _
  have hm' : (m:ℚ) < V+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨(m:ℚ),by rw [abs_le];constructor <;> linarith,?_⟩
  by_cases h' : (s:ℚ) ≤ V
  · exact log_nat_upper (by exact_mod_cast h'.trans hm) (top_bound h' hm)
  have he : m ≤ s := Nat.ceil_le.mpr (by linarith)
  intro hv
  have hc := Rat.cast_mono (K:=ℝ) (interior_bound he hm hm')
  push_cast at hc
  have hn : (fallingBinom V s:ℝ) ≠ 0 := by exact_mod_cast hv
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (abs_pos.mpr hn) hc
  rw [logb_inv] at hl
  rw [entE_swap]
  linarith [(choose_entropy he).2]

theorem factor : FactorInput := factor_of_rounded rounded

theorem size_of_mesh (mesh : MeshInput) : SizeInput := size_of_factor factor mesh

end
end FourOnesAnalytic.Series
end

section
namespace FourOnesAnalytic.Series.Grid

theorem grid_mono {m n : ℕ} (h : m ≤ n) : grid m ≤ grid n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem level_mono (i : Fin 6) {m b : ℕ} (h : m ≤ b) (β : ℚ) :
    level i (grid b) β ≤ level i (grid m) β := by
  have hn : 0 ≤ minA i := by unfold minA; split_ifs <;> norm_num
  exact add_le_add_left_or_right (mul_le_mul_of_nonneg_left (grid_mono h) hn)
where
  add_le_add_left_or_right {a b c d : ℚ} (h : a ≤ b) : c-b+d ≤ c-a+d :=
    add_le_add_left (sub_le_sub_left h c) d

theorem mesh : MeshInput := by
  intro i m hm
  obtain ⟨a,x,b,_,ham,hmb,hb,hax,hxb,hp⟩ :=
    MeshTree.run_sound (pass:=pass i) (fuel:=20) (hi:=600000) (lo:=0)
      (computed i) m (Nat.zero_le _) hm
  have close := MeshTree.chain (fun n => entF (template i) (grid n))
    (by norm_num : (0:ℝ) ≤ 0.0012) ham hmb hax hxb
    (fun j _ hj => entF_step i j (by omega))
  simp only [pass,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hp
  obtain ⟨⟨hok,hl⟩,hr⟩ := hp
  have bound {β : ℚ}
      (hu : fCap (template i) (grid x) + ((b-a:ℕ):ℚ)*0.0012 ≤ level i (grid b) β) :
      entF (template i) (grid m) ≤ (level i (grid m) β:ℝ) := by
    have htop := Rat.cast_mono (K:=ℝ) (hu.trans (level_mono i hmb β))
    push_cast at htop
    have he := (abs_le.mp close).2
    have he' := f_bound hok
    linarith only [htop,he,he']
  constructor
  · intro j hj ht
    exact bound (hl j (by omega) ((grid_mono ham).trans ht))
  · intro ht
    exact bound (hr ((grid_mono ham).trans ht))

end FourOnesAnalytic.Series.Grid

theorem FourOnesAnalytic.sizeInput : FourOnesAnalytic.SizeInput :=
  FourOnesAnalytic.Series.size_of_mesh FourOnesAnalytic.Series.Grid.mesh
end

section
namespace FourOnesAnalytic.Elem

open Finset ArithmeticFunction Chebyshev

def largePrimes (N : ℚ) : Finset ℕ :=
  (Ioc 0 ⌊3/2*N⌋₊).filter fun p => p.Prime ∧ N/200 < p

theorem theta_cast (x : ℚ) (hx : 0 ≤ x) :
    theta x = ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p := by
  rw [theta,real_floor x hx]

theorem prime_sum {N : ℚ} (hn : 0 < N) :
    (∑ p ∈ largePrimes N, Real.log p) =
    theta (3/2*(N:ℝ)) - theta ((N:ℝ)/200) := by
  have hpos : 0 ≤ N/200 := by positivity
  have hpos' : 0 ≤ 3/2*N := by positivity
  have h₁ := theta_cast _ hpos
  have h₂ := theta_cast _ hpos'
  push_cast at h₁ h₂
  rw [h₁,h₂,eq_sub_iff_add_eq]
  let A := (Ioc 0 ⌊3/2*N⌋₊).filter Nat.Prime
  let B := (Ioc 0 ⌊N/200⌋₊).filter Nat.Prime
  have hs : B ⊆ A := by
    apply filter_subset_filter
    exact Ioc_subset_Ioc_right (Nat.floor_mono (by linarith))
  have he : largePrimes N = A \ B := by
    ext p
    simp only [largePrimes,A,B,mem_filter,mem_Ioc,mem_sdiff,Nat.le_floor_iff hpos]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,fun h' => (not_lt_of_ge h'.1.2) h.2.2⟩,
      fun h => ⟨h.1.1,h.1.2,lt_of_not_ge (fun h' => h.2 ⟨⟨h.1.1.1,h'⟩,h.1.2⟩)⟩⟩
  rw [he]
  exact sum_sdiff hs

theorem T_upper (l : List (ℚ × ℚ)) {N : ℚ} (hn : 0 < N) (hl : bounded l)
    (hb : balance l = 0) (hs : loss l ≤ 25) :
    T l N ≤ (∑ p ∈ largePrimes N, (W l (p/N):ℝ)*Real.log p) +
      25*(psi (3/2*(N:ℝ)) - theta (3/2*(N:ℝ)) + theta ((N:ℝ)/200)) := by
  let I := Ioc 0 ⌊3/2*N⌋₊
  have sub : largePrimes N ⊆ I := filter_subset _ _
  have hel (p : ℕ) (hp : p ∈ largePrimes N) : Λ p = Real.log p :=
    vonMangoldt_apply_prime (mem_filter.mp hp).2.1
  have hψ : psi (3/2*(N:ℝ)) = ∑ q ∈ I, Λ q := by
    unfold psi I
    rw [← real_floor (3/2*N) (by positivity)]
    push_cast
    rfl
  have hsum : (∑ q ∈ I \ largePrimes N, Λ q) =
      psi (3/2*(N:ℝ)) - theta (3/2*(N:ℝ)) + theta ((N:ℝ)/200) := by
    have h := sum_sdiff (f:=fun q => Λ q) sub
    rw [sum_congr rfl hel, prime_sum hn, ← hψ] at h
    linarith
  have hsmall : (∑ q ∈ I \ largePrimes N, (W l (q/N):ℝ)*Λ q) ≤
      25*(∑ q ∈ I \ largePrimes N, Λ q) := by
    rw [mul_sum]
    apply sum_le_sum
    intro q _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast W_le hb hs (q/N)) vonMangoldt_nonneg
  rw [hsum] at hsmall
  rw [T_sum l hn hl, ← sum_sdiff sub, add_comm]
  refine add_le_add ?_ hsmall
  apply sum_le_sum
  intro p hp
  rw [hel p hp]

theorem log_sqrt_gain {x : ℝ} (hx : 10^17 ≤ x) :
    Real.log x ≤ Real.sqrt x / 100000 := by
  have hp : 0 < x := by linarith
  have hs : 10^8 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) hp.le).mpr
    linarith
  have hr : 0 < Real.sqrt x := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 10^8 by positivity)
  rw [Real.log_div hr.ne' (by norm_num),Real.log_sqrt hp.le,Real.log_pow] at h
  norm_num at h
  linarith [Real.log_le_self (show (0:ℝ) ≤ 10 by norm_num)]

private theorem upper_error {N : ℝ} (hn : 10^17 ≤ N) :
    53*(Real.log (3/2*N)+1) +
      25*(psi (3/2*N) - theta (3/2*N) + theta (N/200)) ≤ 0.177*N := by
  have hX : 10^17 ≤ 3/2*N := by linarith
  have hp : 1 ≤ 3/2*N := by linarith
  have hs := log_sqrt_gain hX
  have h₁ := (abs_le.mp (abs_psi_sub_theta_le_sqrt_mul_log hp)).2
  have h₂ := theta_le_log4_mul_x (show 0 ≤ N/200 by linarith)
  have hl : Real.log 4 ≤ 1.388 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hd := mul_le_mul_of_nonneg_right hl (show 0 ≤ N/200 by linarith)
  have he := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (3/2*N))
  rw [← mul_div_assoc, ← sq, Real.sq_sqrt (by linarith : 0 ≤ 3/2*N)] at he
  have hsmall : Real.sqrt (3/2*N) ≤ 3/2*N := by
    nlinarith only [hp,Real.sq_sqrt (show 0 ≤ 3/2*N by linarith),sq_nonneg (Real.sqrt (3/2*N)-1)]
  linarith only [hn,h₁,h₂,hs,hsmall,he,hd]

theorem prime_lower (l : List (ℚ × ℚ)) (N : ℚ) (hn : 10^17 ≤ N)
    (hl : bounded l) (hb : balance l = 0) (hm : 0.427 ≤ mass l)
    (hs : norm l ≤ 53) (ht : loss l ≤ 25) :
    0.25*(N:ℝ) ≤ ∑ p ∈ largePrimes N, (W l (p/N):ℝ)*Real.log p := by
  have h₁ := T_bound l hn hl hb hm hs
  have h₂ := T_upper l (show 0 < N by linarith) hl hb ht
  have h₃ := upper_error (show 10^17 ≤ (N:ℝ) by exact_mod_cast hn)
  linarith only [h₁,h₂,h₃]

end FourOnesAnalytic.Elem
end

section
namespace FourOnesAnalytic.Elementary
open Elem Finset

theorem worst_bound (v : List (ℚ × ℚ)) (hv : bounded v)
    {l x h : ℚ} (hl : 0 < l) (hx : l ≤ x) (hh : x ≤ h) : W v x ≤ worst l h v := by
  induction v with
  | nil => simp [W,worst]
  | cons y t ih =>
    obtain ⟨d,u⟩ := y
    have hd := (hv (d,u) List.mem_cons_self).1
    change 1/201 ≤ d at hd
    have hn : 0 ≤ d := by linarith
    have ht := ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    simp only [W,worst,List.map_cons,List.sum_cons] at ht ⊢
    refine add_le_add ?_ ht
    split
    · rename_i hu
      exact mul_le_mul_of_nonneg_left (Int.cast_mono (Int.floor_mono
        (div_le_div_of_nonneg_left hn hl hx))) hu
    · rename_i hu
      exact mul_le_mul_of_nonpos_left (Int.cast_mono (Int.floor_mono
        (div_le_div_of_nonneg_left hn (hl.trans_le hx) hh))) (not_le.mp hu).le

def ExceptionAt (t : List ℚ) (x : ℚ) :=
  ∃ a ∈ t, 1/200 ≤ a ∧ a ≤ 3/2 ∧ |x-a| ≤ 1/10000000000

theorem cover {x : ℚ} (hu : x ≤ upper) (l : ℚ) (t : List ℚ)
    (h : check l t = true) (hl : lower ≤ l) (hx : l ≤ x) :
    W values x ≤ (model.robustExponent x:ℚ) ∨ ExceptionAt (l::t) x := by
  induction t generalizing l with
  | nil =>
    simp only [check,decide_eq_true_eq] at h
    subst l
    rw [le_antisymm hu hx]
    exact Or.inr ⟨upper,by simp,by norm_num [upper],by norm_num [upper],by norm_num⟩
  | cons b t ih =>
    rw [check] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hb,hu'⟩,hc⟩,ht⟩ := h
    by_cases hg : b ≤ x
    · rcases ih b ht (hl.trans hb) hg with hw|⟨a,ha,he⟩
      · exact Or.inl hw
      · exact Or.inr ⟨a,List.mem_cons_of_mem _ ha,he⟩
    by_cases ha : l+trim ≤ x
    · by_cases hd : x ≤ b-trim
      · have hpos : 0 < l+trim := by unfold lower at hl;unfold trim;linarith
        have hw := worst_bound values numbers_kernel.1 hpos ha hd
        have hi := model.intervalExponent_le hpos ha hd
        unfold accept at hc
        exact Or.inl (hw.trans ((of_decide_eq_true hc).trans (by exact_mod_cast hi)))
      · right
        refine ⟨b,by simp,hl.trans hb,hu',?_⟩
        unfold trim at hd
        rw [abs_le]
        constructor <;> linarith
    · right
      refine ⟨l,by simp,hl,hb.trans hu',?_⟩
      unfold trim at ha
      rw [abs_le]
      constructor <;> linarith

theorem active {p : ℕ} {N : ℚ} (hn : 10^17 ≤ N) (hp : p ∈ largePrimes N) :
    p.Prime ∧ Odd p ∧ lower ≤ (p:ℚ)/N ∧ (p:ℚ)/N ≤ upper := by
  obtain ⟨hm,hq,hb⟩ := mem_filter.mp hp
  have ht := (mem_Ioc.mp hm).2
  have hu : (p:ℚ) ≤ 3/2*N := (Nat.cast_le.mpr ht).trans
    (Nat.floor_le (by linarith : (0:ℚ) ≤ 3/2*N))
  have hn' : 0 < N := by linarith
  have hp' : 2 < (p:ℚ) := by linarith
  have h2 : 2 < p := by exact_mod_cast hp'
  exact ⟨hq,hq.odd_of_ne_two (by omega),
    (le_div_iff₀ hn').mpr (by unfold lower;linarith),(div_le_iff₀ hn').mpr hu⟩

def power (N : ℚ) (p : ℕ) : ℕ := model.robustExponent (p/N)

theorem payable (N : ℚ) (hn : 10^17 ≤ N) (p : ℕ) (hp : p ∈ largePrimes N) :
    W values (p/N) ≤ (power N p:ℚ) ∨ ExceptionAt pointsAll (p/N) :=
  cover (active hn hp).2.2.2 _ _ checked.1 le_rfl (active hn hp).2.2.1

theorem common (N : ℚ) (hn : 8000000 ≤ N) (h : 10^17 ≤ N) :
    let z := ∏ p ∈ largePrimes N, p^(power N p)
    Odd z ∧ (lastWindow N hn).CommonDivisor z := by
  apply Window.prime_product
  intro p hp
  obtain ⟨hq,ho,_,_⟩ := active h hp
  refine ⟨hq,ho,?_⟩
  have he : (lastWindow N hn).N * (p/N:ℚ) = p :=
    mul_div_cancel₀ _ (by linarith : N ≠ 0)
  exact Window.robust_exponent (r:=lastWindow N hn) h he ho

end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary

open Elem Finset

def ShortInput : Prop :=
  ∀ (N a : ℚ) (_hn : 10^17 ≤ N) (_ha : 1/200 ≤ a) (_hb : a ≤ 3/2) (S : Finset ℕ),
    (∀ p ∈ S, p.Prime ∧ |(p:ℚ)/N - a| ≤ 1/10000000000) →
    (∑ p ∈ S, Real.log p) ≤ 0.00000005*(N:ℝ)

private theorem trim_loss (hshort : ShortInput) (N : ℚ) (hn : 10^17 ≤ N) (e : ℕ → ℕ)
    (L : List ℚ) (S : Finset ℕ) (hs : S ⊆ largePrimes N)
    (h : ∀ p ∈ S, W values (p/N) ≤ (e p : ℚ) ∨
      ∃ a ∈ L, 1/200 ≤ a ∧ a ≤ 3/2 ∧ |(p:ℚ)/N - a| ≤ 1/10000000000) :
    (∑ p ∈ S, (W values (p/N):ℝ)*Real.log p) ≤
      (∑ p ∈ S, (e p:ℝ)*Real.log p) + L.length * 25 * (0.00000005*(N:ℝ)) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show (0:ℚ) < N by linarith)
  induction L generalizing S with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    apply sum_le_sum
    intro p hq
    have hw : W values (p/N) ≤ (e p : ℚ) := by simpa using h p hq
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (Real.log_natCast_nonneg p)
  | cons a L ih =>
    let A := S.filter fun p : ℕ => 1/200 ≤ a ∧ a ≤ 3/2 ∧ |(p:ℚ)/N - a| ≤ 1/10000000000
    have ha : A ⊆ S := filter_subset _ _
    have h₀ : (∑ p ∈ A, Real.log p) ≤ 0.00000005*(N:ℝ) := by
      by_cases he : A.Nonempty
      · obtain ⟨q,hq⟩ := he
        obtain ⟨h₁,h₂,_⟩ := (mem_filter.mp hq).2
        apply hshort N a hn h₁ h₂
        intro p hq
        exact ⟨(mem_filter.mp (hs (ha hq))).2.1,(mem_filter.mp hq).2.2.2⟩
      · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
        positivity
    have hA : (∑ p ∈ A, (W values (p/N):ℝ)*Real.log p) ≤
        (∑ p ∈ A, (e p:ℝ)*Real.log p) + 25 * (0.00000005*(N:ℝ)) := by
      apply le_trans _ (le_add_of_nonneg_left
        (sum_nonneg (fun p _ => mul_nonneg (Nat.cast_nonneg (e p)) (Real.log_natCast_nonneg p))))
      apply le_trans _ (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 25))
      rw [mul_sum]
      apply sum_le_sum
      intro p _
      have hw := W_le numbers_kernel.2.1 numbers_kernel.2.2.2.1 ((p:ℚ)/N)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (Real.log_natCast_nonneg p)
    have hr : ∀ p ∈ S \ A, W values (p/N) ≤ (e p : ℚ) ∨
        ∃ a ∈ L, 1/200 ≤ a ∧ a ≤ 3/2 ∧ |(p:ℚ)/N - a| ≤ 1/10000000000 := by
      intro p hq
      obtain ⟨hS,hA'⟩ := mem_sdiff.mp hq
      rcases h p hS with he | ⟨b,hb,hh⟩
      · exact Or.inl he
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (hA' (mem_filter.mpr ⟨hS,hh⟩)).elim
      · exact Or.inr ⟨b,hb,hh⟩
    have hB := ih (S \ A) (fun p hq => hs (mem_sdiff.mp hq).1) hr
    rw [← sum_sdiff ha, ← sum_sdiff (f:=fun p => (e p:ℝ)*Real.log p) ha,
      List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [hA,hB]

theorem divisor_log (hshort : ShortInput) (N : ℚ) (hn : 10^17 ≤ N)
    (e : ℕ → ℕ) (L : List ℚ) (hlen : L.length ≤ 6000)
    (h : ∀ p ∈ largePrimes N, W values (p/N) ≤ (e p : ℚ) ∨
      ∃ a ∈ L, 1/200 ≤ a ∧ a ≤ 3/2 ∧ |(p:ℚ)/N - a| ≤ 1/10000000000) :
    0.330*(N:ℝ) ≤ Real.logb 2 ((∏ p ∈ largePrimes N, p^(e p) : ℕ):ℝ) := by
  obtain ⟨hl,hb,hS,hT,_⟩ := numbers_kernel
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show (0:ℚ) < N by linarith)
  have h₁ := prime_lower values N hn hl hb mass_ok_kernel hS hT
  have h₂ := trim_loss hshort N hn e L _ (Finset.Subset.refl _) h
  have h₃ : (L.length:ℝ) ≤ 6000 := by exact_mod_cast hlen
  have h₄ := mul_le_mul_of_nonneg_right h₃ hp.le
  have h₅ := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le hp.le
  have he (p : ℕ) (hq : p ∈ largePrimes N) : (p:ℝ)^e p ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (mem_filter.mp hq).2.1.ne_zero)
  rw [Real.logb,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [Real.log_prod he]
  simp only [Real.log_pow]
  linarith only [h₁,h₂,h₄,h₅,hp]

end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary
open Finset Real

private theorem short_choose {n k : ℕ} (hk : k ≤ n) :
    log (n.choose k) ≤ (n:ℝ) / 1073741824 + 30 * (k:ℝ) := by
  let z := ((2:ℝ)^30)⁻¹
  have hz : 0 < z := by unfold z;positivity
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have he : z^k*(n.choose k:ℝ) ≤ (z+1)^n := by
    rw [add_pow]
    simp only [one_pow,mul_one]
    exact single_le_sum (f:=fun i => z^i*(n.choose i:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hl := log_le_log (by positivity) he
  rw [log_mul (by positivity) hc.ne',log_pow,log_pow] at hl
  have h₂ := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hu : -30 ≤ log z := by
    rw [show z=((2:ℝ)^30)⁻¹ from rfl,log_inv,log_pow]
    norm_num
    linarith
  have hv : log (z+1) ≤ 1/1073741824 := by
    apply (log_le_sub_one_of_pos (by positivity)).trans
    norm_num [z]
  have hlt := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) k)
  have hut := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) n)
  rw [← mul_div_assoc,mul_one] at hut
  rw [mul_neg, mul_comm] at hlt
  rw [← sub_neg_eq_add, le_sub_iff_add_le, add_comm]
  exact (add_le_add_left hlt _).trans (hl.trans hut)

private theorem prime_sum {S : Finset ℕ} {n k : ℕ} (hk : k ≤ n)
    (hs : ∀ p ∈ S, p.Prime ∧ k < p ∧ n-k < p ∧ p ≤ n) :
    (∑ p ∈ S, log p) ≤ (n:ℝ)/1073741824 + 30*(k:ℝ) := by
  have hd : (∏ p ∈ S, p) ∣ n.choose k := by
    apply prod_primes_dvd _ (fun p hp => (hs p hp).1.prime)
    intro p hp
    obtain ⟨h,hk',hu,hp'⟩ := hs p hp
    exact h.dvd_choose hk' hu hp'
  have hl : (∏ p ∈ S, (p:ℝ)) ≤ n.choose k := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.choose_pos hk) hd
  have hp (p : ℕ) (h : p ∈ S) : 0 < (p:ℝ) := by exact_mod_cast (hs p h).1.pos
  rw [← Real.log_prod (f:=fun p : ℕ => (p:ℝ)) (fun p h => (hp p h).ne')]
  exact (Real.log_le_log (prod_pos hp) hl).trans (short_choose hk)

theorem short_sharp (N a : ℚ) (hn : 10^17 ≤ N) (ha : 1/200 ≤ a) (hb : a ≤ 3/2)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ |(p:ℚ)/N - a| ≤ 1/10000000000) :
    (∑ p ∈ S, Real.log p) ≤ 0.00000001*(N:ℝ) := by
  let n := ⌊(a+1/10000000000)*N⌋₊
  let k := ⌈(2/10000000000)*N⌉₊ + 1
  have hN : 0 < N := by linarith
  have hap : 0 < a := by linarith
  have hu : (n:ℚ) ≤ (a+1/10000000000)*N := Nat.floor_le (by positivity)
  have hl : (a+1/10000000000)*N < (n:ℚ)+1 := Nat.lt_floor_add_one _
  have hv : (2/10000000000)*N + 1 ≤ (k:ℚ) := by
    rw [show (k:ℚ) = (⌈(2/10000000000)*N⌉₊:ℚ)+1 by simp [k]]
    exact add_le_add_left (Nat.le_ceil _) 1
  have hw : (k:ℚ) < (2/10000000000)*N + 2 := by
    unfold k
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (2/10000000000)*N)]
  have ha' := mul_le_mul_of_nonneg_right ha hN.le
  have hb' := mul_le_mul_of_nonneg_right hb hN.le
  have hk : k ≤ n := by
    exact_mod_cast (show (k:ℚ) ≤ n by linarith only [hw,hl,ha',hn])
  have hm : ∀ p ∈ S, p.Prime ∧ k < p ∧ n-k < p ∧ p ≤ n := by
    intro p hp
    obtain ⟨hpr,h⟩ := hs p hp
    have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp h).1 hN.le
    have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp h).2 hN.le
    rw [sub_mul,div_mul_cancel₀ _ hN.ne'] at h₁ h₂
    refine ⟨hpr,?_,?_,?_⟩
    · exact_mod_cast (show (k:ℚ) < p by linarith only [h₁,hw,ha',hn])
    · apply (Nat.cast_lt (α:=ℚ)).mp
      rw [Nat.cast_sub hk]
      linarith only [hu,hv,h₁]
    · exact Nat.le_floor (by linarith only [h₂])
  apply (prime_sum hk hm).trans
  have hq : (n:ℚ)/1073741824 + 30*(k:ℚ) ≤ 0.00000001*N := by
    linarith only [hu,hw,hb',hn]
  have hr := Rat.cast_mono (K:=ℝ) hq
  push_cast at hr
  exact hr

theorem short (N a : ℚ) (hn : 10^17 ≤ N) (ha : 1/200 ≤ a) (hb : a ≤ 3/2)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ |(p:ℚ)/N - a| ≤ 1/10000000000) :
    (∑ p ∈ S, Real.log p) ≤ 0.00000005*(N:ℝ) := by
  apply (short_sharp N a hn ha hb S hs).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (Rat.cast_nonneg.mpr (by linarith))

end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary
open Series Series.Grid

def sample : Window := lastWindow 8000000 le_rfl

def target (y β : ℚ) : ℚ := 0.320 - 16*y + 14*β

def rowPass (a x b : ℕ) : Bool :=
  let r := sample
  let u := fCap r (grid x) + ((b-a:ℕ):ℚ)*0.0012
  ok r (grid x) && ((List.range (r.J+1)).all fun j =>
    decide (grid a ≤ r.t-j-r.w j → u ≤ target (grid b) (r.t-j))) &&
    decide (grid a ≤ r.total → u ≤ target (grid b) (r.t-1.924))

def rowRun : Bool := MeshTree.run rowPass 20 0 600000

end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary
set_option maxHeartbeats 120000000
set_option maxRecDepth 32000

private def cell6_0 : PLift (MeshTree.run rowPass 17 0 75000 = true) := ⟨by decide +kernel⟩
private def cell6_75001 : PLift (MeshTree.run rowPass 16 75001 112500 = true) := ⟨by decide +kernel⟩
private def cell6_112501 : PLift (MeshTree.run rowPass 15 112501 131250 = true) := ⟨by decide +kernel⟩
private def cell6_131251 : PLift (MeshTree.run rowPass 14 131251 140625 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell6_140626 : PLift (MeshTree.run rowPass 13 140626 145313 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_))
  all_goals decide +kernel⟩
private def cell6_145314 : PLift (MeshTree.run rowPass 13 145314 150000 = true) := ⟨by decide +kernel⟩
private def cell6_150001 : PLift (MeshTree.run rowPass 14 150001 159375 = true) := ⟨by decide +kernel⟩
private def cell6_159376 : PLift (MeshTree.run rowPass 13 159376 164063 = true) := ⟨by decide +kernel⟩
private def cell6_164064 : PLift (MeshTree.run rowPass 13 164064 168750 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell6_168751 : PLift (MeshTree.run rowPass 15 168751 187500 = true) := ⟨by decide +kernel⟩
private def cell6_187501 : PLift (MeshTree.run rowPass 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell6_225001 : PLift (MeshTree.run rowPass 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell6_300001 : PLift (MeshTree.run rowPass 16 300001 337500 = true) := ⟨by decide +kernel⟩
private def cell6_337501 : PLift (MeshTree.run rowPass 14 337501 346875 = true) := ⟨by decide +kernel⟩
private def cell6_346876 : PLift (MeshTree.run rowPass 14 346876 356250 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)) ?_)
  all_goals decide +kernel⟩
private def cell6_356251 : PLift (MeshTree.run rowPass 15 356251 375000 = true) := ⟨by decide +kernel⟩
private def cell6_375001 : PLift (MeshTree.run rowPass 17 375001 450000 = true) := ⟨by decide +kernel⟩
private def cell6_450001 : PLift (MeshTree.run rowPass 17 450001 525000 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_))
  all_goals decide +kernel⟩
private def cell6_525001 : PLift (MeshTree.run rowPass 14 525001 534375 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ (MeshTree.combineRun (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell6_534376 : PLift (MeshTree.run rowPass 12 534376 536719 = true) := ⟨by
  refine (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell6_536720 : PLift (MeshTree.run rowPass 12 536720 539063 = true) := ⟨by decide +kernel⟩
private def cell6_539064 : PLift (MeshTree.run rowPass 13 539064 543750 = true) := ⟨by decide +kernel⟩
private def cell6_543751 : PLift (MeshTree.run rowPass 15 543751 562500 = true) := ⟨by decide +kernel⟩
private def cell6_562501 : PLift (MeshTree.run rowPass 16 562501 600000 = true) := ⟨by decide +kernel⟩
theorem rowComputed : rowRun = true :=
  (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell6_0.down
    (MeshTree.combineRun (by decide) cell6_75001.down
    (MeshTree.combineRun (by decide) cell6_112501.down
    (MeshTree.combineRun (by decide) cell6_131251.down
    (MeshTree.combineRun (by decide) cell6_140626.down
    cell6_145314.down)))))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell6_150001.down
    (MeshTree.combineRun (by decide) cell6_159376.down
    cell6_164064.down))
    cell6_168751.down)
    cell6_187501.down)
    cell6_225001.down))
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell6_300001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell6_337501.down
    cell6_346876.down)
    cell6_356251.down))
    cell6_375001.down)
    (MeshTree.combineRun (by decide) cell6_450001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell6_525001.down
    (MeshTree.combineRun (by decide) (MeshTree.combineRun (by decide) cell6_534376.down
    cell6_536720.down)
    cell6_539064.down))
    cell6_543751.down)
    cell6_562501.down))))
end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary
open Series Series.Grid

theorem target_mono {m b : ℕ} (h : m ≤ b) (β : ℚ) :
    target (grid b) β ≤ target (grid m) β := by
  unfold target
  linarith [grid_mono h]

theorem sample_step (m : ℕ) (hm : m < 600000) :
    |entF sample (grid (m+1)) - entF sample (grid m)| ≤ 0.0012 := by
  have hu : (m:ℚ)+1 ≤ 600000 := by exact_mod_cast hm
  have ht : sample.total ≤ 9/10 := by rw [sample,lastTotal];norm_num
  unfold grid
  refine entF_close _ ht (by positivity) ?_ (by positivity) ?_ ?_
  all_goals push_cast
  · linarith
  · linarith
  · rw [abs_le];constructor <;> linarith

theorem rowMesh (N : ℚ) (hn : 8000000 ≤ N) (m : ℕ) (hm : m ≤ 600000) :
    let r := lastWindow N hn
    let y := grid m
    (∀ j ≤ r.J, y ≤ r.t-j-r.w j → entF r y ≤ target y (r.t-j)) ∧
    (y ≤ r.total → entF r y ≤ target y (r.t-1.924)) := by
  obtain ⟨a,x,b,_,ham,hmb,hb,hax,hxb,hp⟩ :=
    MeshTree.run_sound (pass:=rowPass) (fuel:=20) (hi:=600000) (lo:=0)
      rowComputed m (Nat.zero_le _) hm
  have close := MeshTree.chain (fun n => entF sample (grid n))
    (by norm_num : (0:ℝ) ≤ 0.0012) ham hmb hax hxb
    (fun j _ hj => sample_step j (by omega))
  simp only [rowPass,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hp
  obtain ⟨⟨hok,hl⟩,hr⟩ := hp
  have bound {β : ℚ}
      (hu : fCap sample (grid x) + ((b-a:ℕ):ℚ)*0.0012 ≤ target (grid b) β) :
      entF sample (grid m) ≤ (target (grid m) β:ℝ) := by
    have htop := Rat.cast_mono (K:=ℝ) (hu.trans (target_mono hmb β))
    push_cast at htop
    have he := (abs_le.mp close).2
    have he' := f_bound hok
    linarith only [htop,he,he']
  constructor
  · intro j hj ht
    have hj' : j ≤ sample.J := hj
    exact bound (hl j (by omega) ((grid_mono ham).trans ht))
  · intro ht
    exact bound (hr ((grid_mono ham).trans ht))

end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary
open Series Series.Grid Real
noncomputable section

def allowanceAt (r : Window) (y β : ℚ) : ℚ :=
  r.N * (target y β + 0.0017) + ((r.K:ℚ)+3)^2

def threshold (r : Window) (A Ω : ℕ) : ℚ := 2^(A*r.k)*Ω / cost r A

theorem rowMargin (r : Window) {A B : ℕ} (ha : 14 ≤ A)
    (hN : (A:ℚ)*r.N = (B:ℚ)+2) {y β : ℚ} {i e : ℕ}
    (hy : y ≤ β - 1/10) (hi : (i:ℚ) ≤ r.N * (y+1/131072))
    (he : (e:ℚ) ≤ ((B:ℚ)+2)*(r.t-β)+1) :
    allowanceAt r y β + ((A:ℚ)+2)*i + e + (2*r.K+2:ℚ) + 2*((A:ℚ)+3) ≤
      (A:ℚ)*r.k + 0.330*r.N := by
  have hlo : 16 ≤ (A:ℚ)+2 := by exact_mod_cast (by omega : 16 ≤ A+2)
  have hpos : 0 < r.N := by linarith [r.large]
  have hm := r.strict_margin (by positivity : (0:ℚ) ≤ (A:ℚ)+2) hlo (by norm_num)
  have hu := (r.retained_weight (by omega : 0<A) hN).1
  have h₁ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (A:ℚ)+2)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hlo)) hpos.le
  rw [← hN] at he hu
  unfold allowanceAt target
  linarith only [hm,hu,h₁,h₂,he,hpos]

theorem threshold_bound (r : Window) {A B Ω : ℕ} (ha : 14 ≤ A)
    (hN : (A:ℚ)*r.N = (B:ℚ)+2)
    (ho : 0 < Ω) (hg : 0.330*(r.N:ℝ) ≤ logb 2 Ω)
    {y β : ℚ} {i e : ℕ} {v : ℚ}
    (hy : y ≤ β - 1/10) (hi : (i:ℚ) ≤ r.N * (y + 1/131072))
    (he : (e:ℚ) ≤ ((B:ℚ)+2)*(r.t-β)+1)
    (hest : v ≠ 0 → estimate r v y)
    (hmsh : entF r y ≤ (target y β:ℝ)) :
    |v| * z A ^ i * 2^e ≤ threshold r A Ω := by
  unfold threshold
  by_cases hv : v = 0
  · rw [hv,abs_zero,zero_mul,zero_mul]
    unfold cost
    positivity
  have h : logb 2 |(v:ℝ)| ≤ (allowanceAt r y β:ℝ) := by
    have hp : 0 ≤ (r.N:ℝ) := Rat.cast_nonneg.mpr (by linarith [r.large])
    unfold allowanceAt
    push_cast
    apply (hest hv).trans
    gcongr
  have hm := Rat.cast_mono (K:=ℝ) (rowMargin r ha hN hy hi he)
  push_cast at hm
  have hn : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  unfold z cost
  apply (le_div_iff₀ (by positivity)).mpr
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.logb_pow, Real.logb_mul,
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  push_cast
  linarith only [hm,h,hg]

theorem coeff_bounds {N : ℚ} {hn : 8000000 ≤ N} {A B c Ω : ℕ}
    (ha : 14 ≤ A) (hN : (A:ℚ)*N = (B:ℚ)+2) (hc : 1000*c < 3848*(B+2))
    (ho : 0 < Ω) (hg : 0.330*(N:ℝ) ≤ logb 2 Ω) :
    let r := lastWindow N hn
    (∀ j ≤ r.J, ∀ i < r.L j, |r.C i| * z A ^ i * z B ^ j ≤ threshold r A Ω) ∧
    (∀ d ≤ r.R, |revCoeff r d| * z A ^ (r.R-d) * 2^(c/2+1) ≤ threshold r A Ω) := by
  let r := lastWindow N hn
  have ht : r.total ≤ 9/10 := by rw [show r.total=0.842 from lastTotal N hn];norm_num
  obtain ⟨hdirect,hrev⟩ := entropy_of_factor FourOnesAnalytic.Series.factor r ht
  constructor
  · intro j hj i hi
    obtain ⟨m,hm,hb,hy⟩ := direct_round r hj hi
    have hmesh := (rowMesh N hn m hm).1 j hj hb
    have hwidth := (r.widths j hj).1
    rw [show z B ^ j = (2:ℚ)^((B+2)*j) from (pow_mul _ _ _).symm]
    refine threshold_bound r ha hN ho hg (β:=r.t-j) ?_ hy.upper ?_
      (fun hv => hdirect j hj i hi hv _ hy) hmesh
    · linarith
    · push_cast;linarith
  intro d hd
  obtain ⟨m,hm,hb,hy⟩ := reverse_round r ht d
  have hmesh := (rowMesh N hn m hm).2 hb
  refine threshold_bound r ha hN ho hg (β:=r.t-1.924) ?_ hy.upper ?_
    (fun hv => hrev d hd hv _ hy) hmesh
  · exact hb.trans (by
      change (lastWindow N hn).total ≤ 3 - 1.924 - 1/10
      rw [lastTotal];norm_num)
  · have hc' : 1000*(c:ℚ) < 3848*((B:ℚ)+2) := by exact_mod_cast hc
    have hdiv : ((c/2:ℕ):ℚ)*2 ≤ c := by exact_mod_cast Nat.div_mul_le_self _ _
    rw [Nat.cast_add,Nat.cast_one]
    linarith

end
end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic

theorem zeroGainContradiction (series : SeriesInput) (size : SizeInput)
    {A B c x : ℕ} (ha : 12 ≤ A) (hab : A<B) (hbc : B+2<c)
    (hsq : x^2=1+2^(A+2)+2^(B+2)+2^c) (hlarge : 8000000*A < B+2)
    (i : Fin 6) (hi : Row A B c i) (hg : gain i = 0) : False := by
  have hx : x^2 < 2^(c+1) := by
    have ab := Nat.pow_le_pow_right (by decide : 0<2) (show A+2+1 ≤ B+2 by omega)
    have bc := Nat.pow_le_pow_right (by decide : 0<2) hbc
    have aa := Nat.pow_lt_pow_right (by decide : 1<2) (show 0<A+2 by omega)
    rw [pow_succ] at ab bc
    rw [pow_succ 2 c]
    rw [pow_zero] at aa
    omega
  have apos : 0 < (A:ℚ) := by exact_mod_cast (by omega : 0 < A)
  have big : 8000000 ≤ ((B:ℚ)+2)/A := by
    apply (le_div_iff₀ apos).mpr
    exact_mod_cast hlarge.le
  let s : Setup A B c := ⟨i,hi,big⟩
  have hN : (A:ℚ) * s.r.N = (B:ℚ)+2 := mul_div_cancel₀ _ apos.ne'
  obtain ⟨P,Q,Ω,values,ho,hp,hq,hg⟩ := s.values_zero_gain hg
  obtain ⟨X,hX,ht⟩ := series A B c x ha hab hbc hsq s P Q values
  have lower := s.r.lower hN ha values.1 ho hp hq ht
  have upper := size A B c x ha hab hbc hx s P Q Ω values hg
  have habs : X.natAbs = x := by rcases hX with rfl|rfl <;> simp
  have tri := Int.natAbs_add_le (X*Q) (-P)
  rw [Int.natAbs_mul,habs,Int.natAbs_neg,← sub_eq_add_neg] at tri
  exact (not_lt_of_ge (lower.trans tri)) upper

def LastRow : Prop :=
  ∀ x a b c : ℕ, (a=16 ∨ a=17) → a < b → 3*b < c → 1000*c < 3848*b →
    10^17*(a-2) < b → x^2 = 1+2^a+2^b+2^c → False

/-! ## The final bound on the smallest exponent -/

theorem atMost15 (series : SeriesInput) (size : SizeInput) (lastRow : LastRow)
    {x a b c : ℕ} (hab : a<b) (hbc : b<c)
    (hsq : x^2=1+2^a+2^b+2^c) (hlarge : 8000000*(a-2) < b)
    (hr : 1000*c < 3848*b) (hl : a-2≤15 → 10^17*(a-2) < b) : a ≤ 15 := by
  by_contra! h
  by_cases h₁ : (a=16 ∨ a=17) ∧ 3*b<c
  · exact lastRow x a b c h₁.1 hab h₁.2 hr (hl (by omega)) hsq
  obtain ⟨i,hi,hg⟩ : ∃ i, Row (a-2) (b-2) c i ∧ gain i = 0 := by
    by_cases h₃ : 3*b<c
    · exact ⟨0,Or.inl ⟨rfl,by omega,by omega,by omega⟩,by decide⟩
    by_cases h₂ : 2*b ≤ c
    · exact ⟨1,Or.inr (Or.inl ⟨rfl,by omega,by omega,by omega⟩),by decide⟩
    by_cases h' : 3*b ≤ 2*c
    · exact ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega,by omega⟩)),by decide⟩
    exact ⟨3,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega,by omega⟩))),by decide⟩
  apply zeroGainContradiction series size (x:=x) (by omega) (by omega) (by omega)
    _ (by omega) i hi hg
  rwa [Nat.sub_add_cancel (by omega : 2≤a),Nat.sub_add_cancel (by omega : 2≤b)]

end FourOnesAnalytic
end

section
namespace FourOnesAnalytic.Elementary
open Series Real
noncomputable section

theorem rowCount (r : Window) (ht : r.total ≤ 9/10) :
    ((r.R:ℚ)+1)^2 + 3 * (2:ℚ)^r.K < 2^(2*r.K+2) := by
  have hR := r.degree_lt ht
  have hl := r.large
  have hu := (r.scale_iff r.K).mp le_rfl
  have he : (r.R:ℚ)+1 ≤ 2^r.K := by linarith
  have hh : (1:ℚ) < 2^r.K := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  rw [pow_add,mul_comm 2 r.K,pow_mul]
  nlinarith [mul_pos (by positivity : (0:ℚ) < 2^r.K) (sub_pos.mpr hh)]

theorem rowUpper {N : ℚ} {hn : 8000000 ≤ N} {A B c Ω x : ℕ} {P Q : ℤ}
    (ha : 14 ≤ A) (hN : (A:ℚ)*N = (B:ℚ)+2) (hc : 1000*c < 3848*(B+2))
    (ho : 0 < Ω) (hg : 0.330*(N:ℝ) ≤ logb 2 Ω) (hx : x^2 < 2^(c+1))
    (hp : (P:ℚ) = (lastWindow N hn).pValue A B) (hq : (Q:ℚ) = (lastWindow N hn).qValue A) :
    x * Q.natAbs + P.natAbs < 2^(A*(lastWindow N hn).k)*Ω := by
  let r := lastWindow N hn
  have ht : r.total ≤ 9/10 := by rw [show r.total=0.842 from lastTotal N hn];norm_num
  have hh : 0 < threshold r A Ω := by unfold threshold cost;positivity
  obtain ⟨h₁,h₂⟩ := coeff_bounds (hn:=hn) ha hN hc ho hg
  have hp' := p_value_bound r A B hh.le h₁
  have hq' := q_value_bound r A (Nat.cast_nonneg x) hh.le (fun d hd =>
    le_trans (mul_le_mul_of_nonneg_left (root_upper hx)
      (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [z_ge A]) _))) (h₂ d hd))
  have hb : (x:ℚ)*|(Q:ℚ)|+|(P:ℚ)| < (2:ℚ)^(A*r.k)*Ω := by
    rw [hp,hq]
    apply (add_le_add hq' hp').trans_lt
    rw [← add_mul]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (rowCount r ht)
      (by positivity : 0 < (2:ℚ)^(2*(A+3))*threshold r A Ω))
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by unfold cost; positivity : 0 < cost r A).ne'
  have ep : |(P:ℚ)| = (P.natAbs:ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have eq : |(Q:ℚ)| = (Q.natAbs:ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [ep,eq] at hb
  exact_mod_cast hb

theorem rowSigned (r : Window) {A B c x : ℕ} {Q : ℤ}
    (ha : 12 ≤ A) (hab : A < B) (hbc : B+2 < c)
    (hN : (A:ℚ)*r.N = (B:ℚ)+2) (ht : r.t ≤ (r.J:ℚ)+1)
    (hlo : r.t * ((B:ℚ)+2) ≤ c) (hsq : x^2=1+2^(A+2)+2^(B+2)+2^c)
    (hq : (Q:ℚ) = r.qValue A) :
    ∃ X : ℤ, (X=x ∨ X= -(x:ℤ)) ∧
      AtLeast ((A*(r.k+r.K) : ℕ) - 6 : ℤ) (r.error A B X Q) := by
  have hw : A * (r.k+r.K) ≤ c := by
    have h := (r.upper_bounds 0 (Nat.zero_le _)).1
    rw [Nat.cast_zero,sub_zero,← r.retained_range.2.2] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) A)
    rw [← mul_assoc,hN,mul_comm _ r.t,← Nat.cast_mul] at h'
    exact_mod_cast h'.trans hlo
  let M := c+r.R+r.J+r.U 0+r.U 1+r.U 2+1
  have hn : c ≤ M := by unfold M;omega
  have hR : r.R < M := by unfold M;omega
  have hJ : r.J < M := by unfold M;omega
  have hb : ∀ j ≤ r.J, r.U j < M := by
    intro j hj
    have hh := hj.trans r.rows
    have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hj' with rfl|rfl|rfl <;> unfold M <;> omega
  obtain ⟨X,hX,hx⟩ := signed_product ha hab hbc hsq hn
  refine ⟨X,hX,?_⟩
  exact (full_product r ha hw hn hR hq hx).trans
    ((Series.outer_tail r hN ht hJ).trans (inner_tail r hN hb))

theorem row_impossible (h : LastDivisor) {x A B c : ℕ} (ha : 14 ≤ A) (hab : A<B)
    (hlo : 3*(B+2)<c) (hc : 1000*c < 3848*(B+2)) (hl : 10^17*A<B+2)
    (hsq : x^2 = 1+2^(A+2)+2^(B+2)+2^c) : False := by
  have hbc : B+2 < c := by omega
  have hx : x^2 < 2^(c+1) := by
    have ab := Nat.pow_le_pow_right (by decide : 0<2) (show A+2+1 ≤ B+2 by omega)
    have bc := Nat.pow_le_pow_right (by decide : 0<2) hbc
    have aa := Nat.pow_lt_pow_right (by decide : 1<2) (show 0<A+2 by omega)
    rw [pow_succ] at ab bc
    rw [pow_succ 2 c]
    rw [pow_zero] at aa
    omega
  let N := ((B:ℚ)+2)/A
  have hap : (0:ℚ) < A := by exact_mod_cast (by omega : 0<A)
  have hN : (A:ℚ)*N = (B:ℚ)+2 := mul_div_cancel₀ _ hap.ne'
  have hbig : 10^17 ≤ N := (le_div_iff₀ hap).mpr (by exact_mod_cast hl.le)
  have hn : 8000000 ≤ N := by linarith
  let r := lastWindow N hn
  obtain ⟨Ω,ho,hd,hg⟩ := h N hn hbig
  have ho' : 0 < Ω := by rw [Nat.odd_iff] at ho;omega
  obtain ⟨P,hp,hp'⟩ := hd.pValue A B
  obtain ⟨Q,hq,hq'⟩ := hd.qValue A
  have htn : r.t ≤ (r.J:ℚ)+1 := by norm_num [r,lastWindow]
  have htl : r.t * ((B:ℚ)+2) ≤ c := by
    change 3*((B:ℚ)+2) ≤ c
    exact_mod_cast hlo.le
  obtain ⟨X,hX,ht⟩ := rowSigned r (by omega) hab hbc hN htn htl hsq hq
  have lower := r.lower hN (by omega) hp ho hp' hq' ht
  have up := rowUpper (hn:=hn) ha hN hc ho' hg hx hp hq
  have habs : X.natAbs = x := by rcases hX with rfl|rfl <;> simp
  have tri := Int.natAbs_add_le (X*Q) (-P)
  rw [Int.natAbs_mul,habs,Int.natAbs_neg,← sub_eq_add_neg] at tri
  exact (not_lt_of_ge (lower.trans tri)) up

theorem lastRow_of_divisor (h : LastDivisor) : LastRow := by
  intro x a b c ha hab hlo hc hl hsq
  apply row_impossible h (x:=x) (A:=a-2) (B:=b-2) (c:=c) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 2≤a),Nat.sub_add_cancel (by omega : 2≤b)]

end
end FourOnesAnalytic.Elementary
end

section
namespace FourOnesAnalytic.Elementary

theorem lastDivisor : LastDivisor := by
  intro N hN hn
  obtain ⟨h1,h2⟩ := common N hN hn
  exact ⟨_,h1,h2,divisor_log short N hn (power N) pointsAll checked.2 (payable N hn)⟩

theorem lastRow : LastRow := lastRow_of_divisor lastDivisor

end FourOnesAnalytic.Elementary
end

open FourOnes FourOnesAnalytic FourOnes.Pade

theorem SimultaneousApproximation.result : _root_.FourOnes.Reduction.AnalyticExclusion := by
  intro x a b c ha hab hbc hu hc hs
  have he : Expansion x a b c := ⟨by omega,hab,hbc,hs⟩
  have h : Large x a b c := ⟨he, by omega⟩
  have hg := cubic (Sparse.gap extraction) h
  have hm := BB.strong BB.proved_mass he hc hu
  obtain ⟨hb,hr,hh⟩ := parameter_range hu hg hm
  have := atMost15 seriesInput sizeInput Elementary.lastRow hab hbc hs hb (by omega) hh
  omega
