import BBM.Squares.Reduction
import BBM.Squares.Pade
import BBM.Squares.LogSums

/-!
# Parameters and divisibility of the simultaneous approximants
-/

namespace BBM.Squares

section
namespace Approximation.LogSums
open Real Finset ArithmeticFunction

def W (l : List (ℚ × ℚ)) (a : ℚ) : ℚ :=
  (l.map fun (d,t) => t * ⌊d/a⌋).sum

def balance (l : List (ℚ × ℚ)) : ℚ := (l.map fun (d,t) => d*t).sum
def norm (l : List (ℚ × ℚ)) : ℚ := (l.map fun (_,t) => |t|).sum
def loss (l : List (ℚ × ℚ)) : ℚ := (l.map fun (_,t) => max 0 (-t)).sum

noncomputable def mass (l : List (ℚ × ℚ)) : ℝ :=
  (l.map fun (d,t) => (t:ℝ)*d*Real.log d).sum

def Bounded (l : List (ℚ × ℚ)) : Prop :=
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

theorem T_sum (l : List (ℚ × ℚ)) {N : ℚ} (hn : 0 < N) (hl : Bounded l) :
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

theorem T_bound_aux (l : List (ℚ × ℚ)) {N : ℚ} (hn : 10^17 ≤ N) (hl : Bounded l) :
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

theorem T_bound (l : List (ℚ × ℚ)) {N : ℚ} (hn : 10^17 ≤ N) (hl : Bounded l)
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

end Approximation.LogSums
end

open Pade (fallingBinom falling_choose)
section
namespace Approximation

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
  rcases two_roots (Int.odd_iff.mp hf) h with he | he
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

end Approximation
end

section
namespace Approximation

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

/-- In each row, `minA` is the paper's lower bound a₀ for a = A + 2,
and `gain` is the required logarithmic gain g from the common divisor. -/
structure Parameters where
  minA : ℚ
  t : ℚ
  theta : ℚ
  J : ℕ
  w₀ : ℚ
  w₁ : ℚ
  w₂ : ℚ
  gain : ℚ

/-- The five rows of the paper's parameter table, in order. -/
def rowData : Fin 5 → Parameters
  | 0 => ⟨14, 1,   0.75,  0, 0.120, 0,     0,     0⟩
  | 1 => ⟨14, 3/2, 1,     1, 0.180, 0.105, 0,     0⟩
  | 2 => ⟨16, 2,   1.5,   1, 0.212, 0.130, 0,     0⟩
  | 3 => ⟨18, 3,   1.924, 2, 0.305, 0.227, 0.225, 0⟩
  | 4 => ⟨16, 3,   1.924, 2, 0.325, 0.240, 0.277, 0.330⟩

def rowWidth (i : Fin 5) (j : ℕ) : ℚ :=
  let r := rowData i
  if j = 0 then r.w₀ else if j = 1 then r.w₁ else r.w₂

private theorem rowData_valid : ∀ i : Fin 5,
    (rowData i).J ≤ 2 ∧ (rowData i).t ≤ 3 ∧
    ((rowData i).J : ℚ) + 1/2 ≤ (rowData i).t ∧
    (∀ j : Fin 3, j.val ≤ (rowData i).J →
          1/10 ≤ rowWidth i j.val ∧ rowWidth i j.val < 1/2) ∧
    (if 0 ≤ (rowData i).J then rowWidth i 0 else 0) +
    (if 1 ≤ (rowData i).J then rowWidth i 1 else 0) +
    (if 2 ≤ (rowData i).J then rowWidth i 2 else 0) ≤ 9/10 := by
  intro i
  fin_cases i <;> norm_num [rowData, rowWidth]
  all_goals
    intro j
    fin_cases j <;> norm_num [rowData, rowWidth]

def ofRow (i : Fin 5) (N : ℚ) (hn : 8000000 ≤ N) : Window where
  N := N
  t := (rowData i).t
  J := (rowData i).J
  w := rowWidth i
  large := hn
  rows := (rowData_valid i).1
  top := (rowData_valid i).2.1
  last := (rowData_valid i).2.2.1
  widths := fun j hj =>
    (rowData_valid i).2.2.2.1 ⟨j, Nat.lt_succ_of_le (hj.trans (rowData_valid i).1)⟩ hj

theorem ofRow_outer (i : Fin 5) (N : ℚ) (hn : 8000000 ≤ N) :
    (ofRow i N hn).t ≤ ((ofRow i N hn).J:ℚ)+1 := by
  fin_cases i <;> norm_num [ofRow,rowData]

theorem ofRow_degree_lt (i : Fin 5) (N : ℚ) (hn : 8000000 ≤ N) :
    ((ofRow i N hn).R : ℚ) < N :=
  (ofRow i N hn).degree_lt (rowData_valid i).2.2.2.2

end Window
end Approximation
end

section
namespace Approximation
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

/-- Here A = a − 2 and B = b − 2. Only the last row needs a large odd divisor. -/
def Row (A B c : ℕ) (i : Fin 5) : Prop :=
  (i = 0 ∧ 12 ≤ A ∧ B+2 ≤ c ∧ 2*c ≤ 3*(B+2)) ∨
  (i = 1 ∧ 12 ≤ A ∧ 3*(B+2) ≤ 2*c ∧ c ≤ 2*(B+2)) ∨
  (i = 2 ∧ 14 ≤ A ∧ 2*(B+2) ≤ c ∧ c ≤ 3*(B+2)) ∨
  (i = 3 ∧ 16 ≤ A ∧ 3*(B+2) ≤ c ∧ 1000*c ≤ 3848*(B+2)) ∨
  (i = 4 ∧ 14 ≤ A ∧ 3*(B+2) ≤ c ∧ 1000*c ≤ 3848*(B+2) ∧ 10^17*A ≤ B+2)

structure Setup (A B c : ℕ) where
  index : Fin 5
  chosen : Row A B c index
  big : 8000000 ≤ ((B:ℚ)+2)/A

def Setup.r {A B c : ℕ} (s : Setup A B c) : Window := Window.ofRow s.index _ s.big

def Values {A B c : ℕ} (s : Setup A B c) (P Q : ℤ) : Prop :=
  (P:ℚ) = s.r.pValue A B ∧ (Q:ℚ) = s.r.qValue A

def Growth {A B c : ℕ} (s : Setup A B c) (Ω : ℕ) : Prop :=
  0 < Ω ∧ ((Window.rowData s.index).gain : ℝ) * s.r.N ≤ Real.logb 2 Ω

def SeriesInput : Prop :=
  ∀ A B c x : ℕ, 12≤A → A<B → B+2<c → x^2=1+2^(A+2)+2^(B+2)+2^c →
  ∀ (s : Setup A B c) (P Q : ℤ), Values s P Q →
  ∃ X : ℤ, (X=x ∨ X= -(x:ℤ)) ∧
    AtLeast ((A*(s.r.k+s.r.K) : ℕ) - 6 : ℤ) (s.r.error A B X Q)

def SizeInput : Prop :=
  ∀ A B c x : ℕ, 12≤A → A<B → B+2<c → x^2<2^(c+1) →
  ∀ (s : Setup A B c) (P Q : ℤ) (Ω : ℕ), Values s P Q → Growth s Ω →
    x * Q.natAbs + P.natAbs < 2^(A*s.r.k)*Ω

end Approximation
end

section
namespace Approximation

open Pade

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

theorem CommonDivisor.integralMultiple_pValue (h : r.CommonDivisor d) (A B : ℕ) :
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

theorem CommonDivisor.integralMultiple_qValue (h : r.CommonDivisor d) (A : ℕ) :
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
  obtain ⟨P,hp,hd⟩ := h.integralMultiple_pValue A B
  obtain ⟨Q,hq,he⟩ := h.integralMultiple_qValue A
  exact ⟨P,Q,⟨hp,hq⟩,hd,he⟩

end Approximation
end

section
namespace Approximation
namespace LowDigit

open Pade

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

end Approximation
end

section
namespace Approximation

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

end Approximation
end

section
namespace Approximation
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

end Approximation
end

section
namespace Approximation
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

end Approximation
end

end BBM.Squares
