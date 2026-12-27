import BBM.Squares.Approximation.Mesh

/-!
# The last row and the size contradiction
-/

namespace BBM.Squares

section
namespace Approximation.LogSums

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

theorem T_upper (l : List (ℚ × ℚ)) {N : ℚ} (hn : 0 < N) (hl : Bounded l)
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
    (hl : Bounded l) (hb : balance l = 0) (hm : 0.427 ≤ mass l)
    (hs : norm l ≤ 53) (ht : loss l ≤ 25) :
    0.25*(N:ℝ) ≤ ∑ p ∈ largePrimes N, (W l (p/N):ℝ)*Real.log p := by
  have h₁ := T_bound l hn hl hb hm hs
  have h₂ := T_upper l (show 0 < N by linarith) hl hb ht
  have h₃ := upper_error (show 10^17 ≤ (N:ℝ) by exact_mod_cast hn)
  linarith only [h₁,h₂,h₃]

end Approximation.LogSums
end

section
namespace Approximation.Divisors
open LogSums Finset

theorem worst_bound (v : List (ℚ × ℚ)) (hv : Bounded v)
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
    W weightPairs x ≤ (model.robustExponent x:ℚ) ∨ ExceptionAt (l::t) x := by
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
        have hw := worst_bound weightPairs numbers_kernel.1 hpos ha hd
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
    W weightPairs (p/N) ≤ (power N p:ℚ) ∨ ExceptionAt endpoints (p/N) :=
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

end Approximation.Divisors
end

section
namespace Approximation.Divisors

open LogSums Finset

def ShortInput : Prop :=
  ∀ (N a : ℚ) (_hn : 10^17 ≤ N) (_ha : 1/200 ≤ a) (_hb : a ≤ 3/2) (S : Finset ℕ),
    (∀ p ∈ S, p.Prime ∧ |(p:ℚ)/N - a| ≤ 1/10000000000) →
    (∑ p ∈ S, Real.log p) ≤ 0.00000005*(N:ℝ)

private theorem trim_loss (hshort : ShortInput) (N : ℚ) (hn : 10^17 ≤ N) (e : ℕ → ℕ)
    (L : List ℚ) (S : Finset ℕ) (hs : S ⊆ largePrimes N)
    (h : ∀ p ∈ S, W weightPairs (p/N) ≤ (e p : ℚ) ∨
      ∃ a ∈ L, 1/200 ≤ a ∧ a ≤ 3/2 ∧ |(p:ℚ)/N - a| ≤ 1/10000000000) :
    (∑ p ∈ S, (W weightPairs (p/N):ℝ)*Real.log p) ≤
      (∑ p ∈ S, (e p:ℝ)*Real.log p) + L.length * 25 * (0.00000005*(N:ℝ)) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show (0:ℚ) < N by linarith)
  induction L generalizing S with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero]
    apply sum_le_sum
    intro p hq
    have hw : W weightPairs (p/N) ≤ (e p : ℚ) := by simpa using h p hq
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
    have hA : (∑ p ∈ A, (W weightPairs (p/N):ℝ)*Real.log p) ≤
        (∑ p ∈ A, (e p:ℝ)*Real.log p) + 25 * (0.00000005*(N:ℝ)) := by
      apply le_trans _ (le_add_of_nonneg_left
        (sum_nonneg (fun p _ => mul_nonneg (Nat.cast_nonneg (e p)) (Real.log_natCast_nonneg p))))
      apply le_trans _ (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 25))
      rw [mul_sum]
      apply sum_le_sum
      intro p _
      have hw := W_le numbers_kernel.2.1 numbers_kernel.2.2.2.1 ((p:ℚ)/N)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hw) (Real.log_natCast_nonneg p)
    have hr : ∀ p ∈ S \ A, W weightPairs (p/N) ≤ (e p : ℚ) ∨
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
    (h : ∀ p ∈ largePrimes N, W weightPairs (p/N) ≤ (e p : ℚ) ∨
      ∃ a ∈ L, 1/200 ≤ a ∧ a ≤ 3/2 ∧ |(p:ℚ)/N - a| ≤ 1/10000000000) :
    0.330*(N:ℝ) ≤ Real.logb 2 ((∏ p ∈ largePrimes N, p^(e p) : ℕ):ℝ) := by
  obtain ⟨hl,hb,hS,hT,_⟩ := numbers_kernel
  have hp : 0 < (N:ℝ) := by exact_mod_cast (show (0:ℚ) < N by linarith)
  have h₁ := prime_lower weightPairs N hn hl hb mass_ok_kernel hS hT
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

end Approximation.Divisors
end

section
namespace Approximation.Divisors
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

end Approximation.Divisors
end

section
namespace Approximation.Divisors

theorem last_divisor : LastDivisor := by
  intro N hN hn
  obtain ⟨h1,h2⟩ := common N hN hn
  exact ⟨_,h1,h2,divisor_log short N hn (power N) endpoints checked.2 (payable N hn)⟩

end Approximation.Divisors
end

section
namespace Approximation

/-- The first four rows use the divisor 1. The fifth uses the factorial estimate. -/
theorem Setup.divisor {A B c : ℕ} (s : Setup A B c)
    (last : Divisors.LastDivisor) (ha : 12 ≤ A) :
    ∃ Ω : ℕ, Odd Ω ∧ s.r.CommonDivisor Ω ∧ Growth s Ω := by
  by_cases hi : s.index = 4
  · have hr := s.chosen
    rw [hi] at hr
    unfold Row at hr
    have hb : 10^17*A ≤ B+2 := by omega
    have hN : 10^17 ≤ s.r.N := by
      apply (le_div_iff₀ (by exact_mod_cast (show 0 < A by omega) : 0 < (A:ℚ))).mpr
      exact_mod_cast hb
    obtain ⟨Ω,ho,hd,hg⟩ := last s.r.N s.big hN
    refine ⟨Ω,ho,?_,ho.pos,?_⟩
    · unfold Setup.r
      rw [hi]
      exact hd
    · rw [hi]
      norm_num [Window.rowData] at hg ⊢
      exact hg
  · have hz : (Window.rowData s.index).gain = 0 := by
      generalize s.index = i at hi ⊢
      fin_cases i <;> norm_num [Window.rowData]
      exact (hi rfl).elim
    exact ⟨1,odd_one,s.r.one_common,by decide,by simp [hz]⟩

theorem row_contradiction (series : SeriesInput) (size : SizeInput)
    (last : Divisors.LastDivisor)
    {A B c x : ℕ} (ha : 12 ≤ A) (hab : A<B) (hbc : B+2<c)
    (hsq : x^2=1+2^(A+2)+2^(B+2)+2^c) (hlarge : 8000000*A < B+2)
    (i : Fin 5) (hi : Row A B c i) : False := by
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
  obtain ⟨Ω,ho,hd,hg⟩ := s.divisor last ha
  obtain ⟨P,Q,hvalues,hp,hq⟩ := s.values_of_common hd
  obtain ⟨X,hX,ht⟩ := series A B c x ha hab hbc hsq s P Q hvalues
  have lower := s.r.lower hN ha hvalues.1 ho hp hq ht
  have upper := size A B c x ha hab hbc hx s P Q Ω hvalues hg
  have habs : X.natAbs = x := by rcases hX with rfl|rfl <;> simp
  have tri := Int.natAbs_add_le (X*Q) (-P)
  rw [Int.natAbs_mul,habs,Int.natAbs_neg,← sub_eq_add_neg] at tri
  exact (not_lt_of_ge (lower.trans tri)) upper

/-! ## The final bound on the smallest exponent -/

/-- The closed row ranges overlap at their endpoints. We choose the rows in
accordance with the interval conventions in the paper. -/
theorem at_most15 (series : SeriesInput) (size : SizeInput) (last : Divisors.LastDivisor)
    {x a b c : ℕ} (hab : a<b) (hbc : b<c)
    (hsq : x^2=1+2^a+2^b+2^c) (hlarge : 8000000*(a-2) < b)
    (hr : 1000*c < 3848*b) (hl : a-2≤15 → 10^17*(a-2) < b) : a ≤ 15 := by
  by_contra! h
  obtain ⟨i,hi⟩ : ∃ i, Row (a-2) (b-2) c i := by
    by_cases h₃ : 3*b < c
    · by_cases ha : 18 ≤ a
      · exact ⟨3,Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega,by omega⟩)))⟩
      · have hb := hl (by omega)
        exact ⟨4,Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,by omega,by omega,by omega,by omega⟩)))⟩
    by_cases h₂ : 2*b ≤ c
    · exact ⟨2,Or.inr (Or.inr (Or.inl ⟨rfl,by omega,by omega,by omega⟩))⟩
    by_cases h' : 3*b ≤ 2*c
    · exact ⟨1,Or.inr (Or.inl ⟨rfl,by omega,by omega,by omega⟩)⟩
    exact ⟨0,Or.inl ⟨rfl,by omega,by omega,by omega⟩⟩
  apply row_contradiction series size last (x:=x) (by omega) (by omega) (by omega)
    _ (by omega) i hi
  rwa [Nat.sub_add_cancel (by omega : 2≤a),Nat.sub_add_cancel (by omega : 2≤b)]

end Approximation
end

end BBM.Squares
