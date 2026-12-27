import BBM.Squares.Approximation.Windows

/-!
# Gaps in the truncated binomial series
-/

namespace BBM.Squares

open Pade (fallingBinom falling_choose)
open Reduction (Large Expansion)

section
namespace Sparse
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
end Sparse
end

section
namespace Sparse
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

end Sparse
end

section
namespace Sparse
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
    have hdet := Approximation.edges_collinear (by omega) hU hy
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
end Sparse
end

section
namespace Sparse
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
end Sparse
end

section
section
open Approximation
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

end
end

section
section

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
end
end

section
/-! ## The gap in the binomial expansion -/

namespace Sparse

theorem gap (ex : Extraction) : GapInput := by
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

end Sparse
end

section
section

private theorem empty_block (M D U V k : ℕ) (hspace : D*(k+2) < U) :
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

private theorem cut_root {x a b c t : ℕ} (h : Expansion x a b c)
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

theorem gap_choice : CutInput := by
  intro x a b c h k U V hk hu _hv hbig
  obtain ⟨ha,hab,hbc,_⟩ := h.1
  have hk₁ : 1 ≤ k := by rw [hk]; exact Nat.succ_pos _
  have hU : 0 < U := by omega
  have hc : c-3 < 2*(k*U) := by
    rw [show 2*(k*U)=k*(2*U) by ring]
    exact Nat.lt_mul_of_div_lt (by omega) (by omega)
  have hk₂ : k ≤ k^2 := by nlinarith
  have hs : 3*k*(k+2) < U := by nlinarith
  obtain ⟨n,hn⟩ := empty_block (c/2+2) (3*k) U V k hs
  have hmax : 3*k*n.val ≤ 6*k^2 := by
    exact (Nat.mul_le_mul_left (3*k) (show n.val ≤ k+1 by omega)).trans (by nlinarith)
  refine ⟨c/2+2+3*k*n.val,by omega,?_,by omega,cut_root h.1 (by omega),?_⟩
  · rw [Nat.succ_mul k U]
    omega
  · intro i j hj hi
    exact hn i j (hj.trans hi)

end
end

section
section
namespace GapTrunc
open Finset Polynomial Pade Pade.Polynomials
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
  have hi := Approximation.truncation_eq (odd_F k V (by omega : 0<U))
    (root_mod h hu hv ht) (discard k U V t) hsmall
  rcases hi with he | he <;> rw [he]
  exact neg_sq _

end
end GapTrunc
open GapTrunc

theorem extraction : Extraction := by
  intro x a b c h k U V hk hu hv hbig
  obtain ⟨t,ht⟩ := gap_choice x a b c h k U V hk hu hv hbig
  have hk' : 0 < k := by rw [hk];exact Nat.succ_pos _
  refine ⟨low k U V t,cf,?_,norm_bound hk' U V t,small_root h hk' hu hv ht⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := mem_rows.mp (Finset.mem_filter.mp hp).1
  exact ⟨h₁,h₂.trans h₃⟩

end
end

end BBM.Squares
