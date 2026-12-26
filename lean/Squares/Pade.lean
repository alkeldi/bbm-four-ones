import Mathlib

/-!
# Padé approximants for the square case

The even case and the two estimates for odd largest exponents use the same
integral polynomials. The logarithmic estimate allows any positive common
divisor of their coefficients, including 1 in the initial case.
-/

namespace FourOnes

theorem twoRoots {F x : ℤ} {t : ℕ} (hf : F % 2 = 1)
    (h : (2:ℤ)^(t+1) ∣ (F-x)*(F+x)) :
    (2:ℤ)^t ∣ F-x ∨ (2:ℤ)^t ∣ F+x := by
  have h₂ : (2:ℤ) ∣ (F-x)*(F+x) := dvd_trans (by rw [pow_succ]; exact dvd_mul_left _ _) h
  have hor : (F-x)%4 = 2 ∨ (F+x)%4 = 2 := by
    rcases Int.prime_two.dvd_or_dvd h₂ with h' | h' <;> omega
  have step : ∀ a b : ℤ, a%4 = 2 → (2:ℤ)^(t+1) ∣ a*b → (2:ℤ)^t ∣ b := by
    intro a b ha hab
    obtain ⟨k,hk⟩ : ∃ k : ℤ, a = 2*(2*k+1) := ⟨a/4,by omega⟩
    rw [pow_succ',hk,mul_assoc] at hab
    have cop : IsCoprime (2:ℤ) (2*k+1) := ⟨-k,1,by ring⟩
    exact cop.pow_left.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hab)
  rcases hor with h' | h'
  · exact Or.inr (step _ _ h' h)
  · exact Or.inl (step _ _ h' (by rw [mul_comm]; exact h))

end FourOnes

/-! ## Half-integral binomial coefficients -/

section
namespace FourOnes.Pade

def fallingBinom (u : ℚ) (j : ℕ) : ℚ :=
  (∏ i ∈ Finset.range j, (u - i)) / (j.factorial : ℚ)

open Polynomial in
theorem falling_choose (u : ℚ) (j : ℕ) : fallingBinom u j = Ring.choose u j := by
  have hp : (descPochhammer ℤ j).smeval u = ∏ k ∈ Finset.range j, (u-k) := by
    induction j with
    | zero => rw [descPochhammer_zero, smeval_one, npow_zero, one_smul, Finset.prod_range_zero]
    | succ j ih =>
      rw [descPochhammer_succ_right, smeval_mul, ih, smeval_sub, smeval_X,
        smeval_natCast, npow_one, npow_zero, nsmul_one, Finset.prod_range_succ]
  unfold fallingBinom
  rw [Ring.choose_eq_smul, hp, smul_eq_mul, div_eq_inv_mul]

private theorem half_step (u : ℚ) (i : ℕ) :
    fallingBinom u (i+1) * ((i:ℚ)+1) = fallingBinom u i * (u-i) := by
  unfold fallingBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

theorem falling_pascal_half (u : ℚ) (i : ℕ) :
    fallingBinom (u+1) (i+1) = fallingBinom u (i+1) + fallingBinom u i := by
  simp only [falling_choose, Ring.choose_succ_succ, add_comm]

theorem falling_central (i : ℕ) :
    fallingBinom (-1/2) i * 4^i = (-1:ℚ)^i * i.centralBinom := by
  induction i with
  | zero => simp [fallingBinom]
  | succ i ih =>
    have h : ((i:ℚ)+1) * (i+1).centralBinom = 2*(2*(i:ℚ)+1)*i.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ i
    apply mul_right_cancel₀ (show (i:ℚ)+1 ≠ 0 by positivity)
    rw [mul_right_comm, half_step, pow_succ, pow_succ]
    calc
      _ = (fallingBinom (-1/2) i * 4^i) * ((-1/2 - i)*4) := by ring
      _ = ((-1:ℚ)^i * -1) * (((i:ℚ)+1) * (i+1).centralBinom) := by rw [ih, h]; ring
      _ = _ := by ring

theorem falling_minus_integral (r i : ℕ) :
    ∃ z : ℤ, (z:ℚ) = fallingBinom ((r:ℚ)-1/2) i * 4^i := by
  induction r generalizing i with
  | zero =>
    refine ⟨(-1:ℤ)^i * i.centralBinom, ?_⟩
    push_cast
    rw [zero_sub, ← neg_div, falling_central]
  | succ r ih =>
    cases i with
    | zero => exact ⟨1, by simp [fallingBinom]⟩
    | succ i =>
      obtain ⟨z, hz⟩ := ih (i+1)
      obtain ⟨w, hw⟩ := ih i
      refine ⟨z+4*w, ?_⟩
      rw [Nat.cast_succ, show (r:ℚ)+1-1/2 = (r:ℚ)-1/2+1 by ring, falling_pascal_half]
      push_cast
      rw [hz, hw, pow_succ]
      ring

theorem falling_plus_integral (r i : ℕ) :
    ∃ z : ℤ, (z:ℚ) = fallingBinom ((r:ℚ)+1/2) i * 4^i := by
  rw [show (r:ℚ)+1/2 = ((r+1:ℕ):ℚ)-1/2 by push_cast; ring]
  exact falling_minus_integral (r+1) i

theorem falling_scale_integral {a i : ℕ} {q : ℚ} (ha : 2 ≤ a)
    (h : ∃ z : ℤ, (z:ℚ) = q * 4^i) :
    ∃ z : ℤ, (z:ℚ) = q * ((2:ℚ)^a)^i := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z * ((2:ℤ)^(a-2))^i, ?_⟩
  push_cast
  rw [hz, mul_assoc, ← mul_pow, show (4:ℚ) = (2:ℚ)^2 by norm_num,
    ← pow_add, Nat.add_sub_of_le ha]

end FourOnes.Pade
end

/-! ## Construction of the Padé polynomials -/

section
namespace FourOnes.Pade.Polynomials
open Finset

theorem vandermonde (x y : ℚ) (n : ℕ) :
    (∑ k ∈ range (n+1), Ring.choose x k * Ring.choose y (n-k)) =
      Ring.choose (x+y) n := by
  rw [Ring.add_choose_eq n (Commute.all x y),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Ring.choose x i * Ring.choose y j)]

theorem exchange (u : ℚ) (i k : ℕ) :
    Ring.choose u k * Ring.choose (u-k) i =
    Ring.choose u i * Ring.choose (u-i) k := by
  have h := Ring.choose_smul_choose u (n:=i+k) (k:=k) (by omega)
  have h' := Ring.choose_smul_choose u (n:=i+k) (k:=i) (by omega)
  have hs := Nat.choose_symm (n:=i+k) (k:=k) (by omega)
  rw [Nat.add_sub_cancel] at h hs
  rw [Nat.add_sub_cancel_left, hs] at h'
  exact h.symm.trans h'

private theorem merge (u : ℚ) (T R n : ℕ) (hn : n ≤ T) :
    (∑ i ∈ range (T+1),
      Ring.choose u i * Ring.choose (T+(R:ℚ)-u) (T-i) * ((T-i).choose n : ℚ)) =
    Ring.choose (T+(R:ℚ)-u) n * ((T+R-n).choose R : ℚ) := by
  have hv := vandermonde u (T+(R:ℚ)-u-n) (T-n)
  rw [show u + (T+(R:ℚ)-u-n) = ((T+R-n : ℕ):ℚ) by
        rw [Nat.cast_sub (by omega : n ≤ T+R), Nat.cast_add]; ring,
      Ring.choose_natCast, show (T+R-n).choose (T-n) = (T+R-n).choose R by
        rw [← Nat.choose_symm (show R ≤ T+R-n by omega),show T+R-n-R = T-n by omega]] at hv
  rw [← hv, Finset.mul_sum]
  have hsub : range (T-n+1) ⊆ range (T+1) := range_mono (by omega)
  rw [← Finset.sum_subset (f:=fun i => Ring.choose u i *
      Ring.choose (T+(R:ℚ)-u) (T-i) * ((T-i).choose n : ℚ)) hsub (by
    intro i hi hi'
    simp only [mem_range] at hi hi'
    rw [Nat.choose_eq_zero_of_lt (by omega : T-i<n), Nat.cast_zero, mul_zero])]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  have h := Ring.choose_smul_choose (T+(R:ℚ)-u) (n:=T-i) (k:=n) (by omega)
  rw [nsmul_eq_mul, show T-i-n = T-n-i by omega] at h
  rw [← mul_assoc (Ring.choose (T+(R:ℚ)-u) n), mul_comm (Ring.choose (T+(R:ℚ)-u) n) (Ring.choose u i), mul_assoc (Ring.choose u i) (Ring.choose (T+(R:ℚ)-u) n), ← h]
  ring

theorem pade_convolution (u : ℚ) (T R n : ℕ) (hn : n ≤ T+R) :
    (∑ k ∈ range (n+1), ((T+R-k).choose T : ℚ) * Ring.choose u k *
        Ring.choose ((T:ℚ)-u) (n-k)) =
    Ring.choose ((T:ℚ)+R-u) n * ((T+R-n).choose R : ℚ) := by
  calc
    _ = ∑ k ∈ range (n+1), ∑ i ∈ range (T+1),
      Ring.choose u i * Ring.choose (T+(R:ℚ)-u) (T-i) *
        (Ring.choose (u-i) k * Ring.choose ((T:ℚ)-u) (n-k)) := by
      refine sum_congr rfl ?_
      intro k hk
      have := mem_range.mp hk
      have h := vandermonde (u-k) (T+(R:ℚ)-u) T
      rw [show u-k+(T+(R:ℚ)-u)=((T+R-k : ℕ):ℚ) by
        rw [Nat.cast_sub (by omega : k ≤ T+R), Nat.cast_add]; ring, Ring.choose_natCast] at h
      rw [← h, sum_mul, sum_mul]
      refine sum_congr rfl ?_
      intro i _
      linear_combination
        Ring.choose (T+(R:ℚ)-u) (T-i) * Ring.choose ((T:ℚ)-u) (n-k) * exchange u i k
    _ = ∑ i ∈ range (T+1), Ring.choose u i * Ring.choose (T+(R:ℚ)-u) (T-i) *
        ((T-i).choose n : ℚ) := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro i hi
      have := mem_range.mp hi
      rw [← mul_sum, vandermonde, show u-i+((T:ℚ)-u)=((T-i : ℕ):ℚ) by
        rw [Nat.cast_sub (by omega : i ≤ T)]; ring, Ring.choose_natCast]
    _ = _ := by
      by_cases h : n ≤ T
      · exact merge u T R n h
      rw [Nat.choose_eq_zero_of_lt (by omega : T+R-n<R), Nat.cast_zero, mul_zero]
      refine sum_eq_zero ?_
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (by omega : T-i<n), Nat.cast_zero, mul_zero]

end FourOnes.Pade.Polynomials
end

section
namespace FourOnes.Pade.Polynomials

open Finset Polynomial
noncomputable section

def scaled (s j : ℕ) : ℤ := (falling_minus_integral s j).choose

theorem scaled_cast (s j : ℕ) :
    (scaled s j : ℚ) = Ring.choose ((s:ℚ)-1/2) j * 4^j := by
  rw [← falling_choose]
  exact (falling_minus_integral s j).choose_spec

def A (n r s : ℕ) : ℤ[X] :=
  ∑ j ∈ range (n+1), C ((Nat.choose (n+r-j) r : ℤ) * scaled s j) * X^j

theorem coeff_A (n r s j : ℕ) :
    (A n r s).coeff j = if j ≤ n then (Nat.choose (n+r-j) r : ℤ) * scaled s j else 0 := by
  simp only [A, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range, Nat.lt_succ_iff]

theorem deg_A (n r s : ℕ) : (A n r s).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_A, if_neg (by omega)]

theorem coeff_A_cast {n r s j : ℕ} (hj : j ≤ n+r) :
    ((A n r s).coeff j : ℚ) =
    ((n+r-j).choose r : ℚ) * Ring.choose ((s:ℚ)-1/2) j * 4^j := by
  rw [coeff_A]
  split
  · rw [Int.cast_mul, Int.cast_natCast, scaled_cast, mul_assoc]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n+r-j<r), Nat.cast_zero, zero_mul,
       zero_mul, Int.cast_zero]

def P (T R : ℕ) : ℤ[X] := A T R (R+1)
def Q (T R : ℕ) : ℤ[X] := A R T T
def F (N : ℕ) : ℤ[X] := A N 0 1

theorem coeff_P {T R j : ℕ} (hj : j ≤ T+R) :
    ((P T R).coeff j : ℚ) =
      ((T+R-j).choose R : ℚ) * Ring.choose ((R:ℚ)+1/2) j * 4^j := by
  rw [P, coeff_A_cast hj, Nat.cast_succ, show (R:ℚ)+1-1/2=R+1/2 by ring]

theorem coeff_Q {T R j : ℕ} (hj : j ≤ T+R) :
    ((Q T R).coeff j : ℚ) =
      ((T+R-j).choose T : ℚ) * Ring.choose ((T:ℚ)-1/2) j * 4^j := by
  rw [Q, coeff_A_cast (by omega : j ≤ R+T), Nat.add_comm R T]

theorem coeff_F {N j : ℕ} (hj : j ≤ N) :
    ((F N).coeff j : ℚ) = Ring.choose (1/2:ℚ) j * 4^j := by
  rw [F, coeff_A_cast (by omega : j ≤ N+0), Nat.choose_zero_right, Nat.cast_one,
    one_mul, show (1:ℚ)-1/2=1/2 by norm_num]

theorem coeff_mul_F (p : ℤ[X]) (c : ℕ → ℚ) {n N : ℕ} (hn : n ≤ N)
    (hc : ∀ k ≤ n, (p.coeff k : ℚ) = c k * 4^k) :
    ((p * F N).coeff n : ℚ) =
      (∑ k ∈ range (n+1), c k * Ring.choose (1/2:ℚ) (n-k)) * 4^n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => p.coeff i * (F N).coeff j), Int.cast_sum, sum_mul]
  refine sum_congr rfl ?_
  intro k hk
  have h : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [Int.cast_mul, hc k h, coeff_F (by omega : n-k ≤ N),
    show (4:ℚ)^n = 4^k * 4^(n-k) by rw [← pow_add, Nat.add_sub_of_le h]]
  ring

theorem approx {T R N : ℕ} (hn : T+R ≤ N) :
    (X:ℤ[X])^(T+R+1) ∣ F N * Q T R - P T R := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hj' : j ≤ T+R := by omega
  rw [coeff_sub, sub_eq_zero, mul_comm]
  apply Int.cast_injective (α:=ℚ)
  rw [coeff_mul_F (Q T R) (fun k => ((T+R-k).choose T : ℚ) *
      Ring.choose ((T:ℚ)-1/2) k) (hj'.trans hn) (fun k hk => coeff_Q (hk.trans hj')),
    coeff_P hj']
  have h := pade_convolution ((T:ℚ)-1/2) T R j hj'
  rw [show (T:ℚ)-(T-1/2) = 1/2 by ring, show (T:ℚ)+R-(T-1/2) = R+1/2 by ring] at h
  rw [h, mul_comm (Ring.choose ((R:ℚ)+1/2) j)]

theorem root (N : ℕ) :
    (X:ℤ[X])^(N+1) ∣ F N ^ 2 - (1 + C 4 * X) := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hj' : j ≤ N := by omega
  rw [coeff_sub, sub_eq_zero, sq]
  apply Int.cast_injective (α:=ℚ)
  rw [coeff_mul_F (F N) (Ring.choose (1/2:ℚ)) hj' (fun k hk => coeff_F (hk.trans hj')),
    vandermonde, show (1:ℚ)/2+1/2=1 by norm_num, coeff_add, coeff_one, coeff_C_mul_X]
  by_cases h : j = 0
  · simp [h]
  by_cases h' : j = 1
  · simp [h']
  have hz : Ring.choose (1:ℚ) j = 0 := by
    exact_mod_cast (show Ring.choose ((1:ℕ):ℚ) j = 0 by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega : 1 < j), Nat.cast_zero])
  simp [h,h',hz]

end
end FourOnes.Pade.Polynomials

end

/-! ## The Wronskian identity -/

section
namespace FourOnes.BB
open FourOnes.Pade.Polynomials Polynomial
noncomputable section

def wr (p q : ℤ[X]) : ℤ[X] :=
  2*(1+4*X)*(derivative p*q-p*derivative q) - 4*(p*q)

theorem d_dvd {n : ℕ} {p : ℤ[X]} (hp : X^(n+1) ∣ p) :
    X^n ∣ derivative p := by
  obtain ⟨u,rfl⟩ := hp
  rw [derivative_mul,derivative_pow,Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

theorem wr_dvd_aux {n : ℕ} {p q f : ℤ[X]}
    (h₁ : X^(n+1) ∣ f*q-p) (h₂ : X^(n+1) ∣ f^2-(1+4*X)) :
    X^n ∣ wr p q := by
  have hd₁ := d_dvd h₁
  have hd₂ := d_dvd h₂
  have h₁' := dvd_trans (pow_dvd_pow _ (by omega : n ≤ n+1)) h₁
  have h₂' := dvd_trans (pow_dvd_pow _ (by omega : n ≤ n+1)) h₂
  have e : wr p q =
      (f * derivative (f^2-(1+4*X)) - 2 * (f^2-(1+4*X)) * derivative f) * q^2 -
      2*(1+4*X) * (derivative (f*q-p) * q - (f*q-p) * derivative q) +
      4 * (f*q-p) * q := by
    simp only [wr,sq, map_sub,map_add,derivative_mul,derivative_one,derivative_X,
      derivative_ofNat]
    ring
  rw [e]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left
    (dvd_sub (dvd_mul_of_dvd_right hd₂ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₂' _) _)) _)
    (dvd_mul_of_dvd_right (dvd_sub (dvd_mul_of_dvd_left hd₁ _) (dvd_mul_of_dvd_left h₁' _)) _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₁' _) _)

theorem wr_dvd (T R : ℕ) : X^(T+R) ∣ wr (P T R) (Q T R) := by
  apply wr_dvd_aux (approx le_rfl)
  simpa only [C_ofNat] using root (T+R)

theorem wr_degree {p q : ℤ[X]} {T R : ℕ} (hp : p.natDegree ≤ T) (hq : q.natDegree ≤ R)
    (ht : 0 < T) (hr : 0 < R) : (wr p q).natDegree ≤ T+R := by
  have h₁ : (derivative p*q-p*derivative q).natDegree ≤ T+R-1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_mul_le_of_le (natDegree_derivative_le p) hq).trans (by omega)
    · exact (natDegree_mul_le_of_le hp (natDegree_derivative_le q)).trans (by omega)
  have h₂ : (2*(1+4*X) : ℤ[X]).natDegree ≤ 1 := by
    simpa only [zero_add] using natDegree_mul_le_of_le (natDegree_ofNat 2).le
      (natDegree_add_le_of_degree_le (natDegree_one.trans_le (Nat.zero_le 1))
        (natDegree_mul_le_of_le (natDegree_ofNat 4).le natDegree_X_le))
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact (natDegree_mul_le_of_le h₂ h₁).trans (by omega)
  · exact (natDegree_mul_le_of_le (natDegree_ofNat 4).le
      (natDegree_mul_le_of_le hp hq)).trans (by omega)

theorem lead_deriv {p : ℤ[X]} {T : ℕ} (ht : 0 < T) :
    (derivative p).coeff (T-1) = p.coeff T * T := by
  rw [coeff_derivative, Nat.sub_add_cancel ht, ← Nat.cast_succ, show (T-1).succ=T by omega]

theorem wr_coeff {p q : ℤ[X]} {T R : ℕ} (hp : p.natDegree ≤ T) (hq : q.natDegree ≤ R)
    (ht : 0 < T) (hr : 0 < R) : (wr p q).coeff (T+R) =
    -4*(2*(R:ℤ)-2*T+1)*p.coeff T*q.coeff R := by
  have hd : (derivative p).natDegree ≤ T-1 := (natDegree_derivative_le p).trans (by omega)
  have hd' : (derivative q).natDegree ≤ R-1 := (natDegree_derivative_le q).trans (by omega)
  have h₁ : (derivative p*q-p*derivative q).natDegree ≤ T+R-1 := by
    apply (natDegree_sub_le _ _).trans
    exact max_le ((natDegree_mul_le_of_le hd hq).trans (by omega))
      ((natDegree_mul_le_of_le hp hd').trans (by omega))
  have h₂ : (2*(1+4*X) : ℤ[X]).natDegree ≤ 1 := by
    simpa only [zero_add] using natDegree_mul_le_of_le (natDegree_ofNat 2).le
      (natDegree_add_le_of_degree_le (natDegree_one.trans_le (Nat.zero_le 1))
        (natDegree_mul_le_of_le (natDegree_ofNat 4).le natDegree_X_le))
  have e := coeff_mul_add_eq_of_natDegree_le h₂ h₁
  rw [show 1+(T+R-1)=T+R by omega] at e
  rw [wr,coeff_sub,e,coeff_sub,coeff_ofNat_mul,coeff_add,coeff_one,coeff_ofNat_mul,coeff_X,
    coeff_ofNat_mul,coeff_mul_add_eq_of_natDegree_le hp hq,show T+R-1=T-1+R by omega,
    coeff_mul_add_eq_of_natDegree_le hd hq,show T-1+R=T+(R-1) by omega,
    coeff_mul_add_eq_of_natDegree_le hp hd',lead_deriv ht,lead_deriv hr]
  norm_num
  ring

def amplitude (T R : ℕ) : ℤ :=
  (-1)^(T+R) * (2*(R:ℤ)-2*T+1) * scaled (R+1) T * scaled T R

theorem wr_identity {T R : ℕ} (ht : 0 < T) (hr : 0 < R) :
    wr (P T R) (Q T R) = C (-4 * amplitude T R) * (-X)^(T+R) := by
  have hp : (P T R).natDegree ≤ T := deg_A _ _ _
  have hq : (Q T R).natDegree ≤ R := deg_A _ _ _
  have hz : (P T R).coeff T = scaled (R+1) T := by simp [P,coeff_A]
  have hz' : (Q T R).coeff R = scaled T R := by simp [Q,coeff_A]
  rw [neg_pow,←mul_assoc,show (-1 : ℤ[X])^(T+R) = C ((-1:ℤ)^(T+R)) by simp,
      ←map_mul]
  ext j
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy j (T+R) with h|h|h
  · rw [if_neg h.ne]; exact X_pow_dvd_iff.mp (wr_dvd T R) _ h
  · subst j
    rw [if_pos rfl,wr_coeff hp hq ht hr,hz,hz',amplitude]
    have hu : (-1:ℤ)^(T+R) * (-1)^(T+R) = 1 := by rw [←mul_pow]; simp
    linear_combination 4 * (2*(R:ℤ)-2*T+1) * scaled (R+1) T * scaled T R * hu
  · rw [if_neg h.ne']
    exact coeff_eq_zero_of_natDegree_lt ((wr_degree hp hq ht hr).trans_lt h)

end
end FourOnes.BB
end

section
namespace FourOnes.BB
open FourOnes.Pade FourOnes.Pade.Polynomials

theorem scaled_next (s j : ℕ) :
    ((j:ℤ)+1) * scaled (s+1) (j+1) = 2*(2*(s:ℤ)+1)*scaled s j := by
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [scaled_cast, scaled_cast,←falling_choose,←falling_choose]
  have h : fallingBinom (((s+1:ℕ):ℚ)-1/2) (j+1) * (j+1:ℚ) =
      ((s:ℚ)+1/2) * fallingBinom ((s:ℚ)-1/2) j := by
    unfold fallingBinom
    rw [Finset.prod_range_succ',Nat.factorial_succ]
    push_cast
    simp only [show ∀ i : ℕ, (s:ℚ)+1-1/2-(i+1) = (s:ℚ)-1/2-i by intro; ring]
    field_simp
    ring
  rw [pow_succ]
  linear_combination 4*4^j*h

theorem amplitude_eq {T R : ℕ} (h : T ≤ R) :
    amplitude T R = (2*(R:ℤ)+1)*T.centralBinom*R.centralBinom := by
  induction T generalizing R with
  | zero =>
    have h1 : scaled (R+1) 0 = 1 := by
      apply Int.cast_injective (α:=ℚ)
      rw [scaled_cast, Ring.choose_zero_right,pow_zero,one_mul,Int.cast_one]
    have h2 : scaled 0 R = (-1:ℤ)^R * R.centralBinom := by
      apply Int.cast_injective (α:=ℚ)
      rw [scaled_cast, ←falling_choose,Nat.cast_zero,zero_sub,← neg_div,falling_central]
      push_cast
      rfl
    rw [amplitude,h1,h2,Nat.cast_zero,zero_add]
    rw [show Nat.centralBinom 0 = 1 by decide, Nat.cast_one]
    have hu : (-1:ℤ)^R * (-1)^R = 1 := by rw [←mul_pow]; simp
    linear_combination (2*(R:ℤ)+1) * R.centralBinom * hu
  | succ T ih =>
    cases R with
    | zero => omega
    | succ R =>
      have step : (((T:ℤ)+1)*((R:ℤ)+1)) * amplitude (T+1) (R+1) =
          4*(2*(R:ℤ)+3)*(2*(T:ℤ)+1)*amplitude T R := by
        rw [amplitude,amplitude,Nat.cast_add,Nat.cast_add,Nat.cast_one,
          show T+1+(R+1)=T+R+2 by omega,pow_add]
        calc
          _ = (-1:ℤ)^(T+R) * (2*(R:ℤ)-2*T+1) *
                (((T:ℤ)+1)*scaled (R+1+1) (T+1)) * (((R:ℤ)+1)*scaled (T+1) (R+1)) := by ring
          _ = _ := by rw [scaled_next,scaled_next,Nat.cast_add,Nat.cast_one]; ring
      apply mul_left_cancel₀ (by positivity : (((T:ℤ)+1)*((R:ℤ)+1)) ≠ 0)
      rw [step,ih (by omega)]
      have hs (s : ℕ) : ((s:ℤ)+1)* (s+1).centralBinom = 2*(2*(s:ℤ)+1)*s.centralBinom := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ s
      calc
        _ = (2*(R:ℤ)+3) * (((T:ℤ)+1)* (T+1).centralBinom) *
            (((R:ℤ)+1)* (R+1).centralBinom) := by rw [hs,hs];ring
        _ = _ := by rw [Nat.cast_add,Nat.cast_one];ring

theorem amplitude_bound {T R : ℕ} (h : T ≤ R) :
    0 < amplitude T R ∧ amplitude T R ≤ (2*(R:ℤ)+1) * 4^(T+R) := by
  rw [amplitude_eq h, mul_assoc,pow_add]
  refine ⟨by have := Nat.centralBinom_pos T; have := Nat.centralBinom_pos R; positivity, ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast Nat.mul_le_mul (Nat.centralBinom_le_four_pow T) (Nat.centralBinom_le_four_pow R)

end FourOnes.BB
end

section
namespace FourOnes.BB
open FourOnes.Pade FourOnes.Pade.Polynomials Polynomial Finset
noncomputable section

def val (p : ℤ[X]) (z : ℝ) := (p.map (Int.castRingHom ℝ)).eval z

theorem vand_real (x y : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), Ring.choose x k * Ring.choose y (n-k)) =
      Ring.choose (x+y) n := by
  rw [Ring.add_choose_eq n (Commute.all x y),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Ring.choose x i * Ring.choose y j)]

theorem moment (x y : ℝ) {n j : ℕ} (hj : j ≤ n) :
    (∑ k ∈ range (n+1), Ring.choose x k * Ring.choose y (n-k) * (k.choose j : ℝ)) =
      Ring.choose x j * Ring.choose (x+y-j) (n-j) := by
  rw [←sum_range_add_sum_Ico _ (by omega : j ≤ n+1), sum_eq_zero (by
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk),Nat.cast_zero,mul_zero]),
    zero_add,sum_Ico_eq_sum_range,show n+1-j=n-j+1 by omega,
    show x+y-j=x-j+y by ring,←vand_real,mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs := Ring.choose_smul_choose x (n:=j+k) (k:=j) (by omega)
  rw [nsmul_eq_mul,Nat.add_sub_cancel_left] at hs
  rw [show n-(j+k)=n-j-k by omega]
  linear_combination Ring.choose y (n-j-k)*hs

theorem mix (x y z : ℝ) (n : ℕ) :
    (∑ k ∈ range (n+1), Ring.choose x k * Ring.choose y (n-k) * (1+z)^k) =
    ∑ j ∈ range (n+1), Ring.choose x j * Ring.choose (x+y-j) (n-j) * z^j := by
  have h (k : ℕ) (hk : k ∈ range (n+1)) :
      (1+z)^k = ∑ j ∈ range (n+1), (k.choose j:ℝ) * z^j := by
    rw [add_comm,add_pow]
    simp only [one_pow,mul_one]
    rw [← sum_subset (f:=fun j => (k.choose j:ℝ)*z^j)
      (range_mono (by have := mem_range.mp hk; omega : k+1 ≤ n+1)) (by
        intro j _ hj
        rw [mem_range] at hj
        rw [Nat.choose_eq_zero_of_lt (by omega : k<j),Nat.cast_zero,zero_mul])]
    apply sum_congr rfl
    intro j _
    exact mul_comm _ _
  calc
    _ = ∑ k ∈ range (n+1), ∑ j ∈ range (n+1),
        Ring.choose x k * Ring.choose y (n-k) * (k.choose j : ℝ) * z^j := by
      apply sum_congr rfl
      intro k hk
      rw [h k hk,mul_sum]
      exact sum_congr rfl (fun _ _ => (mul_assoc _ _ _).symm)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      rw [←sum_mul,moment _ _ (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem scaled_real (s j : ℕ) :
    (scaled s j : ℝ) = Ring.choose ((s:ℝ)-1/2) j * 4^j := by
  have h := congrArg (Rat.castHom ℝ) (scaled_cast s j)
  rw [map_mul,Ring.map_choose,map_pow] at h
  simpa using h

theorem val_P (T R : ℕ) (z : ℝ) : val (P T R) z =
    ∑ k ∈ range (T+1), Ring.choose ((R:ℝ)+1/2) k *
        Ring.choose ((T:ℝ)-1/2) (T-k) * (1+4*z)^k := by
  rw [mix,val,eval_map,P,A,eval₂_finsetSum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_mul,Int.coe_castRingHom]
  dsimp only
  rw [
      Int.cast_natCast,scaled_real,Nat.cast_succ,
      show (R:ℝ)+1-1/2=R+1/2 by ring,
      show (R:ℝ)+1/2+(T-1/2)-j=((T+R-j:ℕ):ℝ) by
        rw [Nat.cast_sub (by omega : j ≤ T+R),Nat.cast_add]; ring,
      Ring.choose_natCast,show (T+R-j).choose (T-j)=(T+R-j).choose R by
        rw [←Nat.choose_symm (by omega : R ≤ T+R-j),show T+R-j-R=T-j by omega],
      mul_pow]
  ring

theorem half_nonneg {s j : ℕ} (hj : j ≤ s) :
    0 ≤ Ring.choose ((s:ℝ)-1/2) j := by
  have h : 0 ≤ Ring.choose ((s:ℚ)-1/2) j := by
    rw [←falling_choose,fallingBinom]
    apply div_nonneg _ (by positivity)
    apply prod_nonneg
    intro i hi
    have h' : (i:ℚ)+1 ≤ s := by exact_mod_cast (show i+1 ≤ s by have := mem_range.mp hi; omega)
    linarith
  have h' : (0:ℝ) ≤ (Rat.castHom ℝ) (Ring.choose ((s:ℚ)-1/2) j) := by
    simpa using h
  rw [Ring.map_choose] at h'
  simpa using h'

theorem val_bound {T R : ℕ} (h : T ≤ R) {z : ℝ} (hz : 0 ≤ 1+4*z) (hz' : z ≤ 0) :
    ((T+R).choose T : ℝ) * (1+4*z)^T ≤ val (P T R) z ∧
    val (P T R) z ≤ ((T+R).choose T : ℝ) := by
  have hn (k : ℕ) (hk : k ∈ range (T+1)) :
      0 ≤ Ring.choose ((R:ℝ)+1/2) k * Ring.choose ((T:ℝ)-1/2) (T-k) := by
    rw [show (R:ℝ)+1/2=((R+1:ℕ):ℝ)-1/2 by push_cast;ring]
    have := mem_range.mp hk
    exact mul_nonneg (half_nonneg (by omega)) (half_nonneg (by omega))
  have hv := vand_real ((R:ℝ)+1/2) ((T:ℝ)-1/2) T
  rw [show (R:ℝ)+1/2+(T-1/2)=((T+R:ℕ):ℝ) by push_cast;ring,
      Ring.choose_natCast] at hv
  rw [val_P,←hv,sum_mul]
  constructor
  · apply sum_le_sum
    intro k hk
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz (by linarith) (Nat.le_of_lt_succ (mem_range.mp hk))) (hn k hk)
  · apply sum_le_sum
    intro k hk
    exact mul_le_of_le_one_right (hn k hk) (pow_le_one₀ hz (by linarith))

theorem val_origin (T R : ℕ) :
    val (P T R) 0 = ((T+R).choose T : ℝ) ∧
    val (Q T R) 0 = ((T+R).choose T : ℝ) := by
  have h (p : ℤ[X]) : val p 0 = (p.coeff 0 : ℝ) := by
    rw [val,←coeff_zero_eq_eval_zero,coeff_map]
    rfl
  rw [h,h]
  have hs (s : ℕ) : scaled s 0 = 1 := by
    apply Int.cast_injective (α:=ℚ)
    rw [scaled_cast, Ring.choose_zero_right,pow_zero,one_mul,Int.cast_one]
  have ht := Nat.choose_symm (show T ≤ T+R by omega)
  rw [Nat.add_sub_cancel_left] at ht
  simp [P,Q,coeff_A,hs,ht,Nat.add_comm R T]

end
end FourOnes.BB
end

/-! ## A real error bound -/

section
namespace FourOnes.BB
open FourOnes.Pade.Polynomials Polynomial Real
noncomputable section

theorem val_deriv (p : ℤ[X]) (x : ℝ) :
    HasDerivAt (val p) (val (derivative p) x) x := by
  unfold val
  rw [←derivative_map]
  exact Polynomial.hasDerivAt _ _

theorem val_wr {T R : ℕ} (ht : 0 < T) (hr : 0 < R) (x : ℝ) :
    2*(1+4*x)*(val (derivative (P T R)) x * val (Q T R) x -
      val (P T R) x * val (derivative (Q T R)) x) - 4*(val (P T R) x * val (Q T R) x) =
      -4*(amplitude T R:ℝ)*(-x)^(T+R) := by
  have h := congrArg (fun p => val p x) (wr_identity ht hr)
  simpa only [val,wr,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_ofNat,Polynomial.map_X,Polynomial.map_one,Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_neg,eval_sub,eval_add,eval_mul,eval_ofNat,
    eval_X,eval_one,eval_C,eval_pow,eval_neg,Int.coe_castRingHom,Int.cast_mul,Int.cast_neg,
    Int.cast_ofNat] using h

def ratio (T R : ℕ) (x : ℝ) := √(1+4*x) * val (Q T R) x / val (P T R) x

theorem ratio_deriv {T R : ℕ} (ht : 0 < T) (hr : 0 < R)
    {x : ℝ} (hx : 0 < 1+4*x) (hp : 0 < val (P T R) x) :
    HasDerivAt (ratio T R)
      (2*(amplitude T R:ℝ)*(-x)^(T+R) / (√(1+4*x) * (val (P T R) x)^2)) x := by
  have h : HasDerivAt (fun x : ℝ => 1+4*x) 4 x := by
    simpa using (((hasDerivAt_id' x).const_mul (4:ℝ)).const_add 1)
  have hs := h.sqrt hx.ne'
  have hv := ((hs.mul (val_deriv (Q T R) x)).div (val_deriv (P T R) x) hp.ne')
  convert hv using 1 <;> try rfl
  try simp only [Pi.mul_apply]
  have hsp := Real.sqrt_pos.mpr hx
  field_simp
  rw [mul_comm x 4,Real.sq_sqrt hx.le]
  congr 1
  linear_combination val_wr ht hr x

theorem ratio_origin (T R : ℕ) : ratio T R 0 = 1 := by
  have hn : 0 < ((T+R).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ T+R)
  rw [ratio,(val_origin T R).1,(val_origin T R).2,mul_zero,add_zero,
    Real.sqrt_one,one_mul,div_self hn.ne']

theorem ratio_mvt {T R : ℕ} (ht : 0 < T) (htr : T ≤ R)
    {z : ℝ} (hz : 0 < 1+4*z) (hz' : z < 0) :
    ∃ x ∈ Set.Ioo z 0, 1 - ratio T R z =
      2*(amplitude T R:ℝ)*(-x)^(T+R)*(-z) / (√(1+4*x) * (val (P T R) x)^2) := by
  have hd (x : ℝ) (hx : x ∈ Set.Icc z 0) :
      HasDerivAt (ratio T R)
      (2*(amplitude T R:ℝ)*(-x)^(T+R) / (√(1+4*x) * (val (P T R) x)^2)) x := by
    have hp : 0 < 1+4*x := by linarith [hx.1]
    have hn : 0 < ((T+R).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ T+R)
    exact ratio_deriv ht (ht.trans_le htr) hp
      ((mul_pos hn (pow_pos hp T)).trans_le (val_bound htr hp.le hx.2).1)
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (ratio T R) hz'
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
  rw [(hd x (Set.Ioo_subset_Icc_self hx)).deriv,ratio_origin, zero_sub] at he
  exact ⟨x,hx,by rw [mul_div_right_comm,he,div_mul_cancel₀ _ (by linarith : -z ≠ 0)]⟩

def z₀ : ℝ := -7/131072

theorem z₀_neg : z₀ < 0 := by norm_num [z₀]
theorem z₀_pos : 0 < 1+4*z₀ := by norm_num [z₀]

theorem base181 (m : ℕ) :
    Real.sqrt (2^(2*m+15)) * Real.sqrt (1+4*z₀) = 181*(2:ℝ)^m := by
  rw [←Real.sqrt_mul (by positivity),
      show (2:ℝ)^(2*m+15)*(1+4*z₀) = (181*2^m)^2 by
        rw [pow_add,Nat.mul_comm 2 m,pow_mul]
        unfold z₀
        ring, Real.sqrt_sq (by positivity)]

def ratioError (T R : ℕ) (z : ℝ) :=
  2*(2*(R:ℝ)+1)*4^(T+R)*(-z)^(T+R+1) /
   (√(1+4*z) * (((T+R).choose T : ℝ) * (1+4*z)^T)^2)

theorem ratio_error {T R : ℕ} (ht : 0 < T) (htr : T ≤ R)
    {z : ℝ} (hz : 0 < 1+4*z) (hz' : z < 0) :
    0 < 1 - ratio T R z ∧ 1 - ratio T R z ≤ ratioError T R z := by
  obtain ⟨x,hx,he⟩ := ratio_mvt ht htr hz hz'
  have hp : 0 < 1+4*x := by linarith [hx.1]
  have hn : 0 < ((T+R).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ T+R)
  have hp' : ((T+R).choose T : ℝ) * (1+4*z)^T ≤ val (P T R) x := by
    apply le_trans _ (val_bound htr hp.le hx.2.le).1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le (by linarith [hx.1]) _) hn.le
  have hv : 0 < val (P T R) x := (mul_pos hn (pow_pos hz T)).trans_le hp'
  have ha : (0:ℝ) < amplitude T R := by exact_mod_cast (amplitude_bound htr).1
  have hu : (amplitude T R:ℝ) ≤ (2*(R:ℝ)+1)*4^(T+R) := by exact_mod_cast (amplitude_bound htr).2
  have hx' : 0 < -x := neg_pos.mpr hx.2
  have hz'' : 0 < -z := neg_pos.mpr hz'
  rw [he,ratioError]
  refine ⟨by positivity,?_⟩
  rw [pow_succ _ (T+R), ← mul_assoc, mul_assoc 2 (2*(R:ℝ)+1)]
  gcongr <;> linarith [hx.1]

theorem linear_bound {T R m x d : ℕ} (ht : 0 < T) (htr : T ≤ R)
    (hd : 0 < d) (hx : x^2 = 2^(2*m+15)+d) :
    let y := Real.sqrt (2^(2*m+15))
    let l := (x:ℝ) * val (P T R) z₀ - 181*2^m * val (Q T R) z₀
    0 < l ∧ l < ((T+R).choose T : ℝ) * (d/y + y * ratioError T R z₀) := by
  intro y l
  have hy : 0 < y := by unfold y; positivity
  have hp : 0 < val (P T R) z₀ := by
    have hn : 0 < ((T+R).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ T+R)
    exact (mul_pos hn (pow_pos z₀_pos T)).trans_le (val_bound htr z₀_pos.le z₀_neg.le).1
  have he : (x:ℝ)^2 = y^2 + d := by
    rw [show y^2 = (2:ℝ)^(2*m+15) from Real.sq_sqrt (by positivity)]
    exact_mod_cast hx
  have hd' : (0:ℝ) < d := by positivity
  have hxy : 0 < (x:ℝ)-y := by nlinarith [Nat.cast_nonneg (α:=ℝ) x]
  have hxy' : (x:ℝ)-y < d/y := by
    rw [lt_div_iff₀ hy]
    nlinarith [mul_pos hxy (by linarith : 0 < (x:ℝ))]
  obtain ⟨ho,hu⟩ := ratio_error ht htr z₀_pos z₀_neg
  have hpos := add_pos hxy (mul_pos hy ho)
  have heq : l = val (P T R) z₀ * ((x:ℝ)-y + y*(1-ratio T R z₀)) := by
    unfold l ratio
    rw [←base181, show √(2^(2*m+15))=y by rfl]
    field_simp
    ring
  rw [heq]
  refine ⟨mul_pos hp hpos,?_⟩
  exact lt_of_lt_of_le
    (mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hxy' (mul_le_mul_of_nonneg_left hu hy.le)) hp)
    (mul_le_mul_of_nonneg_right (val_bound htr z₀_pos.le z₀_neg.le).2
      (add_nonneg (by positivity) (mul_nonneg hy.le (ho.le.trans hu))))

end
end FourOnes.BB
end

section
namespace FourOnes.BB
open FourOnes.Pade.Polynomials Polynomial Finset

theorem scaled_val {p : ℤ[X]} {n b Ω : ℕ} (hd : p.natDegree ≤ n) (hb : 17*n ≤ b)
    (hp : ∀ j, (Ω:ℤ) ∣ p.coeff j) :
    ∃ u : ℤ, (2:ℝ)^b * val p (-7/131072) = (Ω:ℝ) * (u:ℝ) := by
  let v : ℤ := ∑ j ∈ range (n+1), p.coeff j * (-7:ℤ)^j * 2^(b-17*j)
  have hv : (Ω:ℤ) ∣ v := dvd_sum fun j _ =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hp j) _) _
  suffices h : (2:ℝ)^b * val p (-7/131072) = (v:ℝ) by
    obtain ⟨u,hu⟩ := hv
    exact ⟨u,by rw [h,hu,Int.cast_mul,Int.cast_natCast]⟩
  have he : (p.map (Int.castRingHom ℝ)).natDegree < n+1 :=
    Nat.lt_succ_of_le (natDegree_map_le.trans hd)
  unfold val v
  rw [eval_eq_sum_range' he,mul_sum,Int.cast_sum]
  apply sum_congr rfl
  intro j hj
  have h₁ : 17*j ≤ b := (Nat.mul_le_mul_left 17 (Nat.le_of_lt_succ (mem_range.mp hj))).trans hb
  have h₂ : (2:ℝ)^b = 2^(b-17*j)*((2:ℝ)^17)^j := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel h₁]
  rw [coeff_map,Int.coe_castRingHom,Int.cast_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_ofNat,Int.cast_pow,Int.cast_ofNat,h₂]
  calc
    _ = (p.coeff j:ℝ) * ((2:ℝ)^17 * (-7/131072))^j * 2^(b-17*j) := by
      rw [mul_pow]
      ring
    _ = _ := by rw [show (2:ℝ)^17 * (-7/131072) = -7 by norm_num]

theorem scaled_linear_at {x m T R : ℕ} {Ω : ℕ} (hm : 17*R ≤ m+17*T)
    (hp : ∀ j, (Ω:ℤ) ∣ (P T R).coeff j) (hq : ∀ j, (Ω:ℤ) ∣ (Q T R).coeff j) :
    ∃ u : ℤ, 2^(17*T) * ((x:ℝ) * val (P T R) (-7/131072) -
      181*2^m * val (Q T R) (-7/131072)) = (Ω:ℝ) * (u:ℝ) := by
  obtain ⟨v,hv⟩ := scaled_val (p:=P T R) (deg_A T R (R+1)) le_rfl hp
  obtain ⟨w,hw⟩ := scaled_val (p:=Q T R) (deg_A R T T) hm hq
  refine ⟨(x:ℤ)*v-181*w, ?_⟩
  rw [pow_add] at hw
  push_cast
  linear_combination (x:ℝ)*hv - 181*hw

end FourOnes.BB

namespace FourOnes.BB
open FourOnes.Pade.Polynomials

theorem scaled_linear {x m T R : ℕ} {Ω : ℕ} (hm : 17*R ≤ m+17*T)
    (hp : ∀ j, (Ω:ℤ) ∣ (P T R).coeff j) (hq : ∀ j, (Ω:ℤ) ∣ (Q T R).coeff j) :
    ∃ u : ℤ, 2^(17*T) * ((x:ℝ) * val (P T R) z₀ - 181*2^m * val (Q T R) z₀)
      = (Ω:ℝ) * (u:ℝ) :=
  by unfold z₀; exact scaled_linear_at (x:=x) hm hp hq

end FourOnes.BB
end

/-! ## A logarithmic estimate with a common divisor -/

section
namespace FourOnes.BB
open FourOnes.Pade.Polynomials Real
noncomputable section

private theorem lg2 : logb 2 2 = 1 := logb_self_eq_one (by norm_num)
private theorem lg4 : logb 2 4 = 2 := by rw [show (4:ℝ)=2^2 by norm_num, logb_pow, lg2]; norm_num

theorem lg_sqrt {x : ℝ} (h : 0 < x) :
    logb 2 (√x) = logb 2 x / 2 := by
  have hx := logb_pow 2 (√x) 2
  rw [Real.sq_sqrt h.le] at hx
  norm_num at hx
  linarith

theorem lg_z : logb 2 (-z₀) ≤ -14.19 := by
  have h : (7:ℝ)^100 ≤ 2^281 := by exact_mod_cast (by decide +kernel : (7:ℕ)^100 ≤ 2^281)
  have h' := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [logb_pow,logb_pow,lg2] at h'
  rw [show -z₀ = (7:ℝ)/2^17 by norm_num [z₀],
    logb_div (by norm_num) (by positivity),logb_pow,lg2]
  norm_num at h' ⊢
  linarith

theorem lg_w : -0.0004 ≤ logb 2 (1+4*z₀) := by
  have h : (32768:ℝ)^2500 ≤ 2*32761^2500 :=
    by exact_mod_cast (by decide +kernel : (32768:ℕ)^2500 ≤ 2*32761^2500)
  have h' := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) h
  rw [logb_pow,logb_mul (by norm_num) (by positivity),logb_pow,lg2] at h'
  rw [show 1+4*z₀ = (32761:ℝ)/32768 by norm_num [z₀],
    logb_div (by norm_num) (by norm_num)]
  norm_num at h' ⊢
  linarith

theorem lg_Y (m : ℕ) : logb 2 (√(2^(2*m+15))) = (m:ℝ)+7.5 := by
  rw [lg_sqrt (by positivity),logb_pow,lg2]
  push_cast
  ring

theorem error_pos (T R : ℕ) : 0 < ratioError T R z₀ := by
  have hn : 0 < ((T+R).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ T+R)
  have hp := z₀_pos
  have hz := neg_pos.mpr z₀_neg
  unfold ratioError
  positivity

theorem lg_error (T R : ℕ) :
    logb 2 (ratioError T R z₀) ≤
      logb 2 (2*(R:ℝ)+1) - 12.19*(T+R:ℝ) - 13 + 0.001*T -
        2*logb 2 ((T+R).choose T : ℝ) := by
  have hn : 0 < ((T+R).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ T+R)
  have hp := z₀_pos
  have hz := neg_pos.mpr z₀_neg
  unfold ratioError
  simp (disch := positivity) only [logb_div,logb_mul,logb_pow,lg2,lg4,lg_sqrt hp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left lg_z (by positivity : (0:ℝ) ≤ T+R+1),
    mul_le_mul_of_nonneg_left lg_w (Nat.cast_nonneg T),lg_w,Nat.cast_nonneg (α:=ℝ) T]

theorem log_bound {T R m x d b Ω : ℕ} (ht : 0 < T) (htr : T ≤ R)
    (hm : 17*R ≤ m+17*T) (hd : 0 < d) (hdb : d < 2^(b+1))
    (hx : x^2 = 2^(2*m+15)+d) (ho : 0 < Ω)
    (hp : ∀ j, (Ω:ℤ) ∣ (P T R).coeff j) (hq : ∀ j, (Ω:ℤ) ∣ (Q T R).coeff j) :
    let l := Real.logb 2 ((T+R).choose T : ℝ)
    Real.logb 2 Ω - 1 < 17*(T:ℝ)+l+b+1-m-7.5 ∨
    Real.logb 2 Ω - 1 < 17*(T:ℝ)+m-5 + Real.logb 2 (2*(R:ℝ)+1) -
      12.19*(T+R:ℝ)-l+0.001*T := by
  dsimp only
  obtain ⟨u,hu⟩ := scaled_linear (x:=x) hm hp hq
  obtain ⟨hl,hb⟩ := linear_bound ht htr hd hx
  have hΩ : (0:ℝ) < Ω := by positivity
  have hup : (0:ℝ) < u := pos_of_mul_pos_right
    (show (0:ℝ) < (Ω:ℝ) * u by rw [←hu]; exact mul_pos (by positivity) hl) hΩ.le
  have hu₁ : (1:ℝ) ≤ u := by exact_mod_cast (show (1:ℤ) ≤ u from Int.cast_pos.mp hup)
  have h₁ := mul_lt_mul_of_pos_left hb (by positivity : (0:ℝ) < 2^(17*T))
  rw [hu] at h₁
  have h := (le_mul_of_one_le_right hΩ.le hu₁).trans_lt h₁
  rw [←mul_assoc,mul_add] at h
  have hs {a b c : ℝ} (h : c < a+b) : c < 2*a ∨ c < 2*b := by by_contra! hz; linarith
  have hn : 0 < ((T+R).choose T:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : T ≤ T+R)
  have hg := error_pos T R
  rcases hs h with he|he
  · left
    have he' := logb_lt_logb (by norm_num : (1:ℝ) < 2) hΩ he
    have hd' := logb_lt_logb (by norm_num : (1:ℝ) < 2) (by positivity : (0:ℝ) < d)
      (by exact_mod_cast hdb : (d:ℝ) < 2^(b+1))
    simp (disch := positivity) only [logb_mul,logb_div,logb_pow,lg2,lg_Y] at he' hd'
    push_cast at he' hd'
    linarith
  · right
    have he' := logb_lt_logb (by norm_num : (1:ℝ) < 2) hΩ he
    simp (disch := positivity) only [logb_mul,logb_pow,lg2,lg_Y] at he'
    push_cast at he'
    linarith only [he',lg_error T R]

end
end FourOnes.BB
end
