import Mathlib

/-!
# Positions of the ones in a binary expansion

The definition of `s2` adapts [huddster2000's proposal](https://github.com/lefttosolve2/open-math-agents/pull/347952)
for Left to Solve. The namespace and argument name have changed.
See `third_party/NOTICE.md` for attribution and Apache 2.0 terms.
-/

namespace FourOnes

/-- The number of ones in the binary expansion of a natural number. -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).count 1

private theorem s2_bit (k n : ℕ) : s2 (2^k * (1 + 2*n)) = s2 n + 1 := by
  unfold s2
  rw [Nat.digits_base_pow_mul (by decide) (by omega : 0 < 1 + 2*n),
      List.count_append, List.count_replicate,
      Nat.digits_eq_cons_digits_div (by decide) (by omega : 1 + 2*n ≠ 0),
      show (1 + 2*n)%2 = 1 by omega, List.count_cons_self,
      show (1 + 2*n)/2 = n by omega]
  simp

private theorem lowest_bit {n : ℕ} (hn : n ≠ 0) :
    ∃ i m : ℕ, n = 2^i * (1 + 2*m) := by
  obtain ⟨i, z, hz, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  obtain ⟨m, hm⟩ := hz
  exact ⟨i, m, congrArg (2^i * ·) (by omega : z = 1 + 2*m)⟩

private theorem strip {n k : ℕ} (h : s2 n = k + 1) :
    ∃ i m : ℕ, n = 2^i * (1 + 2*m) ∧ s2 m = k := by
  obtain ⟨i, m, rfl⟩ := lowest_bit (show n ≠ 0 by rintro rfl; simp [s2] at h)
  rw [s2_bit] at h
  exact ⟨i, m, rfl, Nat.succ.inj h⟩

/-- If the low `l` bits represent 1, the next occupied position is at least `l`. -/
theorem positions {n l : ℕ} (hmod : n % 2^l = 1) (h : s2 n = 4) :
    ∃ a b c : ℕ, l ≤ a ∧ a < b ∧ b < c ∧ n = 1 + 2^a + 2^b + 2^c := by
  have hl : l ≠ 0 := by rintro rfl; simp [Nat.mod_one] at hmod
  have ho : n % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd n (dvd_pow_self 2 hl), hmod]
  have hn : n = 1 + 2*(n/2) := by omega
  have ht := s2_bit 0 (n/2)
  rw [pow_zero, one_mul, ← hn, h] at ht
  obtain ⟨i, u, h₁, hu⟩ := strip (show s2 (n/2) = 2 + 1 by omega)
  obtain ⟨j, v, h₂, hv⟩ := strip (k := 1) hu
  obtain ⟨k, z, h₃, hz⟩ := strip (k := 0) hv
  have hz' : z = 0 := by
    by_contra hne
    obtain ⟨s, t, rfl⟩ := lowest_bit hne
    rw [s2_bit] at hz
    omega
  subst z
  have hlo : l ≤ i + 1 := by
    have hc : Nat.Coprime (2^l) (1 + 2*u) :=
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))).pow_left _
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    apply hc.dvd_of_dvd_mul_right
    rw [pow_succ' 2 i, mul_assoc, ← h₁]
    have hd : 2^l ∣ n - n % 2^l := Nat.dvd_sub_mod n
    rwa [hmod, show n - 1 = 2*(n/2) by omega] at hd
  refine ⟨i+1, i+1+(j+1), i+1+(j+1)+(k+1), hlo, by omega, by omega, ?_⟩
  calc
    n = 1 + 2*(n/2) := hn
    _ = _ := by rw [h₁, h₂, h₃]; simp only [pow_add]; ring

theorem four_bits {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    s2 (1 + 2^a + 2^b + 2^c) = 4 := by
  obtain ⟨i,hi⟩ : ∃ i, a = i+1 := ⟨a-1, by omega⟩
  obtain ⟨j,hj⟩ : ∃ j, b = a+j+1 := ⟨b-a-1, by omega⟩
  obtain ⟨l,hl⟩ : ∃ l, c = b+l+1 := ⟨c-b-1, by omega⟩
  have h : 1 + 2^a + 2^b + 2^c =
      2^0 * (1 + 2 * (2^i * (1 + 2 * (2^j * (1 + 2 * (2^l * (1 + 2*0))))))) := by
    rw [hl, hj, hi]
    simp only [pow_add]
    ring
  rw [h, s2_bit, s2_bit, s2_bit, s2_bit]
  decide

private lemma top {x a : ℕ} (h : x < 2^a) : Nat.log 2 (x + 2^a) = a :=
  Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

/-- Read the occupied positions from the highest one downwards. -/
theorem positions_unique {a b c i j k : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hi : 0 < i) (hij : i < j) (hjk : j < k)
    (h : 1 + 2^a + 2^b + 2^c = 1 + 2^i + 2^j + 2^k) : (a, b, c) = (i, j, k) := by
  have step {x m n : ℕ} (hx : x < 2^m) (hmn : m < n) : x + 2^m < 2^n := by
    have hmn' : 2^(m+1) ≤ 2^n := Nat.pow_le_pow_right (by decide) hmn
    rw [pow_succ] at hmn'
    omega
  have h₁ := step (Nat.one_lt_two_pow ha.ne') hab
  have h₂ := step (Nat.one_lt_two_pow hi.ne') hij
  have hc : c = k := by rw [← top (step h₁ hbc), h, top (step h₂ hjk)]
  subst k
  have hh := Nat.add_right_cancel h
  have hb : b = j := by rw [← top h₁, hh, top h₂]
  subst j
  have he : 2^a = 2^i := by omega
  rw [Nat.pow_right_injective (by decide : 2 ≤ 2) he]

end FourOnes
