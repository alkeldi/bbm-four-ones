import BBM.Cubes.SecondDigit.FactorData

/-! Verify the primality of all rational primes used by the second-digit tables. -/

namespace BBM.Cubes.SecondDigit

private def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (p%(n+2) != 0) && trial p n

private theorem trial_ok {p n : ℕ} (h : trial p n = true) :
    ∀ m : ℕ, 2 ≤ m → m ≤ n+1 → ¬ m ∣ p := by
  induction n with
  | zero => intro m hm hm'; omega
  | succ n ih =>
    rw [trial,Bool.and_eq_true,bne_iff_ne] at h
    intro m hm hm'
    by_cases he : m=n+2
    · rw [he]; exact mt Nat.mod_eq_zero_of_dvd h.1
    exact ih h.2 m hm (by omega)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 10000000 in
private theorem checks : ∀ p ∈ primeList,
    2 ≤ p ∧ p < 2530^2 ∧ trial p (min 2528 (p-2)) = true := by
  decide +kernel

theorem primeList_sound : ∀ p ∈ primeList, Nat.Prime p := by
  intro p hp
  obtain ⟨h2,h3,h4⟩ := checks p hp
  have hs : p.sqrt < 2530 := by rw [Nat.sqrt_lt]; exact h3
  have hs2 : p.sqrt < p := Nat.sqrt_lt_self h2
  exact Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm h => trial_ok h4 m hm (by omega)⟩

end BBM.Cubes.SecondDigit
