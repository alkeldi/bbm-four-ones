import BBM.Squares
import BBM.Cubes

/-!
# Odd perfect powers with exactly four binary ones

The square and cube classifications settle every exponent divisible by
two or three. For arbitrary exponents, `BBM.classification` gives the five
ordered solutions and `BBM.four_ones` gives the five values. Both take
the published bound `BBM.ExponentBound` as an explicit hypothesis.
-/

namespace BBM

/-- Each listed root is squarefree and greater than one, so it cannot be
a proper power. This handles every multiple of two or three. -/
theorem classification_of_two_or_three_dvd {y q a b c : ℕ}
    (hq : 2 ≤ q) (hd : 2 ∣ q ∨ 3 ∣ q)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    y^q = 1 + 2^a + 2^b + 2^c ↔ Listed y q a b c := by
  refine ⟨fun h => ?_, fun h => h.properties.1⟩
  obtain ⟨r, d, hr, rfl⟩ : ∃ r d, (r = 2 ∨ r = 3) ∧ q = r * d := by
    rcases hd with ⟨d, he⟩ | ⟨d, he⟩
    · exact ⟨2, d, .inl rfl, he⟩
    · exact ⟨3, d, .inr rfl, he⟩
  rw [mul_comm r d, pow_mul] at h
  have hl : Listed (y^d) r a b c := by
    rcases hr with rfl | rfl
    · exact (square_positions_iff ha hab hbc).mp h
    · exact (cube_positions_iff ha hab hbc).mp h
  obtain ⟨_, hs, hn⟩ := hl.properties
  have hy : y ≠ 1 := by rintro rfl; simp at hn
  have hd : d ≠ 0 := by rintro rfl; simp at hq
  have hd1 := ((Nat.squarefree_pow_iff hy hd).mp hs).2
  simpa only [hd1, pow_one, mul_one] using hl

/-- The cases through the fourth power follow from the square and cube proofs. -/
theorem classification_of_le_four {y q a b c : ℕ}
    (hq : 2 ≤ q) (h4 : q ≤ 4)
    (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    y^q = 1 + 2^a + 2^b + 2^c ↔ Listed y q a b c :=
  classification_of_two_or_three_dvd hq (by omega) ha hab hbc

/-- The five solutions for arbitrary exponents, given the published exponent bound. -/
theorem classification (bbm : ExponentBound) {y q a b c : ℕ}
    (hq : 2 ≤ q) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    y^q = 1 + 2^a + 2^b + 2^c ↔ Listed y q a b c := by
  refine ⟨fun h => ?_, fun h => h.properties.1⟩
  have hy : 0 < y := by
    have ht : 0 < y^q := by rw [h]; positivity
    exact Nat.pos_of_ne_zero fun he => (Nat.ne_of_gt ht) (by rw [he, zero_pow (by omega : q ≠ 0)])
  have h4 := bbm c b a y q (by omega) (by omega) ha hy (by omega) (by omega)
  exact (classification_of_le_four hq h4 ha hab hbc).mp h

/-- The classification for positive, pairwise distinct positions in any order. -/
theorem classification_any_order (bbm : ExponentBound) {y q i j k : ℕ}
    (hq : 2 ≤ q) (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    y^q = 1 + 2^i + 2^j + 2^k ↔
      ∃ a b c, [i, j, k].Perm [a, b, c] ∧ Listed y q a b c := by
  have eq {a b c : ℕ} (hp : [i, j, k].Perm [a, b, c]) :
      1 + 2^i + 2^j + 2^k = 1 + 2^a + 2^b + 2^c := by
    have h := (hp.map (fun t => 2^t : ℕ → ℕ)).sum_eq
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h
    omega
  constructor
  · intro he
    have hp := (List.mergeSort_perm [i, j, k] (fun x y => decide (x ≤ y))).symm
    have hs := List.pairwise_mergeSort' (· ≤ ·) [i, j, k]
    obtain ⟨a, b, c, ht⟩ := List.length_eq_three.mp hp.length_eq.symm
    rw [ht] at hp hs
    have hn := hp.nodup_iff.mp (by simp [hij, hik, hjk])
    have ha := hp.mem_iff.mpr (show a ∈ [a, b, c] by simp)
    simp at hs hn ha
    exact ⟨a, b, c, hp, (classification bbm hq (by omega) (by omega) (by omega)).mp
      (he.trans (eq hp))⟩
  · rintro ⟨a, b, c, hp, hl⟩
    exact hl.properties.1.trans (eq hp).symm

/-- The classification in terms of the digit count, with the same published input. -/
theorem odd_power_iff (bbm : ExponentBound) {y q : ℕ} (hq : 2 ≤ q) :
    (Odd y ∧ binaryWeight (y^q) = 4) ↔
      (q = 2 ∧ (y = 13 ∨ y = 15 ∨ y = 47 ∨ y = 111)) ∨ (q = 3 ∧ y = 3) := by
  constructor
  · intro h
    obtain ⟨a, b, c, ha, hab, hbc, he⟩ := (odd_power_positions_iff (by omega : 0 < q)).mp h
    have hl := (classification bbm hq ha hab hbc).mp he
    simp only [Listed, Prod.mk.injEq] at hl
    tauto
  · rintro (⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel

/-- The five values, with the published exponent bound as the only external input. -/
theorem four_ones (bbm : ExponentBound) (n : ℕ) :
    OddPerfectPower n ∧ binaryWeight n = 4 ↔
      n ∈ ({27, 169, 225, 2209, 12321} : Finset ℕ) := by
  constructor
  · rintro ⟨⟨ho, y, q, _, hq, rfl⟩, hw⟩
    have hy : Odd y := (Nat.odd_pow_iff (by omega : q ≠ 0)).mp ho
    rcases (odd_power_iff bbm hq).mp ⟨hy, hw⟩ with
      ⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨by decide, 3, 3, by decide, by decide, rfl⟩, by decide +kernel⟩
    · exact ⟨⟨by decide, 13, 2, by decide, by decide, rfl⟩, by decide +kernel⟩
    · exact ⟨⟨by decide, 15, 2, by decide, by decide, rfl⟩, by decide +kernel⟩
    · exact ⟨⟨by decide, 47, 2, by decide, by decide, rfl⟩, by decide +kernel⟩
    · exact ⟨⟨by decide, 111, 2, by decide, by decide, rfl⟩, by decide +kernel⟩

end BBM

#print axioms BBM.square_positions_iff
#print axioms BBM.cube_positions_iff
#print axioms BBM.square_iff
#print axioms BBM.cube_iff
#print axioms BBM.classification_of_two_or_three_dvd
#print axioms BBM.classification_of_le_four
#print axioms BBM.classification
#print axioms BBM.classification_any_order
#print axioms BBM.odd_power_iff
#print axioms BBM.four_ones
