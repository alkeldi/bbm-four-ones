import Cubes
import Squares

/-!
# Odd perfect powers with exactly four binary ones

The square and cube proofs give the full list whenever 2 or 3 divides the
exponent. This includes all exponents from 2 to 4. The general results take
the published bound of Bennett, Bugeaud and Mignotte as a hypothesis.
-/

namespace BBM

/-- The odd squares with four binary ones, stated in the same namespace as the cube case. -/
theorem square_classification (x : ℕ) :
    (0 < x ∧ Odd x ∧ (Nat.digits 2 (x^2)).count 1 = 4) ↔
      x = 13 ∨ x = 15 ∨ x = 47 ∨ x = 111 :=
  FourOnes.classification x

/-- Theorem 2 of Bennett, Bugeaud and Mignotte, *Perfect powers with few binary
digits and related Diophantine problems, II*, p. 526. The positions in this
bound need not be distinct. -/
def ExponentBound : Prop :=
  ∀ i j k y q : ℕ, 0 < i → 0 < j → 0 < k → 0 < y → 0 < q →
    2^i + 2^j + 2^k + 1 = y^q → q ≤ 4

/-- The solutions in (1.3) of Bennett, Bugeaud and Mignotte, with positions
in increasing order. The arguments follow the equation `y^q = 1 + 2^a + 2^b + 2^c`. -/
def Listed (y q a b c : ℕ) : Prop :=
  (q = 2 ∧ ((y, a, b, c) = (13, 3, 5, 7) ∨ (y, a, b, c) = (15, 5, 6, 7) ∨
            (y, a, b, c) = (47, 5, 7, 11) ∨ (y, a, b, c) = (111, 5, 12, 13))) ∨
  (q = 3 ∧ (y, a, b, c) = (3, 1, 3, 4))

private theorem Listed.properties {y q a b c : ℕ} (h : Listed y q a b c) :
    y^q = 1 + 2^a + 2^b + 2^c ∧ Squarefree y ∧ y ≠ 1 := by
  rcases h with ⟨rfl, h | h | h | h⟩ | ⟨rfl, h⟩ <;>
    simp only [Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h <;> decide +kernel

private theorem base_cases {y q a b c : ℕ} (hq : q = 2 ∨ q = 3)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c)
    (h : y^q = 1 + 2^a + 2^b + 2^c) : Listed y q a b c := by
  rcases hq with rfl | rfl
  · have ho : Odd y := by
      rw [← Nat.odd_pow_iff (e := 2) (by decide), h, Nat.odd_iff]
      have even {n : ℕ} (hn : 0 < n) : 2 ∣ 2^n := dvd_pow_self 2 hn.ne'
      have := even ha
      have := even (show 0 < b by omega)
      have := even (show 0 < c by omega)
      omega
    have hy := FourOnes.main y ho.pos ho (by rw [h]; exact FourOnes.four_bits ha hab hbc)
    have recover {i j k : ℕ} (ord : 0 < i ∧ i < j ∧ j < k)
        (value : y^2 = 1 + 2^i + 2^j + 2^k) : a = i ∧ b = j ∧ c = k := by
      simpa only [Prod.mk.injEq] using FourOnes.positions_unique ha hab hbc
        ord.1 ord.2.1 ord.2.2 (h.symm.trans value)
    rcases hy with rfl | rfl | rfl | rfl <;>
      simp [Listed] <;> exact recover (by decide) (by decide)
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := (cube_classification ha hab hbc).mp h
    exact .inr ⟨rfl, rfl⟩

/-- Each listed root is squarefree and greater than one, so it cannot be
a proper power. This handles every multiple of two or three. -/
theorem classification_of_two_or_three_dvd {y q a b c : ℕ}
    (hq : 2 ≤ q) (hd : 2 ∣ q ∨ 3 ∣ q)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) :
    y^q = 1 + 2^a + 2^b + 2^c ↔ Listed y q a b c := by
  refine ⟨fun h => ?_, fun h => h.properties.1⟩
  obtain ⟨r, d, hr, rfl⟩ : ∃ r d, (r = 2 ∨ r = 3) ∧ q = r * d := by
    rcases hd with ⟨d, he⟩ | ⟨d, he⟩
    · exact ⟨2, d, .inl rfl, he⟩
    · exact ⟨3, d, .inr rfl, he⟩
  rw [mul_comm r d, pow_mul] at h
  have hl := base_cases hr ha hab hbc h
  obtain ⟨_, hs, hn⟩ := hl.properties
  have hy : y ≠ 1 := by rintro rfl; exact hn (one_pow d)
  have hd : d ≠ 0 := by rintro rfl; simp at hq
  have hd1 := ((Nat.squarefree_pow_iff hy hd).mp hs).2
  simpa only [hd1, pow_one, mul_one] using hl

theorem classification_through_four {y q a b c : ℕ}
    (hq : 2 ≤ q) (h4 : q ≤ 4)
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) :
    y^q = 1 + 2^a + 2^b + 2^c ↔ Listed y q a b c :=
  classification_of_two_or_three_dvd hq (by omega) ha hab hbc

/-- The five solutions for arbitrary exponents, given the published exponent bound. -/
theorem classification (bbm : ExponentBound) {y q a b c : ℕ}
    (hq : 2 ≤ q) (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) :
    y^q = 1 + 2^a + 2^b + 2^c ↔ Listed y q a b c := by
  refine ⟨fun h => ?_, fun h => h.properties.1⟩
  have hy : 0 < y := by
    have ht : 0 < y^q := by rw [h]; positivity
    exact Nat.pos_of_ne_zero fun he => (Nat.ne_of_gt ht) (by rw [he, zero_pow (by omega : q ≠ 0)])
  have h4 := bbm c b a y q (by omega) (by omega) ha hy (by omega) (by omega)
  exact (classification_through_four hq h4 ha hab hbc).mp h

/-- The classification in terms of the digit count, with the same published input. -/
theorem odd_power (bbm : ExponentBound) {y q : ℕ} (hq : 2 ≤ q) :
    (Odd (y^q) ∧ (Nat.digits 2 (y^q)).count 1 = 4) ↔
      (q = 2 ∧ (y = 13 ∨ y = 15 ∨ y = 47 ∨ y = 111)) ∨ (q = 3 ∧ y = 3) := by
  constructor
  · rintro ⟨ho, h⟩
    obtain ⟨a, b, c, ha, hab, hbc, he⟩ := FourOnes.positions (l := 1) (Nat.odd_iff.mp ho) h
    have hl := (classification bbm hq ha hab hbc).mp he
    simp only [Listed, Prod.mk.injEq] at hl
    tauto
  · rintro (⟨rfl, rfl | rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> decide +kernel

end BBM

#print axioms BBM.square_classification
#print axioms BBM.cube_classification
#print axioms BBM.classification_of_two_or_three_dvd
#print axioms BBM.classification_through_four
#print axioms BBM.classification
#print axioms BBM.odd_power
