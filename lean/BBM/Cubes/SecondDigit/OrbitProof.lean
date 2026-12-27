import BBM.Cubes.SecondDigit.OrbitCheck

/-! Proof of the kernel checker. Every accepted state gives an Euler
residue in ordinary natural arithmetic. The orbit induction reuses a
checked cycle after an arbitrary checked prefix. -/

namespace BBM.Cubes.SecondDigit

private theorem stepPow_spec (x p n : ℕ) :
    stepPow x p n (x^(n/64)%p) = x^n%p := by
  unfold stepPow
  calc
    _ = ((x^(n/64))^64 * x^(n%64)) % p :=
      ((Nat.ModEq.pow 64 (show x^(n/64)%p ≡ x^(n/64) [MOD p] from
        Nat.mod_mod _ _)).mul_right _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm (n/64), Nat.div_add_mod]

theorem smallPow_spec (x p n : ℕ) : smallPow x p n = x^n%p := by
  have h1 : n / 262144 = (n / 4096) / 64 := by rw [Nat.div_div_eq_div_mul]
  have h2 : n / 4096 = (n / 64) / 64 := by rw [Nat.div_div_eq_div_mul]
  unfold smallPow
  dsimp only
  rw [h1,stepPow_spec,h2,stepPow_spec,stepPow_spec,← Nat.pow_mod]

private theorem code_spec (f : Factor) (u : ℕ) (h : f.code u < 3) :
    (f.a*u+f.b)^((f.p-1)/3)%f.p = f.r^(f.code u)%f.p := by
  unfold Factor.code at *
  rw [← smallPow_spec]
  dsimp only at *
  split
  · rename_i h1
    simpa only [pow_zero] using eq_of_beq h1
  split
  · rename_i h2
    simpa only [pow_one] using eq_of_beq h2
  split
  · rename_i h3
    exact eq_of_beq h3
  · split_ifs at h; contradiction

theorem accept {m x k : ℕ} {ts : List Test} (hm : divides m ts = true)
    (hx : 2^(3^k)%m = x) (h : ts.any (fun t => t.ok x) = true) :
    ∃ t ∈ ts, t.Hit k := by
  obtain ⟨t,ht,hok⟩ := List.any_eq_true.mp h
  unfold Test.ok at hok
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at hok
  unfold divides at hm
  have htdiv := List.all_eq_true.mp hm t ht
  refine ⟨t,ht,fun f => f.code (x^t.d), ?_, hok.2⟩
  intro f hf
  have hd : f.p ∣ m := Nat.dvd_of_mod_eq_zero (eq_of_beq (List.all_eq_true.mp htdiv f hf))
  have hxp : 2^(3^k) ≡ x [MOD f.p] := by
    subst x
    exact (Nat.mod_mod_of_dvd _ hd).symm
  have hv := (((hxp.pow t.d).mul_left f.a).add_right f.b).pow ((f.p-1)/3)
  exact ⟨hok.1 f hf, Eq.trans hv (code_spec f _ (hok.1 f hf))⟩

/-- Starting at x, the checked interval visits n accepted states and ends at y. -/
def Segment (ts : List Test) (m x y n : ℕ) : Prop :=
  ∀ k : ℕ, 2^(3^k)%m = x →
    2^(3^(k+n))%m = y ∧
    ∀ j : ℕ, k ≤ j → j < k+n → ∃ t ∈ ts, t.Hit j

theorem checked {ts : List Test} {m x y n : ℕ} (hm : divides m ts = true)
    (h : run m ts y n x = true) : Segment ts m x y n := by
  induction n generalizing x with
  | zero =>
    rw [run] at h
    intro k hk
    exact ⟨hk.trans (eq_of_beq h),fun j hj hj' => by omega⟩
  | succ n ih =>
    rw [run, Bool.and_eq_true] at h
    intro k hk
    have hnext : 2^(3^(k+1))%m = x^3%m := by
      rw [pow_succ 3, pow_mul, Nat.pow_mod _ 3 m, hk]
    obtain ⟨hend, hall⟩ := ih h.2 (k+1) hnext
    refine ⟨?_, ?_⟩
    · rwa [show k+n.succ = k+1+n by omega]
    · intro j hj hj'
      by_cases he : j = k
      · subst j
        exact accept hm hk h.1
      · exact hall j (by omega) (by omega)

theorem empty (ts : List Test) (m x : ℕ) : Segment ts m x x 0 :=
  fun _ hk => ⟨hk,fun j hj hj' => by omega⟩

theorem Segment.append {ts : List Test} {m x y z n l : ℕ}
    (h : Segment ts m x y n) (g : Segment ts m y z l) : Segment ts m x z (n+l) := by
  intro k hk
  obtain ⟨hy,h1⟩ := h k hk
  obtain ⟨hz,h2⟩ := g (k+n) hy
  refine ⟨by rwa [← Nat.add_assoc], ?_⟩
  intro j hj hj'
  by_cases he : j < k+n
  · exact h1 j hj he
  · exact h2 j (by omega) (by omega)

theorem close {ts : List Test} {m x y n l : ℕ}
    (h0 : 512%m=x) (h1 : Segment ts m x y n) (h2 : Segment ts m y y l)
    (hl : 0 < l) {k : ℕ} (hk : 2 ≤ k) : ∃ t ∈ ts, t.Hit k := by
  have hloop (i : ℕ) : Segment ts m x y (n+l*i) := by
    induction i with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using h1
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.append h2
  have ht : k ≤ l*k := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right k hl
  exact (hloop k 2 h0).2 k hk (by omega)

end BBM.Cubes.SecondDigit
