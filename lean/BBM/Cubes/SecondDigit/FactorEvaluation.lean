import BBM.Cubes.SecondDigit.PrimeChecks
import BBM.Cubes.SecondDigit.FactorLift

/-! Lift the finite Euler evaluations to the product character on the
primary part of the resultant. An inert factor 64 contributes 1. -/

namespace BBM.Cubes.SecondDigit

open Reciprocity Reciprocity.Eisenstein
local instance : IsDomain E := domain

private theorem denpow {q : E} {f : E →* E} (h : Den q f) (n : ℕ) :
    Den (q^n) (f^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Den.one
  | succ n ih => rw [pow_succ,pow_succ]; exact Den.mul ih h

private theorem list_eval {fs : List Factor} {d k : ℕ} {A B : E} {χ : Factor → ℕ}
    (h : ∀ f ∈ fs, f.Hit d k (χ f)) (hc : ∀ f ∈ fs, f.valid A B = true) :
    ∃ g : E →* E, Den (denProd fs) g ∧
       g (A * (↑((2^(3^k))^d : ℕ) : E) + B) = w^((fs.map fun f => f.mult * χ f).sum) := by
  induction fs with
  | nil => exact ⟨1,by simpa [denProd] using Den.one, by simp⟩
  | cons f fs ih =>
    obtain ⟨g,hg,hg'⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    have hf := hc f (List.mem_cons_self ..)
    have hp : f.p.Prime := by
      rw [Factor.valid,decide_eq_true_eq] at hf
      exact primeList_sound f.p hf.1
    obtain ⟨g₀,h₀,h₁⟩ := Factor.lift (h f (List.mem_cons_self ..)) hf hp
    refine ⟨g₀^f.mult * g, ?_, ?_⟩
    · simpa only [denProd,List.map_cons,List.prod_cons] using Den.mul (denpow h₀ f.mult) hg
    · rw [MonoidHom.mul_apply,MonoidHom.pow_apply,h₁,hg',List.map_cons,List.sum_cons,
          pow_add,pow_mul]
      rw [← pow_mul,← pow_mul,Nat.mul_comm f.mult]

private theorem inert64 {X : E} (hX : ¬ (2:E) ∣ X) :
    ∃ g : E →* E, Den 64 g ∧ g X = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hr : (2:ℕ)%3 = 2 := by decide
  have hne : inert 2 hr X ≠ 0 := by
    rw [Ne, inert_zero hr]; simpa using hX
  have he := four_cube (inert_four hr X) hne
  refine ⟨(inert 2 hr).toMonoidHom^6, ?_, ?_⟩
  · have h := denpow (Den.inertP hr) 6
    rw [show (-(↑(2:ℕ)):E)^6 = 64 by norm_num] at h
    exact h
  · rw [MonoidHom.pow_apply]
    change inert 2 hr X ^ 6 = 1
    rw [show 6 = 3*2 by rfl,pow_mul,he,one_pow]

private theorem odd_arg {A B : E} {d k : ℕ} (hd : d ≠ 0)
    (hb : B.re%2 ≠ 0 ∨ B.im%2 ≠ 0) :
    ¬(2:E) ∣ A * (↑((2^(3^k))^d : ℕ) : E) + B := by
  have hd2 : (2:E) ∣ (↑((2^(3^k))^d : ℕ) : E) := by
    push_cast
    exact dvd_pow (dvd_pow_self _ (by positivity)) hd
  intro h
  have hb2 := (dvd_add_right (dvd_mul_of_dvd_right hd2 A)).mp h
  rw [← show ((2:ℤ):E)=2 by norm_num, cast_dvd] at hb2
  omega

theorem Test.eval {t : Test} {k : ℕ} {A B R₀ : E} (ht : t.Hit k) (hc : t.valid A B R₀) :
    ∃ f : E →* E, Den R₀ f ∧
      f (A * (↑((2^(3^k))^t.d : ℕ) : E) + B) * w^t.K ≠ 0 ∧
      f (A * (↑((2^(3^k))^t.d : ℕ) : E) + B) * w^t.K ≠ 1 := by
  obtain ⟨χ,hχ,hK⟩ := ht
  rw [Test.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  obtain ⟨g,hg,hg'⟩ := list_eval hχ hc.1
  let X := A * (↑((2^(3^k))^t.d : ℕ) : E) + B
  obtain ⟨f,hf,hfg⟩ : ∃ f : E →* E, Den R₀ f ∧ f X = g X := by
    rcases hc.2 with he|⟨he,hd,hb⟩
    · exact ⟨g,he.symm ▸ hg,rfl⟩
    · obtain ⟨g₀,h₀,h₁⟩ := inert64 (odd_arg (k := k) (A := A) hd hb)
      rw [he]
      exact ⟨g₀*g,Den.mul h₀ hg,by rw [MonoidHom.mul_apply,h₁,one_mul]⟩
  refine ⟨f,hf,?_⟩
  change f X * w^t.K ≠ 0 ∧ f X * w^t.K ≠ 1
  rw [hfg,hg',mul_comm,← pow_add]
  constructor
  · apply pow_ne_zero
    decide +kernel
  · intro he
    have hd := orderOf_dvd_of_pow_eq_one he
    rw [orderOf_eq_prime (cube_eq w_poly) (by decide +kernel : w ≠ 1)] at hd
    exact hK (Nat.mod_eq_zero_of_dvd hd)

end BBM.Cubes.SecondDigit
