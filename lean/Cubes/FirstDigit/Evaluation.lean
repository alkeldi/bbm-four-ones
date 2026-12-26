import Cubes.Reciprocity.Exchange
import Cubes.Reciprocity.Factorization

/-!
Finite certificates for cubic symbols. Failure of a search step returns zero,
which is never accepted as a nonzero certificate.
-/
namespace BBM.Transfer.Eisen
local instance : IsDomain E := domain

namespace Euclid

/-- Round the two coordinates of y/x separately. -/
def quotient (x y : E) : E :=
  let n := x.norm
  let z := y * star x
  ⟨(z.re + n / 2) / n, (z.im + n / 2) / n⟩

/-- Divide out the ramified prime while possible, with a finite search limit. -/
def strip : ℕ → E → E × ℕ
  | 0, z => (z,0)
  | fuel+1, z =>
    if (z.re + z.im) % 3 = 0 then
      let a : E := ⟨(2*z.re-z.im)/3,(z.re+z.im)/3⟩
      let u := strip fuel a
      (u.1,u.2+1)
    else (z,0)

def normalize (r : E) : E × ℕ × ℕ :=
  let s := strip 20 r
  let t := s.1
  let j := if t.im%3 = 0 then 0 else if t.re%3 = 0 then 1 else 2
  let a := t * star (w^j)
  (if a.re%3 = 1 then a else -a,j,s.2)

def primary (x : E) : Bool := decide (x.re%3 = 1 ∧ x.im%3 = 0)

def verify (r z : E) (j u : ℕ) : Bool :=
  decide (r = w^j * (1-w)^u * z ∨ r = -(w^j * (1-w)^u * z))

def sym : ℕ → E → E → E
  | 0, _, _ => 0
  | fuel+1, x, y =>
    if primary x then
      if x = 1 then 1 else
        let r := y - x * quotient x y
        if r = 0 then 0 else
          let a := normalize r
          let z := a.1
          let j := a.2.1
          let u := a.2.2
          if primary z && verify r z j u then
            sym fuel z x * ε (j * weight x.norm + u * weight x.re)
          else 0
    else 0

/-- The exchange identity needed by the search, specialized to a primary denominator. -/
def Rule : Prop :=
  ∀ x r z : E, ∀ j u : ℕ, (3:E) ∣ x-1 → (3:E) ∣ z-1 →
    (r = w^j * (1-w)^u * z ∨ r = -(w^j * (1-w)^u * z)) →
    jac x r = jac z x * ε (j * weight x.norm + u * weight x.re)

theorem sym_ok (rule : Rule) (fuel : ℕ) (x y : E) (hne : sym fuel x y ≠ 0) :
    jac x y = sym fuel x y := by
  induction fuel generalizing x y with
  | zero => exact False.elim (hne rfl)
  | succ n ih =>
    rw [sym] at hne ⊢
    split
    next hx =>
      rw [if_pos hx] at hne
      have hx' := prim_iff.mpr (of_decide_eq_true hx)
      split
      next he =>
        subst x
        exact (jac_den hx').congr (one_dvd (y-1)) |>.trans (map_one _)
      next he =>
        rw [if_neg he] at hne
        dsimp only at hne ⊢
        split
        next hz => exact False.elim (hne (if_pos hz))
        next hz =>
          rw [if_neg hz] at hne
          split
          next htest =>
            rw [if_pos htest] at hne
            obtain ⟨hp,hv⟩ := Bool.and_eq_true_iff.mp htest
            have hp' := prim_iff.mpr (of_decide_eq_true hp)
            let r := y - x * quotient x y
            have hr : x ∣ y - r := by unfold r; rw [sub_sub_cancel]; exact dvd_mul_right _ _
            rw [(jac_den hx').congr hr,
              rule x r _ _ _ hx' hp' (of_decide_eq_true hv), ih _ _ (left_ne_zero_of_mul hne)]
          next hf => exact False.elim (hne (if_neg hf))
    next hf => exact False.elim (hne (if_neg hf))

end Euclid

def checked (x y v : E) : Bool := decide (Euclid.sym 32 x y = v ∧ v ≠ 0)

theorem checked_of_rule (rule : Euclid.Rule) {x y v : E} (h : checked x y v = true) :
    jac x y = v := by
  obtain ⟨he,hv⟩ := of_decide_eq_true h
  exact (Euclid.sym_ok rule 32 x y (he.symm ▸ hv)).trans he

/-- Soundness for nonzero symbol evaluations. -/
theorem checked_ok {x y v : E} (h : checked x y v = true) : jac x y = v := by
  refine checked_of_rule ?_ h
  intro x r z j u hx hz hr
  have h0 : Normal x x 0 0 := Or.inl (by simp)
  have he := exchange (jac_den hz) (jac_den hx) (show Normal r z j u from hr) h0
  simpa using he

end BBM.Transfer.Eisen
