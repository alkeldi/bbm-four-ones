import BBM.Squares.Approximation.Series
import BBM.Squares.Approximation.Divisors

/-!
# Finite checks for the coefficient bounds
-/

namespace BBM.Squares

open Pade (fallingBinom falling_choose)

section

namespace Approximation.Series.Grid
open Finset Real MeshLog

def num (v : ℚ) : ℕ := ⌊|v| * 200000⌋₊

abbrev OnGrid (v : ℚ) : Prop := |v| * 200000 = (num v:ℚ) ∧ num v ≤ 1200000

def hCap (v : ℚ) : ℚ :=
  v * ((if 0 ≤ v then hi (num v) else lo (num v) : ℤ) : ℚ) / 100000

abbrev Valid (p q : ℚ) : Prop := OnGrid p ∧ OnGrid (-q) ∧ OnGrid (q-p)

def eCap (p q : ℚ) : ℚ :=
  hCap p + hCap (-q) + hCap (q-p)

def grid (x : ℕ) : ℚ := (x:ℚ)/200000

def ok (r : Window) (y : ℚ) : Bool :=
  decide (Valid r.total y) && (List.range (r.J+1)).all fun j =>
    decide (Valid (y-(r.t-j-r.w j)) (r.w j))

def fCap (r : Window) (y : ℚ) : ℚ :=
  eCap r.total y + ∑ j ∈ range (r.J+1), eCap (y-(r.t-j-r.w j)) (r.w j)

theorem h_bound {v : ℚ} (hv : OnGrid v) :
    entH v ≤ (hCap v:ℝ) := by
  by_cases he : v = 0
  · simp [he,entH,hCap]
  have hp : 0 < num v := by
    have hn : 0 < (num v:ℚ) := by rw [← hv.1]; positivity
    exact_mod_cast hn
  have eq : |(v:ℝ)| = (num v:ℝ)/200000 := by
    rw [eq_div_iff (by norm_num : (200000:ℝ) ≠ 0)]
    exact_mod_cast hv.1
  unfold entH hCap
  rw [eq]
  obtain ⟨hl,hu⟩ := log_interval _ hp hv.2
  split
  · rename_i hn
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hu (by exact_mod_cast hn)
  · rename_i hn
    push_cast
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonpos_left hl (by exact_mod_cast (not_le.mp hn).le)

theorem e_bound {p q : ℚ} (hv : Valid p q) :
    entE p q ≤ (eCap p q:ℝ) := by
  have hn (x : ℚ) : entH (-x) = -entH x := by simp [entH]
  have h1 := h_bound hv.2.1
  have h2 := h_bound hv.2.2
  rw [hn] at h1
  rw [← neg_sub p q,hn,neg_sub] at h2
  unfold entE eCap
  push_cast
  linarith [h_bound hv.1]

theorem f_bound {r : Window} {y : ℚ} (hv : ok r y = true) :
    entF r y ≤ (fCap r y:ℝ) := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hv
  unfold entF fCap
  push_cast
  refine add_le_add (e_bound hv.1) (sum_le_sum ?_)
  intro j hj
  exact e_bound (hv.2 j (mem_range.mp hj))

end Approximation.Series.Grid
end

section
namespace MeshTree

def run (pass : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => pass lo ((lo+hi)/2) hi
  | fuel+1, lo, hi =>
      let x := (lo+hi)/2
      if pass lo x hi then true
      else if lo < hi then run pass fuel lo x && run pass fuel (x+1) hi
      else false

theorem combine_run {p : ℕ → ℕ → ℕ → Bool} {k l r : ℕ}
    (h : l<r) (a : run p k l ((l+r)/2) = true)
    (b : run p k ((l+r)/2+1) r = true) :
    run p (k+1) l r = true := by
  rw [run]
  split
  · rfl
  · simp [a, b]

theorem run_sound {pass : ℕ → ℕ → ℕ → Bool} {fuel lo hi : ℕ}
    (h : run pass fuel lo hi = true) (m : ℕ) (hm : lo ≤ m) (hm' : m ≤ hi) :
    ∃ a x b, lo ≤ a ∧ a ≤ m ∧ m ≤ b ∧ b ≤ hi ∧ a ≤ x ∧ x ≤ b ∧ pass a x b = true := by
  induction fuel generalizing lo hi with
  | zero =>
    exact ⟨lo,(lo+hi)/2,hi,le_rfl,hm,hm',le_rfl,by omega,by omega,h⟩
  | succ fuel ih =>
    rw [run] at h
    split at h
    · rename_i hp
      exact ⟨lo,(lo+hi)/2,hi,le_rfl,hm,hm',le_rfl,by omega,by omega,hp⟩
    split at h
    · rw [Bool.and_eq_true] at h
      obtain ⟨hl,hr⟩ := h
      by_cases hm₀ : m ≤ (lo+hi)/2
      · obtain ⟨a,x,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ih hl hm hm₀
        exact ⟨a,x,b,h₁,h₂,h₃,by omega,h₅,h₆,h₇⟩
      · obtain ⟨a,x,b,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := ih hr (by omega) hm'
        exact ⟨a,x,b,by omega,h₂,h₃,h₄,h₅,h₆,h₇⟩
    · contradiction

theorem chain (f : ℕ → ℝ) {a x b m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : a ≤ m) (hb : m ≤ b) (hx : a ≤ x) (hx' : x ≤ b)
    (step : ∀ i, a ≤ i → i < b → |f (i+1) - f i| ≤ δ) :
    |f m - f x| ≤ (↑(b-a) : ℝ) * δ := by
  have aux : ∀ i j, a ≤ i → i ≤ j → j ≤ b → |f j - f i| ≤ (↑(j-i) : ℝ) * δ := by
    intro i j hi hij hj
    have h := dist_le_Ico_sum_of_dist_le (f := f) (d := fun _ => δ) hij
      (fun hk hk' => by rw [dist_comm, Real.dist_eq]; exact step _ (hi.trans hk) (hk'.trans_le hj))
    rw [dist_comm, Real.dist_eq, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at h
    exact h
  rcases le_total x m with h|h
  · exact (aux x m hx h hb).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ)
  · rw [abs_sub_comm]
    exact (aux m x ha h hx').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ)

end MeshTree
end

section
namespace Approximation.Series.Grid

def pass (i : Fin 5) (a x b : ℕ) : Bool :=
  let r := template i
  let u := fCap r (grid x) + ((b-a:ℕ):ℚ)*0.0012
  ok r (grid x) && ((List.range (r.J+1)).all fun j =>
    decide (grid a ≤ r.t-j-r.w j → u ≤ level i (grid b) (r.t-j))) &&
    decide (grid a ≤ r.total → u ≤ level i (grid b) (r.t-theta i))

def run (i : Fin 5) : Bool := MeshTree.run (pass i) 20 0 600000

end Approximation.Series.Grid
end

section
namespace Approximation.Series.Grid
set_option maxHeartbeats 120000000
set_option maxRecDepth 32000

private def cell0_0 : PLift (MeshTree.run (pass 0) 18 0 150000 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ ?_) ?_)
  all_goals decide +kernel⟩
private def cell0_150001 : PLift (MeshTree.run (pass 0) 16 150001 187500 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ ?_) ?_))
  all_goals decide +kernel⟩
private def cell0_187501 : PLift (MeshTree.run (pass 0) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell0_225001 : PLift (MeshTree.run (pass 0) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell0_300001 : PLift (MeshTree.run (pass 0) 19 300001 600000 = true) := ⟨by decide +kernel⟩
private theorem row0 : run 0 = true :=
  (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell0_0.down
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell0_150001.down
    cell0_187501.down)
    cell0_225001.down))
    cell0_300001.down)

private def cell1_0 : PLift (MeshTree.run (pass 1) 16 0 37500 = true) := ⟨by decide +kernel⟩
private def cell1_37501 : PLift (MeshTree.run (pass 1) 16 37501 75000 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell1_75001 : PLift (MeshTree.run (pass 1) 15 75001 93750 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell1_93751 : PLift (MeshTree.run (pass 1) 15 93751 112500 = true) := ⟨by decide +kernel⟩
private def cell1_112501 : PLift (MeshTree.run (pass 1) 16 112501 150000 = true) := ⟨by decide +kernel⟩
private def cell1_150001 : PLift (MeshTree.run (pass 1) 17 150001 225000 = true) := ⟨by decide +kernel⟩
private def cell1_225001 : PLift (MeshTree.run (pass 1) 15 225001 243750 = true) := ⟨by decide +kernel⟩
private def cell1_243751 : PLift (MeshTree.run (pass 1) 15 243751 262500 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell1_262501 : PLift (MeshTree.run (pass 1) 14 262501 271875 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell1_271876 : PLift (MeshTree.run (pass 1) 14 271876 281250 = true) := ⟨by decide +kernel⟩
private def cell1_281251 : PLift (MeshTree.run (pass 1) 15 281251 300000 = true) := ⟨by decide +kernel⟩
private def cell1_300001 : PLift (MeshTree.run (pass 1) 19 300001 600000 = true) := ⟨by decide +kernel⟩
private theorem row1 : run 1 = true :=
  (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell1_0.down
    cell1_37501.down)
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell1_75001.down
    cell1_93751.down)
    cell1_112501.down))
    (MeshTree.combine_run (by decide) cell1_150001.down
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell1_225001.down
    cell1_243751.down)
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell1_262501.down
    cell1_271876.down)
    cell1_281251.down))))
    cell1_300001.down)

private def cell2_0 : PLift (MeshTree.run (pass 2) 17 0 75000 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell2_75001 : PLift (MeshTree.run (pass 2) 17 75001 150000 = true) := ⟨by decide +kernel⟩
private def cell2_150001 : PLift (MeshTree.run (pass 2) 16 150001 187500 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ ?_) ?_))
  all_goals decide +kernel⟩
private def cell2_187501 : PLift (MeshTree.run (pass 2) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell2_225001 : PLift (MeshTree.run (pass 2) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell2_300001 : PLift (MeshTree.run (pass 2) 16 300001 337500 = true) := ⟨by decide +kernel⟩
private def cell2_337501 : PLift (MeshTree.run (pass 2) 16 337501 375000 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)) ?_)
  all_goals decide +kernel⟩
private def cell2_375001 : PLift (MeshTree.run (pass 2) 17 375001 450000 = true) := ⟨by decide +kernel⟩
private def cell2_450001 : PLift (MeshTree.run (pass 2) 18 450001 600000 = true) := ⟨by decide +kernel⟩
private theorem row2 : run 2 = true :=
  (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell2_0.down
    cell2_75001.down)
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell2_150001.down
    cell2_187501.down)
    cell2_225001.down))
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell2_300001.down
    cell2_337501.down)
    cell2_375001.down)
    cell2_450001.down))

private def cell3_0 : PLift (MeshTree.run (pass 3) 17 0 75000 = true) := ⟨by decide +kernel⟩
private def cell3_75001 : PLift (MeshTree.run (pass 3) 16 75001 112500 = true) := ⟨by decide +kernel⟩
private def cell3_112501 : PLift (MeshTree.run (pass 3) 16 112501 150000 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell3_150001 : PLift (MeshTree.run (pass 3) 14 150001 159375 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)) ?_)
  all_goals decide +kernel⟩
private def cell3_159376 : PLift (MeshTree.run (pass 3) 14 159376 168750 = true) := ⟨by decide +kernel⟩
private def cell3_168751 : PLift (MeshTree.run (pass 3) 15 168751 187500 = true) := ⟨by decide +kernel⟩
private def cell3_187501 : PLift (MeshTree.run (pass 3) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell3_225001 : PLift (MeshTree.run (pass 3) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell3_300001 : PLift (MeshTree.run (pass 3) 16 300001 337500 = true) := ⟨by decide +kernel⟩
private def cell3_337501 : PLift (MeshTree.run (pass 3) 15 337501 356250 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell3_356251 : PLift (MeshTree.run (pass 3) 15 356251 375000 = true) := ⟨by decide +kernel⟩
private def cell3_375001 : PLift (MeshTree.run (pass 3) 17 375001 450000 = true) := ⟨by decide +kernel⟩
private def cell3_450001 : PLift (MeshTree.run (pass 3) 17 450001 525000 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell3_525001 : PLift (MeshTree.run (pass 3) 14 525001 534375 = true) := ⟨by decide +kernel⟩
private def cell3_534376 : PLift (MeshTree.run (pass 3) 14 534376 543750 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)) ?_)
  all_goals decide +kernel⟩
private def cell3_543751 : PLift (MeshTree.run (pass 3) 15 543751 562500 = true) := ⟨by decide +kernel⟩
private def cell3_562501 : PLift (MeshTree.run (pass 3) 16 562501 600000 = true) := ⟨by decide +kernel⟩
private theorem row3 : run 3 = true :=
  (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell3_0.down
    (MeshTree.combine_run (by decide) cell3_75001.down
    cell3_112501.down))
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell3_150001.down
    cell3_159376.down)
    cell3_168751.down)
    cell3_187501.down)
    cell3_225001.down))
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell3_300001.down
    (MeshTree.combine_run (by decide) cell3_337501.down
    cell3_356251.down))
    cell3_375001.down)
    (MeshTree.combine_run (by decide) cell3_450001.down
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell3_525001.down
    cell3_534376.down)
    cell3_543751.down)
    cell3_562501.down))))

private def cell4_0 : PLift (MeshTree.run (pass 4) 17 0 75000 = true) := ⟨by decide +kernel⟩
private def cell4_75001 : PLift (MeshTree.run (pass 4) 16 75001 112500 = true) := ⟨by decide +kernel⟩
private def cell4_112501 : PLift (MeshTree.run (pass 4) 15 112501 131250 = true) := ⟨by decide +kernel⟩
private def cell4_131251 : PLift (MeshTree.run (pass 4) 14 131251 140625 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ ?_)
  all_goals decide +kernel⟩
private def cell4_140626 : PLift (MeshTree.run (pass 4) 13 140626 145313 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ ?_) ?_))
  all_goals decide +kernel⟩
private def cell4_145314 : PLift (MeshTree.run (pass 4) 13 145314 150000 = true) := ⟨by decide +kernel⟩
private def cell4_150001 : PLift (MeshTree.run (pass 4) 14 150001 159375 = true) := ⟨by decide +kernel⟩
private def cell4_159376 : PLift (MeshTree.run (pass 4) 13 159376 164063 = true) := ⟨by decide +kernel⟩
private def cell4_164064 : PLift (MeshTree.run (pass 4) 13 164064 168750 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell4_168751 : PLift (MeshTree.run (pass 4) 15 168751 187500 = true) := ⟨by decide +kernel⟩
private def cell4_187501 : PLift (MeshTree.run (pass 4) 16 187501 225000 = true) := ⟨by decide +kernel⟩
private def cell4_225001 : PLift (MeshTree.run (pass 4) 17 225001 300000 = true) := ⟨by decide +kernel⟩
private def cell4_300001 : PLift (MeshTree.run (pass 4) 16 300001 337500 = true) := ⟨by decide +kernel⟩
private def cell4_337501 : PLift (MeshTree.run (pass 4) 14 337501 346875 = true) := ⟨by decide +kernel⟩
private def cell4_346876 : PLift (MeshTree.run (pass 4) 14 346876 356250 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)) ?_)
  all_goals decide +kernel⟩
private def cell4_356251 : PLift (MeshTree.run (pass 4) 15 356251 375000 = true) := ⟨by decide +kernel⟩
private def cell4_375001 : PLift (MeshTree.run (pass 4) 17 375001 450000 = true) := ⟨by decide +kernel⟩
private def cell4_450001 : PLift (MeshTree.run (pass 4) 17 450001 525000 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_))
  all_goals decide +kernel⟩
private def cell4_525001 : PLift (MeshTree.run (pass 4) 14 525001 534375 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ (MeshTree.combine_run (by decide) ?_ ?_)))
  all_goals decide +kernel⟩
private def cell4_534376 : PLift (MeshTree.run (pass 4) 12 534376 536719 = true) := ⟨by
  refine (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) ?_ ?_) ?_) ?_)
  all_goals decide +kernel⟩
private def cell4_536720 : PLift (MeshTree.run (pass 4) 12 536720 539063 = true) := ⟨by decide +kernel⟩
private def cell4_539064 : PLift (MeshTree.run (pass 4) 13 539064 543750 = true) := ⟨by decide +kernel⟩
private def cell4_543751 : PLift (MeshTree.run (pass 4) 15 543751 562500 = true) := ⟨by decide +kernel⟩
private def cell4_562501 : PLift (MeshTree.run (pass 4) 16 562501 600000 = true) := ⟨by decide +kernel⟩
private theorem row4 : run 4 = true :=
  (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell4_0.down
    (MeshTree.combine_run (by decide) cell4_75001.down
    (MeshTree.combine_run (by decide) cell4_112501.down
    (MeshTree.combine_run (by decide) cell4_131251.down
    (MeshTree.combine_run (by decide) cell4_140626.down
    cell4_145314.down)))))
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell4_150001.down
    (MeshTree.combine_run (by decide) cell4_159376.down
    cell4_164064.down))
    cell4_168751.down)
    cell4_187501.down)
    cell4_225001.down))
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell4_300001.down
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell4_337501.down
    cell4_346876.down)
    cell4_356251.down))
    cell4_375001.down)
    (MeshTree.combine_run (by decide) cell4_450001.down
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell4_525001.down
    (MeshTree.combine_run (by decide) (MeshTree.combine_run (by decide) cell4_534376.down
    cell4_536720.down)
    cell4_539064.down))
    cell4_543751.down)
    cell4_562501.down))))

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 30000 in
theorem computed : ∀ i : Fin 5, run i = true := by
  intro i
  fin_cases i
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4

end Approximation.Series.Grid
end

section
namespace Approximation.Series
open Finset

theorem entF_close (r : Window) (ht : r.total ≤ 9/10) {x y : ℚ}
    (hx : 0 ≤ x) (hx' : x ≤ 3) (hy : 0 ≤ y) (hy' : y ≤ 3)
    (hd : |x-y| ≤ 1/131072) : |entF r x - entF r y| ≤ 0.0012 := by
  have h₀ := entH_close (by rw [abs_le];constructor <;> linarith : |x| ≤ 4)
    (by rw [abs_le];constructor <;> linarith : |y| ≤ 4) hd
  have h₁ := entH_close
    (by rw [abs_le];constructor <;> linarith [total_lo r] : |r.total-x| ≤ 4)
    (by rw [abs_le];constructor <;> linarith [total_lo r] : |r.total-y| ≤ 4)
    (by rw [sub_sub_sub_cancel_left,abs_sub_comm];exact hd)
  have hmain : |entE r.total x - entE r.total y| ≤ 36/131072 := by
    unfold entE
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₀).1,(abs_le.mp h₀).2,(abs_le.mp h₁).1,(abs_le.mp h₁).2]
  have hj (j : ℕ) (h : j ∈ range (r.J+1)) :
      |ax r x j - ax r y j| ≤ 36/131072 := by
    have hj := Nat.le_of_lt_succ (mem_range.mp h)
    have hj' : (j:ℚ) ≤ r.J := by exact_mod_cast hj
    have hw := r.widths j hj
    have hj₀ := Nat.cast_nonneg (α:=ℚ) j
    have hclose (u : ℚ) (hu : 0 ≤ u) (hu' : u ≤ 3) :
        |entH (x-u) - entH (y-u)| ≤ 18/131072 := by
      apply entH_close
      · rw [abs_le];constructor <;> linarith
      · rw [abs_le];constructor <;> linarith
      · rw [sub_sub_sub_cancel_right];exact hd
    have ha := hclose (r.t-j-r.w j) (by linarith [r.last]) (by linarith [r.top])
    have hb := hclose (r.t-j) (by linarith [r.last]) (by linarith [r.top])
    unfold ax entE
    rw [show x-(r.t-j-r.w j)-r.w j=x-(r.t-j) by ring,
      show y-(r.t-j-r.w j)-r.w j=y-(r.t-j) by ring,abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  have he := (abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul (range (r.J+1)) (fun j => |ax r x j - ax r y j|) (36/131072:ℝ) hj)
  rw [card_range,nsmul_eq_mul] at he
  have hr : ((r.J+1:ℕ):ℝ) ≤ 3 := by exact_mod_cast (by have := r.rows;omega : r.J+1 ≤ 3)
  unfold entF
  rw [add_sub_add_comm,← sum_sub_distrib]
  apply (abs_add_le _ _).trans
  change |entE r.total x - entE r.total y| + |∑ j ∈ range (r.J+1), (ax r x j - ax r y j)| ≤ _
  linarith

theorem entF_step (i : Fin 5) (m : ℕ) (hm : m < 600000) :
    |entF (template i) (((m+1:ℕ):ℚ)/200000) - entF (template i) ((m:ℚ)/200000)| ≤
      0.0012 := by
  have hu : (m:ℚ)+1 ≤ 600000 := by exact_mod_cast hm
  refine entF_close _ (table_ranges i).1 (by positivity) ?_ (by positivity) ?_ ?_
  all_goals push_cast
  · linarith
  · linarith
  · rw [abs_le];constructor <;> linarith

end Approximation.Series
end

section
namespace Approximation.Series
open Real Finset
noncomputable section

theorem nat_upper {V : ℚ} {s n : ℕ} (_h : s ≤ n)
    (hp : ∏ i ∈ range s, |V-i| ≤ ∏ i ∈ range s, ((n-i:ℕ):ℚ)) :
    |fallingBinom V s| ≤ (n.choose s:ℚ) := by
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [fallingBinom,abs_div,abs_of_pos hf,abs_prod,div_le_iff₀ hf,mul_comm,← Nat.cast_mul,
    ← Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  exact hp

theorem top_bound {V : ℚ} {s n : ℕ} (hs : (s:ℚ) ≤ V) (hn : V ≤ n) :
    |fallingBinom V s| ≤ (n.choose s:ℚ) := by
  have he : s ≤ n := by exact_mod_cast hs.trans hn
  apply nat_upper he
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro i hi
  have hi' : i ≤ s := (mem_range.mp hi).le
  have hi'' : (i:ℚ) ≤ s := by exact_mod_cast hi'
  rw [Nat.cast_sub (hi'.trans he),abs_le]
  constructor <;> linarith

theorem neg_bound {V : ℚ} {s m : ℕ} (hv : V ≤ 0) (hm : -V ≤ m) :
    |fallingBinom V s| ≤ ((m+s).choose s:ℚ) := by
  apply nat_upper (by omega : s ≤ m+s)
  rw [← prod_range_reflect (fun i => (((m+s)-i:ℕ):ℚ))]
  apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
  intro i hi
  have he := mem_range.mp hi
  rw [show m+s-(s-1-i) = m+(i+1) by omega,abs_le]
  push_cast
  constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) i]

theorem interior_bound {V : ℚ} {s m : ℕ} (h : m ≤ s) (h₁ : V ≤ m) (h₂ : (m:ℚ) < V+1) :
    |fallingBinom V s| ≤ (s.choose m:ℚ)⁻¹ := by
  have hf : (0:ℚ) < s.factorial := by exact_mod_cast Nat.factorial_pos _
  have hc : (0:ℚ) < s.choose m := by exact_mod_cast Nat.pos_of_ne_zero (Nat.choose_ne_zero h)
  have ht : ∏ i ∈ range m, |V-i| ≤ (m.factorial:ℚ) := by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod,
      ← prod_range_reflect (fun i => ((i+1:ℕ):ℚ))]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i hi
    have hi' := mem_range.mp hi
    have hlt : (i:ℚ)+1 ≤ m := by exact_mod_cast hi'
    rw [show m-1-i+1=m-i by omega,Nat.cast_sub hi'.le,abs_le]
    constructor <;> linarith
  have ht' : ∏ i ∈ range (s-m), |V-(m+i:ℕ)| ≤ ((s-m).factorial:ℚ) := by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i _
    rw [abs_le]
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) i]
  rw [fallingBinom,abs_div,abs_of_pos hf,abs_prod,div_le_iff₀ hf,← div_eq_inv_mul,le_div_iff₀ hc]
  have he : ∏ i ∈ range s, |V-i| ≤ (m.factorial:ℚ)*(s-m).factorial := by
    conv_lhs => rw [← Nat.add_sub_of_le h,prod_range_add]
    exact mul_le_mul ht ht' (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  apply (mul_le_mul_of_nonneg_right he hc.le).trans
  rw [mul_comm,← mul_assoc]
  exact le_of_eq (by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h)

theorem entH_neg (x : ℚ) : entH (-x) = -entH x := by simp [entH]
theorem entE_neg (x y : ℚ) : entE (-x) y = entE (x+y) y := by
  rw [entE,entE,entH_neg,add_sub_cancel_right,show -x-y=-(x+y) by ring,entH_neg]
  ring
theorem entE_swap (x y : ℚ) : entE x y = -entE y x := by
  rw [entE,entE,← neg_sub y x,entH_neg]
  ring

theorem log_nat_upper {V : ℚ} {s n : ℕ} (h : s ≤ n)
    (hv : |fallingBinom V s| ≤ (n.choose s:ℚ)) :
    LogLE (fallingBinom V s) (entE n s + logb 2 ((s:ℝ)+1)) := by
  intro hn
  have hm := Rat.cast_mono (K:=ℝ) hv
  push_cast at hm
  have hn' : (fallingBinom V s:ℝ) ≠ 0 := by exact_mod_cast hn
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (abs_pos.mpr hn') hm
  have h₀ : 0 ≤ logb 2 ((s:ℝ)+1) := by
    simpa using logb_le_logb_of_le (by norm_num : (1:ℝ)<2) zero_lt_one
      (by linarith [Nat.cast_nonneg (α:=ℝ) s] : (1:ℝ) ≤ (s:ℝ)+1)
  exact (hl.trans (choose_entropy h).1).trans (le_add_of_nonneg_right h₀)

theorem rounded : Rounded := by
  intro V s
  by_cases h : V ≤ 0
  · let m := ⌈-V⌉₊
    have hm : -V ≤ (m:ℚ) := Nat.le_ceil _
    have hm' : (m:ℚ) < -V+1 := Nat.ceil_lt_add_one (by linarith)
    refine ⟨-(m:ℚ),by rw [abs_le];constructor <;> linarith,?_⟩
    rw [entE_neg,← Nat.cast_add]
    exact log_nat_upper (by omega) (neg_bound h hm)
  let m := ⌈V⌉₊
  have hm : V ≤ (m:ℚ) := Nat.le_ceil _
  have hm' : (m:ℚ) < V+1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨(m:ℚ),by rw [abs_le];constructor <;> linarith,?_⟩
  by_cases h' : (s:ℚ) ≤ V
  · exact log_nat_upper (by exact_mod_cast h'.trans hm) (top_bound h' hm)
  have he : m ≤ s := Nat.ceil_le.mpr (by linarith)
  intro hv
  have hc := Rat.cast_mono (K:=ℝ) (interior_bound he hm hm')
  push_cast at hc
  have hn : (fallingBinom V s:ℝ) ≠ 0 := by exact_mod_cast hv
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (abs_pos.mpr hn) hc
  rw [logb_inv] at hl
  rw [entE_swap]
  linarith [(choose_entropy he).2]

theorem factor : FactorInput := factor_of_rounded rounded

theorem size_of_mesh (mesh : MeshInput) : SizeInput := size_of_factor factor mesh

end
end Approximation.Series
end

section
namespace Approximation.Series.Grid

theorem grid_mono {m n : ℕ} (h : m ≤ n) : grid m ≤ grid n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

theorem level_mono (i : Fin 5) {m b : ℕ} (h : m ≤ b) (β : ℚ) :
    level i (grid b) β ≤ level i (grid m) β := by
  have hn : 0 ≤ minA i := by fin_cases i <;> norm_num [minA,Window.rowData]
  exact add_le_add_left_or_right (mul_le_mul_of_nonneg_left (grid_mono h) hn)
where
  add_le_add_left_or_right {a b c d : ℚ} (h : a ≤ b) : c-b+d ≤ c-a+d :=
    add_le_add_left (sub_le_sub_left h c) d

theorem mesh : MeshInput := by
  intro i m hm
  obtain ⟨a,x,b,_,ham,hmb,hb,hax,hxb,hp⟩ :=
    MeshTree.run_sound (pass:=pass i) (fuel:=20) (hi:=600000) (lo:=0)
      (computed i) m (Nat.zero_le _) hm
  have close := MeshTree.chain (fun n => entF (template i) (grid n))
    (by norm_num : (0:ℝ) ≤ 0.0012) ham hmb hax hxb
    (fun j _ hj => entF_step i j (by omega))
  simp only [pass,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hp
  obtain ⟨⟨hok,hl⟩,hr⟩ := hp
  have bound {β : ℚ}
      (hu : fCap (template i) (grid x) + ((b-a:ℕ):ℚ)*0.0012 ≤ level i (grid b) β) :
      entF (template i) (grid m) ≤ (level i (grid m) β:ℝ) := by
    have htop := Rat.cast_mono (K:=ℝ) (hu.trans (level_mono i hmb β))
    push_cast at htop
    have he := (abs_le.mp close).2
    have he' := f_bound hok
    linarith only [htop,he,he']
  constructor
  · intro j hj ht
    exact bound (hl j (by omega) ((grid_mono ham).trans ht))
  · intro ht
    exact bound (hr ((grid_mono ham).trans ht))

end Approximation.Series.Grid

theorem Approximation.size_input : Approximation.SizeInput :=
  Approximation.Series.size_of_mesh Approximation.Series.Grid.mesh
end

end BBM.Squares
