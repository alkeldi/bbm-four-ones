import BBM.Squares.Approximation.Windows

/-!
# Power series and coefficient cancellation
-/

namespace BBM.Squares

open Pade (fallingBinom falling_choose)

section

namespace Approximation.Series
open Finset PowerSeries
noncomputable section

theorem half_eq (R k : ℕ) : halfChoose R k = Ring.choose ((R:ℚ)+1/2) k :=
  falling_choose _ _

theorem shift (t : ℚ) (k : ℕ) :
    ((k:ℚ)+1)*Ring.choose t (k+1) = t*Ring.choose (t-1) k := by
  simpa [nsmul_eq_mul] using
    Ring.choose_smul_choose t (show 1 ≤ k+1 by omega)

theorem back (t : ℚ) (k : ℕ) :
    (t-k)*Ring.choose t k = t*Ring.choose (t-1) k := by
  have he : (k:ℚ) * Ring.choose t k = t * (Ring.choose t k - Ring.choose (t-1) k) := by
    cases k with
    | zero => simp
    | succ k =>
      have hs : Ring.choose t (k+1) = Ring.choose (t-1) k + Ring.choose (t-1) (k+1) := by
        simpa only [sub_add_cancel] using Ring.choose_succ_succ (t-1) k
      rw [Nat.cast_succ, shift, hs]
      ring
  linarith

def rootSeries : PowerSeries ℚ := binomialSeries ℚ (1/2:ℚ)
def invSeries : PowerSeries ℚ := binomialSeries ℚ (-1/2:ℚ)

theorem inv_root : invSeries * rootSeries = 1 := by
  rw [invSeries, rootSeries, ← binomialSeries_add, show (-1/2:ℚ)+1/2 = 0 by norm_num,
    binomialSeries_zero]

theorem root_sq : rootSeries * rootSeries = 1 + X := by
  rw [rootSeries, ← binomialSeries_add, show (1/2:ℚ)+1/2 = ((1:ℕ):ℚ) by norm_num,
    binomialSeries_nat, pow_one]

theorem coeff_root (k : ℕ) : coeff k rootSeries = halfChoose 0 k := by
  simp [rootSeries, half_eq]

theorem coeff_inv (k : ℕ) : coeff k invSeries = fallingBinom (-1/2) k := by
  simp [invSeries, falling_choose]

def conv (f : ℚ → ℚ) (R n : ℕ) : ℚ :=
  ∑ p ∈ antidiagonal n,
    Ring.choose ((R:ℚ)+1/2) p.1 * f p.1 * Ring.choose (-1/2:ℚ) p.2

def Vanish (f : ℚ → ℚ) (d : ℕ) : Prop :=
  ∀ (u : ℚ) (R n : ℕ), d ≤ R → R < n → conv (fun x => f (x+u)) R n = 0

theorem vanish_one : Vanish (fun _ => 1) 0 := by
  intro u R n _ h
  simp only [conv,mul_one,← Ring.add_choose_eq n (Commute.all ((R:ℚ)+1/2) (-1/2))]
  rw [show (R:ℚ)+1/2+-1/2 = R by ring, Ring.choose_natCast, Nat.choose_eq_zero_of_lt h,
    Nat.cast_zero]

theorem conv_mul (f : ℚ → ℚ) (R n : ℕ) :
    conv (fun x => f x * x) (R+1) (n+1) =
    ((R:ℚ)+1+1/2) * conv (fun x => f (x+1)) R n := by
  rw [conv, Finset.Nat.sum_antidiagonal_succ,conv, mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, Nat.cast_add, Nat.cast_one]
  refine sum_congr rfl fun p _ => ?_
  have h := shift ((R:ℚ)+1+1/2) p.1
  rw [show (R:ℚ)+1+1/2-1 = R+1/2 by ring] at h
  rw [show ∀ x y z w : ℚ, x*(y*z)*w = z*x*(y*w) by intros; ring, h]
  ring

theorem Vanish.mul {f : ℚ → ℚ} {d : ℕ} (h : Vanish f d) (L D : ℚ) :
    Vanish (fun x => f x * (x-L) / D) (d+1) := by
  intro u R n hr hn
  cases R with
  | zero => omega
  | succ R =>
    cases n with
    | zero => omega
    | succ n =>
      have ha := conv_mul (fun x => f (x+u)) R n
      simp only [add_assoc] at ha
      rw [h (1+u) R n (by omega) (by omega),mul_zero] at ha
      have hb := h u (R+1) (n+1) (by omega) hn
      calc
        _ = (conv (fun x => f (x+u)*x) (R+1) (n+1) +
          (u-L)*conv (fun x => f (x+u)) (R+1) (n+1)) / D := by
            unfold conv
            rw [mul_sum,← sum_add_distrib,div_eq_mul_inv _ D,sum_mul]
            refine sum_congr rfl fun p _ => ?_
            ring
        _ = 0 := by rw [ha,hb]; ring

private theorem mul_falling {P : (ℚ → ℚ) → ℕ → Prop}
    (step : ∀ {f d}, P f d → ∀ L D : ℚ, P (fun x => f x * (x-L) / D) (d+1))
    {f : ℚ → ℚ} {d : ℕ} (h : P f d) (L : ℚ) (m : ℕ) :
    P (fun x => f x * fallingBinom (x-L) m) (d+m) := by
  induction m with
  | zero => simpa [fallingBinom] using h
  | succ m ih =>
    have e : (fun x => f x * fallingBinom (x-L) (m+1)) =
        (fun x => f x * fallingBinom (x-L) m * (x-(L+m)) / ((m:ℚ)+1)) := by
      funext x
      rw [fallingBinom,fallingBinom,prod_range_succ,Nat.factorial_succ]
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [e]
    exact step ih _ _

theorem Vanish.fall_mul {f : ℚ → ℚ} {d : ℕ} (h : Vanish f d) (L : ℚ) (m : ℕ) :
    Vanish (fun x => f x * fallingBinom (x-L) m) (d+m) :=
  mul_falling Vanish.mul h L m

def cSeries (r : Window) : PowerSeries ℚ := PowerSeries.mk r.C
def qSeries (r : Window) : PowerSeries ℚ := cSeries r * invSeries

theorem q_root (r : Window) : qSeries r * rootSeries = cSeries r := by
  rw [qSeries,mul_assoc,inv_root,mul_one]

theorem coeff_c (r : Window) (n : ℕ) : coeff n (cSeries r) = r.C n := coeff_mk _ _

theorem coeff_q (r : Window) (n : ℕ) :
    coeff n (qSeries r) = ∑ k ∈ range (n+1), r.C k * fallingBinom (-1/2) (n-k) := by
  rw [qSeries,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_c,coeff_inv]

theorem q_zero (r : Window) {n : ℕ} (hn : r.R < n) : coeff n (qSeries r) = 0 := by
  have hg : Vanish (gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2)) r.R := by
    have h := (((vanish_one.fall_mul (r.L 0) (r.k-r.L 0)).fall_mul
      ((r.k+1 : ℕ):ℚ) r.K).fall_mul (r.L 1) (r.W 1)).fall_mul (r.L 2) (r.W 2)
    simp only [one_mul,zero_add,r.degree_formula] at h
    exact h
  have he := hg 0 r.R n le_rfl hn
  rw [qSeries,coeff_mul]
  simpa only [conv,add_zero,coeff_c,Window.C,half_eq,coeff_inv,falling_choose] using he

end
end Approximation.Series
end

section
namespace Approximation
namespace AtLeast

theorem neg {a : ℚ} {w : ℤ} (h : AtLeast w a) : AtLeast w (-a) := by
  simpa only [AtLeast,neg_eq_zero,padicValRat.neg]

theorem int (a : ℤ) : AtLeast 0 (a:ℚ) :=
  Or.inr (by rw [padicValRat.of_int];omega)

theorem rat_one : AtLeast 0 1 := by simpa using int 1

theorem rat_two (a : ℕ) : AtLeast a ((2:ℚ)^a) := by
  have h : padicValRat 2 2 = 1 := by exact_mod_cast padicValRat.self (p := 2) (by decide)
  right
  rw [padicValRat.pow,h,mul_one]

theorem mul_right {a b : ℚ} {w : ℤ} (h : AtLeast w a) (g : AtLeast 0 b) :
    AtLeast w (a*b) := by simpa only [add_zero] using h.mul g

theorem mul_left {a b : ℚ} {w : ℤ} (h : AtLeast w a) (g : AtLeast 0 b) :
    AtLeast w (b*a) := by rw [mul_comm]; exact h.mul_right g

theorem pow {a : ℚ} (h : AtLeast 0 a) (n : ℕ) : AtLeast 0 (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact rat_one
  | succ n ih => rw [pow_succ]; exact ih.mul_right h

end AtLeast

namespace Series
open Finset PowerSeries
noncomputable section

def Approx (w : ℤ) (x y : ℚ) := AtLeast w (x-y)

namespace Approx
variable {w v : ℤ} {x y x' y' z : ℚ}

theorem mono (h : Approx w x y) (hw : v ≤ w) : Approx v x y :=
  AtLeast.mono h hw

theorem symm (h : Approx w x y) : Approx w y x := by
  unfold Approx at *
  rw [← neg_sub]
  exact h.neg

theorem trans (h : Approx w x y) (g : Approx w y z) : Approx w x z := by
  unfold Approx at *
  rw [← sub_add_sub_cancel x y z]
  exact h.add g

theorem right (h : Approx w x y) (g : AtLeast 0 z) : Approx w (x*z) (y*z) := by
  unfold Approx at *
  rw [← sub_mul]
  exact h.mul_right g

theorem left (h : Approx w x y) (g : AtLeast 0 z) : Approx w (z*x) (z*y) := by
  unfold Approx at *
  rw [← mul_sub]
  exact h.mul_left g

theorem mul (h : Approx w x y) (h' : Approx w x' y')
    (g : AtLeast 0 x') (f : AtLeast 0 y) : Approx w (x*x') (y*y') :=
  (h.right g).trans (h'.left f)

theorem sum {α : Type*} {s : Finset α} {f g : α → ℚ}
    (h : ∀ i ∈ s, Approx w (f i) (g i)) : Approx w (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  unfold Approx at *
  rw [← sum_sub_distrib]
  exact AtLeast.sum h
end Approx

def term (z : ℚ) (f : PowerSeries ℚ) (k : ℕ) := coeff k f * z^k
def trunc (z : ℚ) (f : PowerSeries ℚ) (N : ℕ) := ∑ k ∈ range N, term z f k
def Good (A : ℕ) (z : ℚ) (f : PowerSeries ℚ) := ∀ k : ℕ, AtLeast (A*k:ℕ) (term z f k)

theorem term_mul (z : ℚ) (f g : PowerSeries ℚ) (n : ℕ) :
    term z (f*g) n = ∑ p ∈ antidiagonal n, term z f p.1 * term z g p.2 := by
  rw [term,coeff_mul,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.mp hp,pow_add]
  unfold term
  ring

variable {z : ℚ} {f g : PowerSeries ℚ} {A : ℕ}

theorem Good.integral (h : Good A z f) (N : ℕ) : AtLeast 0 (trunc z f N) := by
  exact AtLeast.sum (fun k _ => (h k).mono (by omega))

theorem Good.mul (h : Good A z f) (h' : Good A z g) : Good A z (f*g) := by
  intro k
  rw [term_mul]
  apply AtLeast.sum
  intro p hp
  rw [← mem_antidiagonal.mp hp,mul_add,Nat.cast_add]
  exact (h _).mul (h' _)

theorem Good.tail (h : Good A z f) {m N : ℕ} (hm : m ≤ N) :
    Approx (A*m:ℕ) (trunc z f N) (trunc z f m) := by
  unfold Approx trunc
  rw [sum_range_sub_sum_range hm]
  apply AtLeast.sum
  intro i hi
  exact (h i).mono (Int.ofNat_le.mpr (Nat.mul_le_mul_left _ (mem_filter.mp hi).2))

theorem Good.product (h : Good A z f) (h' : Good A z g) (N : ℕ) :
    Approx (A*N:ℕ) (trunc z f N * trunc z g N) (trunc z (f*g) N) := by
  let b := range N ×ˢ range N
  let p := fun a : ℕ × ℕ => a.1 + a.2 < N
  let t := fun a : ℕ × ℕ => term z f a.1 * term z g a.2
  have eq : b.filter p = (range N).biUnion antidiagonal := by
    ext a
    simp only [b,p,mem_filter,mem_product,mem_range,mem_biUnion,Finset.HasAntidiagonal.mem_antidiagonal]
    constructor
    · exact fun h => ⟨_,h.2,rfl⟩
    · rintro ⟨j,hj,he⟩
      omega
  have dis : (↑(range N) : Set ℕ).PairwiseDisjoint (antidiagonal : ℕ → Finset (ℕ × ℕ)) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun a hi hj =>
      hij ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
  have e : trunc z (f*g) N = ∑ a ∈ b.filter p, t a := by
    rw [eq,sum_biUnion dis]
    exact sum_congr rfl fun i _ => term_mul z f g i
  have d : trunc z f N * trunc z g N = ∑ a ∈ b, t a := by
    rw [sum_product]
    simp only [trunc,t,sum_mul,mul_sum]
    exact sum_comm
  unfold Approx
  rw [e,d,← sum_filter_add_sum_filter_not b p t,add_sub_cancel_left]
  apply AtLeast.sum
  intro a ha
  have hn : N ≤ a.1+a.2 := Nat.le_of_not_lt (mem_filter.mp ha).2
  have hv := Nat.mul_le_mul_left A hn
  rw [Nat.mul_add] at hv
  exact ((h a.1).mul (h' a.2)).mono (by omega)

theorem trunc_one_X (z : ℚ) {N : ℕ} (hn : 2 ≤ N) :
    trunc z (1+X) N = 1+z := by
  have h : trunc z (1+X) 2 = 1+z := by
    simp [trunc,term,sum_range_succ,coeff_one,coeff_X]
  rw [← h]
  symm
  refine sum_subset (range_mono hn) fun i _ hi => ?_
  have h2 := mt mem_range.mpr hi
  simp [term,coeff_one,coeff_X,show i ≠ 0 by omega, show i ≠ 1 by omega]

theorem Good.root_square (h : Good A z rootSeries) {N : ℕ} (hn : 2 ≤ N) :
    Approx (A*N:ℕ) ((trunc z rootSeries N)^2) (1+z) := by
  have d := h.product h N
  rw [root_sq,trunc_one_X z hn, ← sq] at d
  exact d

end
end Series
end Approximation
end

section
namespace Approximation.Series
open Finset PowerSeries
noncomputable section

def z (A : ℕ) := (2:ℚ)^(A+2)
def D (A : ℕ) := 1+z A
def u (A B : ℕ) := z B / D A

theorem D_pos (A : ℕ) : 0 < D A := by unfold D z; positivity
theorem D_val (A : ℕ) : padicValRat 2 (D A) = 0 := by
  simpa [unitTerm,D,z] using (unitTerm_val A 0 1).2

theorem D_int (A : ℕ) : AtLeast 0 (D A) := Or.inr (D_val A).ge

theorem D_inv_int (A : ℕ) : AtLeast 0 (D A)⁻¹ := by
  right
  rw [padicValRat.inv, D_val, neg_zero]

theorem good_root (A : ℕ) : Good A (z A) rootSeries := by
  intro k
  rw [term,coeff_root]
  exact weighted_binom A 0 k

theorem good_outer (A B : ℕ) : Good B (u A B) rootSeries := by
  intro k
  rw [term,coeff_root,u,div_eq_mul_inv,mul_pow,← mul_assoc]
  exact (weighted_binom B 0 k).mul_right ((D_inv_int A).pow _)

theorem good_inv (A : ℕ) : Good A (z A) invSeries := by
  intro k
  have he : coeff k invSeries = halfChoose 0 k * ((1-2*(k:ℤ) : ℤ):ℚ) := by
    rw [coeff_inv,falling_choose,half_eq,Nat.cast_zero,zero_add]
    push_cast
    have hb := back (1/2) k
    rw [show (1:ℚ)/2-1 = -1/2 by norm_num] at hb
    linarith
  rw [term,he,mul_right_comm]
  exact (weighted_binom A 0 k).mul_right (AtLeast.int _)

theorem good_c (r : Window) (A : ℕ) : Good A (z A) (cSeries r) := by
  intro k
  obtain ⟨g,hg⟩ := gap_integral (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) k
  rw [term,coeff_c,Window.C,hg,mul_right_comm]
  exact (weighted_binom A r.R k).mul_right (AtLeast.int _)

theorem good_q (r : Window) (A : ℕ) : Good A (z A) (qSeries r) :=
  (good_c r A).mul (good_inv A)

theorem q_value (r : Window) (A : ℕ) {N : ℕ} (hN : r.R < N) :
    r.qValue A = (D A)^r.J * trunc (z A) (qSeries r) N := by
  have he : trunc (z A) (qSeries r) (r.R+1) = trunc (z A) (qSeries r) N := by
    refine sum_subset (range_mono hN) fun i _ hi => ?_
    have h := mt mem_range.mpr hi
    rw [term,q_zero r (by omega : r.R < i),zero_mul]
  rw [← he,Window.qValue,D,trunc]
  refine congrArg (_ * ·) (sum_congr rfl fun i _ => ?_)
  rw [term,coeff_q,mul_comm,z]

theorem sign {c x : ℕ} {y : ℚ} (hx : Odd x)
    (h : Approx c ((x:ℚ)^2) (y^2)) :
    ∃ X : ℤ, (X = x ∨ X = -(x:ℤ)) ∧ Approx ((c:ℤ)-1) X y := by
  have hodd : ¬2 ∣ x := by rw [Nat.odd_iff] at hx; omega
  have hn : (x:ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
  have hv : padicValRat 2 (x:ℚ) = 0 := by
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd hodd, Nat.cast_zero]
  have h2 : padicValRat 2 2 = 1 := by exact_mod_cast padicValRat.self (p := 2) (by decide)
  have hlow : ¬ AtLeast 2 ((x:ℚ)-y) ∨ ¬ AtLeast 2 ((x:ℚ)+y) := by
    by_contra! bad
    have hz := bad.1.add bad.2
    rw [show (x:ℚ)-y+(x+y) = 2*x by ring] at hz
    have hh := hz.resolve_left (mul_ne_zero (by norm_num) hn)
    rw [padicValRat.mul (by norm_num) hn,h2,hv] at hh
    omega
  have split {a b : ℚ} (hab : AtLeast c (a*b)) (ha : ¬AtLeast 2 a) :
      AtLeast ((c:ℤ)-1) b := by
    by_cases hb : b = 0
    · exact Or.inl hb
    have hn' : a ≠ 0 := fun h => ha (Or.inl h)
    have hu : ¬ 2 ≤ padicValRat 2 a := fun h => ha (Or.inr h)
    have hv' := hab.resolve_left (mul_ne_zero hn' hb)
    rw [padicValRat.mul hn' hb] at hv'
    exact Or.inr (by omega)
  unfold Approx at h
  rw [sq_sub_sq,mul_comm] at h
  rcases hlow with hl | hl
  · refine ⟨-(x:ℤ), Or.inr rfl, ?_⟩
    rw [Approx,Int.cast_neg,Int.cast_natCast, ← neg_add']
    exact (split h hl).neg
  · refine ⟨x, Or.inl rfl, ?_⟩
    rw [Approx,Int.cast_natCast]
    rw [mul_comm] at h
    exact split h hl

theorem signed_product {A B c x N : ℕ} (ha : 12 ≤ A) (hab : A < B) (hbc : B+2 < c)
    (hsq : x^2=1+2^(A+2)+2^(B+2)+2^c) (hn : c ≤ N) :
    ∃ X : ℤ, (X=x ∨ X= -(x:ℤ)) ∧
      Approx ((c:ℤ)-1) X (trunc (z A) rootSeries N * trunc (u A B) rootSeries N) := by
  have hx : Odd x := by
    rw [← Nat.odd_pow_iff (e:=2) (by decide),hsq,Nat.odd_iff]
    obtain ⟨d,hd⟩ : ∃ d, c = d+1 := ⟨c-1,by omega⟩
    rw [hd,pow_succ 2 (A+1),pow_succ 2 (B+1),pow_succ 2 d]
    omega
  apply sign hx
  have h₁ := ((good_root A).root_square (N:=N) (by omega)).mono
    (show (c:ℤ) ≤ ↑(A*N) by exact_mod_cast hn.trans (Nat.le_mul_of_pos_left N (by omega : 0<A)))
  have h₂ := ((good_outer A B).root_square (N:=N) (by omega)).mono
    (show (c:ℤ) ≤ ↑(B*N) by exact_mod_cast hn.trans (Nat.le_mul_of_pos_left N (by omega : 0<B)))
  have hm := h₁.mul h₂ (((good_outer A B).integral N).pow _) (D_int A)
  have he : (1+z A)*(1+u A B) = D A + z B := by
    change D A * (1 + z B / D A) = _
    rw [mul_add,mul_one,mul_div_cancel₀ _ (D_pos A).ne']
  rw [mul_pow]
  apply Approx.trans _ hm.symm
  rw [he,Approx,← Nat.cast_pow,hsq]
  push_cast
  rw [D,z,z,add_sub_cancel_left]
  exact AtLeast.rat_two c

end
end Approximation.Series
end

section
namespace Approximation
namespace Series
open Finset PowerSeries
noncomputable section

theorem sum_indices (r : Window) (M : ℕ → ℕ) (f : ℕ × ℕ → ℚ) :
    (∑ p ∈ r.indices M, f p) =
    ∑ j ∈ range (r.J+1), ∑ i ∈ range (M j), f (j,i) := by
  symm
  rw [sum_sigma' (σ:=fun _ => ℕ)]
  refine sum_bij (fun a _ => (a.1,a.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simpa [mem_sigma,r.mem_indices,Nat.lt_succ_iff] using hp
  · rintro ⟨i,k⟩ _ ⟨j,l⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  · rintro ⟨j,i⟩ h
    refine ⟨⟨j,i⟩,?_,rfl⟩
    simpa [mem_sigma,r.mem_indices,Nat.lt_succ_iff] using h
  · exact fun _ _ => rfl

def outer (r : Window) (A B j : ℕ) : ℚ :=
  term (u A B) rootSeries j * D A ^ r.J

theorem outer_at (r : Window) (A B j : ℕ) :
    AtLeast (B*j:ℕ) (outer r A B j) :=
  (good_outer A B j).mul_right ((D_int A).pow _)

theorem row_term (r : Window) (A B j i : ℕ) (hj : j ≤ r.J) :
    r.term A B (j,i) = outer r A B j * term (z A) (cSeries r) i := by
  have he : u A B ^ j * D A ^ r.J = z B ^ j * D A ^ (r.J-j) := by
    rw [u,div_pow,div_eq_mul_inv,mul_assoc,← pow_sub_mul_pow (D A) hj]
    rw [mul_comm (D A ^ (r.J - j)), ← mul_assoc (D A ^ j)⁻¹]
    rw [inv_mul_cancel₀ (pow_ne_zero _ (D_pos A).ne'),one_mul]
  rw [outer,term,mul_assoc _ (u A B ^ j),he,coeff_root,term,coeff_c,Window.C]
  unfold Window.term coeffTerm D z
  dsimp only
  ring

theorem expand (r : Window) (A B : ℕ) (M : ℕ → ℕ) :
    (∑ p ∈ r.indices M, r.term A B p) =
    ∑ j ∈ range (r.J+1), outer r A B j * trunc (z A) (cSeries r) (M j) := by
  rw [sum_indices]
  refine sum_congr rfl fun j hj => ?_
  rw [trunc,mul_sum]
  exact sum_congr rfl fun i _ => row_term r A B j i (Nat.le_of_lt_succ (mem_range.mp hj))

def precision (r : Window) (A : ℕ) : ℤ := ↑(A*(r.k+r.K)) - (6:ℤ)

theorem inner_tail (r : Window) {A B N : ℕ}
    (hN : (A:ℚ)*r.N = (B:ℚ)+2) (hb : ∀ j ≤ r.J, r.U j < N) :
    Approx (precision r A)
      (trunc (u A B) rootSeries (r.J+1) * D A ^ r.J * trunc (z A) (cSeries r) N)
      (∑ p ∈ r.indices (fun j => r.U j+1), r.term A B p) := by
  rw [expand,trunc,sum_mul,sum_mul]
  apply Approx.sum
  intro j hj
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  have hj2 := h.trans r.rows
  have hw := r.weight hN h (Nat.lt_succ_self _)
  rw [Nat.add_mul] at hw
  have rem := (good_c r A).tail (hb j h)
  unfold Approx at *
  rw [outer,← mul_sub]
  apply ((outer_at r A B j).mul rem).mono
  unfold precision
  omega

theorem outer_tail (r : Window) {A B N : ℕ}
    (hN : (A:ℚ)*r.N = (B:ℚ)+2) (ht : r.t ≤ (r.J:ℚ)+1) (hJ : r.J < N) :
    Approx (precision r A)
      (trunc (u A B) rootSeries N * D A ^ r.J * trunc (z A) (cSeries r) N)
      (trunc (u A B) rootSeries (r.J+1) * D A ^ r.J * trunc (z A) (cSeries r) N) := by
  have hw := r.outer_tail hN ht (Nat.lt_succ_self _)
  have h := (good_outer A B).tail hJ
  exact ((h.right ((D_int A).pow _)).right ((good_c r A).integral N)).mono
    (by unfold precision; omega)

theorem full_product (r : Window) {A B c N : ℕ} {X Q : ℤ} (ha : 12 ≤ A)
    (hw : A*(r.k+r.K) ≤ c) (hn : c ≤ N) (hR : r.R < N)
    (hq : (Q:ℚ) = r.qValue A)
    (hx : Approx ((c:ℤ)-1) X (trunc (z A) rootSeries N * trunc (u A B) rootSeries N)) :
    Approx (precision r A) ((X*Q:ℤ):ℚ)
      (trunc (u A B) rootSeries N * D A ^ r.J * trunc (z A) (cSeries r) N) := by
  rw [Int.cast_mul]
  apply Approx.trans ((hx.right (AtLeast.int Q)).mono (by unfold precision;omega))
  rw [hq,q_value r A hR]
  have e := (good_q r A).product (good_root A) N
  rw [q_root] at e
  have hl := e.left (((good_outer A B).integral N).mul_right ((D_int A).pow r.J))
  have hn' := Nat.le_mul_of_pos_left N (by omega : 0<A)
  convert hl.mono (show precision r A ≤ (A*N:ℕ) by unfold precision;omega) using 1
  ring

theorem row_t {A B c : ℕ} (s : Setup A B c) :
    s.r.t * ((B:ℚ)+2) ≤ c := by
  have h := s.chosen
  change (Window.rowData s.index).t * ((B:ℚ)+2) ≤ c
  rcases h with ⟨h,_,hc,_⟩|⟨h,_,hc,_⟩|⟨h,_,hc,_⟩|⟨h,_,hc,_⟩|⟨h,_,hc,_⟩ <;>
    rw [h] <;> norm_num [Window.rowData] <;> try exact_mod_cast hc
  have hc' : (3:ℚ)*((B:ℚ)+2) ≤ 2*c := by exact_mod_cast hc
  linarith

theorem row_weight {A B c : ℕ} (s : Setup A B c) (hN : (A:ℚ)*s.r.N = (B:ℚ)+2) :
    A * (s.r.k+s.r.K) ≤ c := by
  have h := (s.r.upper_bounds 0 (Nat.zero_le _)).1
  rw [Nat.cast_zero,sub_zero,← s.r.retained_range.2.2] at h
  have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℚ) A)
  rw [← mul_assoc,hN,mul_comm _ s.r.t,← Nat.cast_mul] at h'
  exact_mod_cast h'.trans (row_t s)

end
end Series
open Series

theorem series_input : SeriesInput := by
  intro A B c x ha hab hbc hsq s P Q values
  let N := c+s.r.R+s.r.J+s.r.U 0+s.r.U 1+s.r.U 2+1
  have hN : (A:ℚ)*s.r.N = (B:ℚ)+2 :=
    mul_div_cancel₀ _ (by exact_mod_cast (show A ≠ 0 by omega))
  have ht : s.r.t ≤ (s.r.J:ℚ)+1 := Window.ofRow_outer s.index _ s.big
  have hn : c ≤ N := by unfold N;omega
  have hR : s.r.R < N := by unfold N;omega
  have hJ : s.r.J < N := by unfold N;omega
  have hb : ∀ j ≤ s.r.J, s.r.U j < N := by
    intro j hj
    have hh := hj.trans s.r.rows
    have hj' : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases hj' with rfl|rfl|rfl <;> unfold N <;> omega
  obtain ⟨X,hX,hx⟩ := signed_product ha hab hbc hsq hn
  refine ⟨X,hX,?_⟩
  exact (full_product s.r ha (row_weight s hN) hn hR values.2 hx).trans
    ((Series.outer_tail s.r hN ht hJ).trans (inner_tail s.r hN hb))

end Approximation
end

section
namespace Approximation.Series
open Finset PowerSeries
noncomputable section

def Mirror (f : ℚ → ℚ) (d : ℕ) : Prop :=
  (∀ u : ℚ, Vanish (fun x => f (u-x)) d) ∧
  ∀ (u : ℚ) (R n m : ℕ), d ≤ R → n+m=R →
    conv (fun x => f (x+u)) R n = conv (fun x => f (R+1/2-x+u)) R m

theorem mirror_one : Mirror (fun _ => 1) 0 := by
  refine ⟨fun _ => vanish_one, ?_⟩
  intro u R n m _ h
  simp only [conv,mul_one,← Ring.add_choose_eq _ (Commute.all ((R:ℚ)+1/2) (-1/2))]
  rw [show (R:ℚ)+1/2+-1/2 = R by ring, Ring.choose_natCast, Ring.choose_natCast,
    Nat.choose_symm_of_eq_add h.symm]

theorem conv_back (f : ℚ → ℚ) (R m : ℕ) :
    conv (fun x => f x * ((R:ℚ)+1+1/2-x)) (R+1) m =
    ((R:ℚ)+1+1/2) * conv f R m := by
  rw [conv,conv,mul_sum]
  simp only [Nat.cast_add,Nat.cast_one]
  refine sum_congr rfl fun p _ => ?_
  have he := back ((R:ℚ)+1+1/2) p.1
  rw [show (R:ℚ)+1+1/2-1 = R+1/2 by ring] at he
  rw [show ∀ x y z w : ℚ, x*(y*z)*w = z*x*(y*w) by intros; ring, he]
  ring

theorem Mirror.step {f : ℚ → ℚ} {d : ℕ} (h : Mirror f d)
    (u : ℚ) (R n m : ℕ) (hr : d ≤ R) (he : n+m=R+1) :
    conv (fun x => f (x+u)*x) (R+1) n =
      conv (fun x => f ((R:ℚ)+1+1/2-x+u)*((R:ℚ)+1+1/2-x)) (R+1) m := by
  rw [conv_back]
  cases n with
  | zero =>
    have h' := h.1 ((R:ℚ)+1+1/2+u) 0 R m hr (by omega)
    simp only [add_zero] at h'
    have e : (fun x => f ((R:ℚ)+1+1/2-x+u)) =
        (fun x => f ((R:ℚ)+1+1/2+u-x)) := by
      funext x; congr 1; ring
    rw [e,h']
    simp [conv]
  | succ n =>
    rw [conv_mul]
    have e : (fun x => f ((R:ℚ)+1+1/2-x+u)) =
        (fun x => f ((R:ℚ)+1/2-x+(1+u))) := by
      funext x; congr 1; ring
    rw [e]
    simp only [add_assoc]
    exact congrArg (_ * ·) (h.2 (1+u) R n m hr (by omega))

theorem conv_linear (f g : ℚ → ℚ) (R m : ℕ) (u L D : ℚ) :
    conv (fun x => f x * (g x+u-L) / D) R m =
    (conv (fun x => f x * g x) R m + (u-L)*conv f R m)/D := by
  unfold conv
  rw [mul_sum,← sum_add_distrib,div_eq_mul_inv _ D,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem Mirror.mul {f : ℚ → ℚ} {d : ℕ} (h : Mirror f d) (L D : ℚ) :
    Mirror (fun x => f x * (x-L) / D) (d+1) := by
  constructor
  · intro u
    have e : (fun x => f (u-x)*(u-x-L)/D) = (fun x => f (u-x)*(x-(u-L))/(-D)) := by
      funext x
      rw [div_neg]
      ring
    rw [e]
    exact (h.1 u).mul _ _
  intro u R n m hr he
  cases R with
  | zero => omega
  | succ R =>
    have a := h.2 u (R+1) n m (by omega) he
    have b := h.step u R n m (by omega) he
    simp only [Nat.cast_succ] at a ⊢
    rw [conv_linear (fun x => f (x+u)) (fun x => x),
        conv_linear (fun x => f ((R:ℚ)+1+1/2-x+u)) (fun x => (R:ℚ)+1+1/2-x),a,b]

theorem Mirror.fall_mul {f : ℚ → ℚ} {d : ℕ} (h : Mirror f d) (L : ℚ) (m : ℕ) :
    Mirror (fun x => f x * fallingBinom (x-L) m) (d+m) :=
  mul_falling Mirror.mul h L m

def revCoeff (r : Window) (d : ℕ) : ℚ := halfChoose r.R d *
  gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) ((r.R:ℚ)+1/2-d)

theorem q_rev (r : Window) {n m : ℕ} (hn : n+m=r.R) :
    coeff n (qSeries r) = ∑ d ∈ range (m+1), revCoeff r d * fallingBinom (-1/2) (m-d) := by
  have hg : Mirror (gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2)) r.R := by
    have h := (((mirror_one.fall_mul (r.L 0) (r.k-r.L 0)).fall_mul
      ((r.k+1 : ℕ):ℚ) r.K).fall_mul (r.L 1) (r.W 1)).fall_mul (r.L 2) (r.W 2)
    simp only [one_mul,zero_add,r.degree_formula] at h
    exact h
  have he := hg.2 0 r.R n m le_rfl hn
  rw [coeff_q]
  simpa only [conv,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,add_zero,Window.C,
    revCoeff,half_eq,falling_choose] using he

end
end Approximation.Series
end

section
namespace Approximation.Series
open Finset PowerSeries
noncomputable section

theorem fall_bound (t : ℚ) (h : |t| ≤ 1) (k : ℕ) : |fallingBinom t k| ≤ 1 := by
  induction k with
  | zero => simp [fallingBinom]
  | succ k ih =>
    have he : fallingBinom t (k+1) = fallingBinom t k * (t-k) / ((k:ℚ)+1) := by
      rw [fallingBinom,fallingBinom,prod_range_succ,Nat.factorial_succ]
      push_cast
      rw [div_mul_eq_div_div]
      ring
    rw [he, abs_div, abs_mul,abs_of_pos (show 0 < (k:ℚ)+1 by positivity)]
    apply (div_le_iff₀ (by positivity : (0:ℚ) < k+1)).mpr
    exact mul_le_mul ih (by rw [abs_le] at h ⊢; constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) k])
      (abs_nonneg _) (by norm_num)

theorem z_ge (A : ℕ) : 1 ≤ z A := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)

theorem D_pow {n : ℕ} (A : ℕ) (hn : n ≤ 2) : D A ^ n ≤ (2:ℚ)^(2*(A+3)) := by
  have hm : 1 ≤ D A := by unfold D;linarith [z_ge A]
  have hd : D A ≤ (2:ℚ)^(A+3) := by
    rw [pow_succ 2 (A+2),D]
    change 1 + z A ≤ z A * 2
    linarith [z_ge A]
  rw [mul_comm 2 (A+3),pow_mul]
  exact (pow_le_pow_right₀ hm hn).trans (pow_le_pow_left₀ (D_pos A).le hd _)

theorem bound_sum {f : ℕ → ℚ} {Y H : ℚ} {n : ℕ} (hy : 0 ≤ Y)
    (h : ∀ i < n, |f i| * Y ≤ H) :
    |∑ i ∈ range n, f i| * Y ≤ (n:ℚ)*H := by
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs f (range n)) hy).trans
  rw [sum_mul]
  simpa only [card_range,nsmul_eq_mul] using
    sum_le_card_nsmul (range n) (fun i => |f i| * Y) H (fun i hi => h i (mem_range.mp hi))

theorem q_bound (r : Window) (A : ℕ) {X H : ℚ} (hx : 0 ≤ X) (hh : 0 ≤ H)
    (h : ∀ d ≤ r.R, |revCoeff r d| * z A ^ (r.R-d) * X ≤ H) :
    |trunc (z A) (qSeries r) (r.R+1)| * X ≤ ((r.R:ℚ)+1)^2*H := by
  rw [sq,mul_assoc,trunc,← Nat.cast_one (R:=ℚ),← Nat.cast_add]
  apply bound_sum hx
  intro i hi
  have hi' : i ≤ r.R := by omega
  have hz := z_ge A
  rw [term,q_rev r (Nat.add_sub_of_le hi'), abs_mul,abs_of_nonneg
    (pow_nonneg (by linarith : 0 ≤ z A) _),mul_assoc]
  have hy := mul_nonneg (pow_nonneg (by linarith : 0 ≤ z A) i) hx
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show ((r.R-i+1:ℕ):ℚ) ≤ (r.R+1:ℕ) by exact_mod_cast (by omega : r.R-i+1 ≤ r.R+1)) hh)
  apply bound_sum hy
  intro d hd
  have hv : i ≤ r.R-d := by omega
  rw [abs_mul]
  apply le_trans _ (h d (by omega))
  rw [mul_assoc |revCoeff r d| (z A ^ (r.R-d))]
  have hf := fall_bound (-1/2) (by norm_num) (r.R-i-d)
  apply mul_le_mul (by simpa using mul_le_mul_of_nonneg_left hf (abs_nonneg (revCoeff r d)))
    _ hy (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz hv) hx

theorem q_value_bound (r : Window) (A : ℕ) {X H : ℚ} (hx : 0 ≤ X) (hh : 0 ≤ H)
    (h : ∀ d ≤ r.R, |revCoeff r d| * z A ^ (r.R-d) * X ≤ H) :
    X * |r.qValue A| ≤ ((r.R:ℚ)+1)^2 * ((2:ℚ)^(2*(A+3))*H) := by
  rw [q_value r A (Nat.lt_succ_self r.R),abs_mul,
    abs_of_nonneg (pow_nonneg (D_pos A).le _)]
  calc
    _ = (D A)^r.J * (|trunc (z A) (qSeries r) (r.R+1)| * X) := by ring
    _ ≤ (2:ℚ)^(2*(A+3)) * (((r.R:ℚ)+1)^2*H) := mul_le_mul
      (D_pow A r.rows) (q_bound r A hx hh h) (mul_nonneg (abs_nonneg _) hx) (by positivity)
    _ = _ := by ring

theorem L_bound (r : Window) {j : ℕ} (hj : j ≤ r.J) : r.L j ≤ 2^r.K := by
  have hu := (r.upper_bounds j hj).1
  have hi := (r.room j hj)
  have ht := mul_le_mul_of_nonneg_left (show r.t-(j:ℚ) ≤ 4 by linarith [r.top, Nat.cast_nonneg (α:=ℚ) j]) (by linarith [r.large] : 0 ≤ r.N)
  have he : (r.U j:ℚ) ≤ 2^r.K := by linarith [(r.scale_iff r.K).mp le_rfl]
  exact le_trans (show r.L j ≤ r.U j by omega) (by exact_mod_cast he)

theorem p_value_bound (r : Window) (A B : ℕ) {H : ℚ} (hh : 0 ≤ H)
    (h : ∀ j ≤ r.J, ∀ i < r.L j, |r.C i| * z A ^ i * z B ^ j ≤ H) :
    |r.pValue A B| ≤ 3 * (2:ℚ)^r.K * ((2:ℚ)^(2*(A+3))*H) := by
  let T := (2:ℚ)^(2*(A+3))*H
  have ht : 0 ≤ T := by unfold T; positivity
  have point (j : ℕ) (hj : j ≤ r.J) (i : ℕ) (hi : i < r.L j) :
      |r.term A B (j,i)| ≤ T := by
    have hf : |halfChoose 0 j| ≤ 1 := fall_bound _ (by norm_num) _
    have he : r.term A B (j,i) =
        D A ^ (r.J-j) * halfChoose 0 j * (r.C i * z A ^ i * z B ^ j) := by
      unfold Window.term coeffTerm Window.C D z
      dsimp only
      ring
    have hb := z_ge B
    have ha := z_ge A
    rw [he,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (D_pos A).le _)]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · simpa only [mul_one] using mul_le_mul (D_pow A (show r.J-j ≤ 2 by have := r.rows;omega))
        hf (abs_nonneg _) (by positivity)
    · rw [abs_mul,abs_mul,abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ z A) _),
        abs_of_nonneg (pow_nonneg (by linarith : 0 ≤ z B) _)]
      exact h j hj i hi
  rw [Window.pValue,sum_indices,mul_assoc]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  have hr : ((r.J+1:ℕ):ℚ) ≤ 3 := by exact_mod_cast (show r.J+1 ≤ 3 by have := r.rows;omega)
  apply le_trans _ (mul_le_mul_of_nonneg_right hr
    (mul_nonneg (by positivity : (0:ℚ) ≤ 2^r.K) ht))
  conv_rhs => rw [← card_range (r.J+1),← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hl : (r.L j:ℚ) ≤ 2^r.K := by exact_mod_cast L_bound r hj'
  apply le_trans _ (mul_le_mul_of_nonneg_right hl ht)
  conv_rhs => rw [← card_range (r.L j),← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i hi => point j hj' i (mem_range.mp hi)

end
end Approximation.Series
end

section
namespace Approximation
namespace Series
noncomputable section

def cost (r : Window) (A : ℕ) : ℚ := (2:ℚ)^(2*r.K+2) * (2:ℚ)^(2*(A+3))

def Budget {A B c : ℕ} (s : Setup A B c) (y : ℚ) : Prop :=
  ∀ Ω : ℕ, Growth s Ω → y ≤ (2:ℚ)^(A*s.r.k)*Ω / cost s.r A

def CoefficientInput : Prop :=
  ∀ A B c : ℕ, 12≤A → A<B → B+2<c → ∀ s : Setup A B c,
    (∀ j ≤ s.r.J, ∀ i < s.r.L j, Budget s (|s.r.C i| * z A ^ i * z B ^ j)) ∧
    (∀ d ≤ s.r.R, Budget s (|revCoeff s.r d| * z A ^ (s.r.R-d) * 2^(c/2+1)))

theorem count {A B c : ℕ} (s : Setup A B c) :
    ((s.r.R:ℚ)+1)^2 + 3 * (2:ℚ)^s.r.K < 2^(2*s.r.K+2) := by
  have hR : (s.r.R:ℚ) < s.r.N := Window.ofRow_degree_lt s.index _ s.big
  have hl := s.r.large
  have hu := (s.r.scale_iff s.r.K).mp le_rfl
  have he : (s.r.R:ℚ)+1 ≤ 2^s.r.K := by linarith
  have hh : (1:ℚ) < 2^s.r.K := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  rw [pow_add,mul_comm 2 s.r.K,pow_mul]
  nlinarith [mul_pos (by positivity : (0:ℚ) < 2^s.r.K) (sub_pos.mpr hh)]

theorem root_upper {x c : ℕ} (hx : x^2 < 2^(c+1)) : (x:ℚ) ≤ 2^(c/2+1) := by
  have hm : x ≤ 2^(c/2+1) := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (Nat.zero_le _)
    rw [← pow_mul]
    exact hx.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast hm

theorem comparison (coeffs : CoefficientInput) : SizeInput := by
  intro A B c x ha hab hbc hx s P Q Ω values hg
  let H := (2:ℚ)^(A*s.r.k)*Ω / cost s.r A
  have ho := hg.1
  have hh : 0 < H := by unfold H cost; positivity
  have hp := p_value_bound s.r A B hh.le
    (fun j hj i hi => (coeffs A B c ha hab hbc s).1 j hj i hi Ω hg)
  have hq := q_value_bound s.r A (Nat.cast_nonneg x) hh.le (fun d hd =>
    le_trans (mul_le_mul_of_nonneg_left (root_upper hx)
      (mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [z_ge A]) _)))
      ((coeffs A B c ha hab hbc s).2 d hd Ω hg))
  have hb : (x:ℚ)*|(Q:ℚ)|+|(P:ℚ)| < (2:ℚ)^(A*s.r.k)*Ω := by
    rw [values.1,values.2]
    apply (add_le_add hq hp).trans_lt
    rw [← add_mul]
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right (count s)
      (by positivity : 0 < (2:ℚ)^(2*(A+3))*H))
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by unfold cost;positivity : 0 < cost s.r A).ne'
  have ep : |(P:ℚ)| = (P.natAbs:ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have eq : |(Q:ℚ)| = (Q.natAbs:ℚ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [ep,eq] at hb
  exact_mod_cast hb

end
end Series
end Approximation
end

section
namespace Approximation.Series
open Real
noncomputable section

def minA (i : Fin 5) : ℚ := (Window.rowData i).minA
def theta (i : Fin 5) : ℚ := (Window.rowData i).theta

def level (i : Fin 5) (y β : ℚ) : ℚ :=
  (Window.rowData i).gain - 0.010 - minA i * y + (minA i - 2)*β

variable {A B c : ℕ} (s : Setup A B c)

theorem row_min : minA s.index ≤ (A:ℚ)+2 ∧ minA s.index ≤ 18 ∧
    (c:ℚ)/2 ≤ theta s.index * ((B:ℚ)+2) := by
  have h := s.chosen
  rcases h with ⟨h,ha,_,hc⟩|⟨h,ha,_,hc⟩|⟨h,ha,_,hc⟩|⟨h,ha,_,hc⟩|⟨h,ha,_,hc,_⟩ <;>
    rw [h] <;> norm_num [minA,theta,Window.rowData] <;> constructor
  all_goals
    first
    | exact_mod_cast (by omega)
    | have hm := Nat.cast_le (α:=ℚ) |>.mpr hc
      push_cast at hm
      linarith

theorem setup_n (ha : 12 ≤ A) : (A:ℚ)*s.r.N = (B:ℚ)+2 :=
  mul_div_cancel₀ _ (by exact_mod_cast (show A ≠ 0 by omega))

def logBound (s : Setup A B c) (y β : ℚ) : ℚ :=
  s.r.N*(level s.index y β + 0.0017) + ((s.r.K:ℚ)+3)^2

theorem margin (ha : 12 ≤ A) {y β : ℚ} {i e : ℕ}
    (hy : y ≤ β - 1/10)
    (hi : (i:ℚ) ≤ s.r.N * (y + 1/131072))
    (he : (e:ℚ) ≤ ((B:ℚ)+2)*(s.r.t-β)+1) :
    logBound s y β + ((A:ℚ)+2)*i + e + (2*s.r.K+2:ℚ) + 2*((A:ℚ)+3) ≤
      (A:ℚ)*s.r.k + s.r.N*(Window.rowData s.index).gain := by
  have hN : 0 < s.r.N := by linarith [s.r.large]
  have hm := s.r.strict_margin (by positivity : (0:ℚ) ≤ (A:ℚ)+2) (row_min s).1 (row_min s).2.1
  have hu := (s.r.retained_weight (by omega : 0 < A) (setup_n s ha)).1
  have h₁ := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (A:ℚ)+2)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr (row_min s).1)) hN.le
  rw [← setup_n s ha] at he hu
  unfold logBound level
  linarith only [hm,hu,h₁,h₂,he,hN]

theorem budget_of_log (ha : 12 ≤ A) {y β : ℚ} {i e : ℕ} {v : ℚ}
    (hy : y ≤ β - 1/10)
    (hi : (i:ℚ) ≤ s.r.N * (y + 1/131072))
    (he : (e:ℚ) ≤ ((B:ℚ)+2)*(s.r.t-β)+1)
    (hv : v ≠ 0)
    (h : logb 2 |(v:ℝ)| ≤ (logBound s y β : ℝ)) :
    Budget s (|v| * z A ^ i * 2^e) := by
  intro Ω hg
  obtain ⟨ho,hg⟩ := hg
  have hm := Rat.cast_mono (K:=ℝ) (margin s ha hy hi he)
  push_cast at hm
  have hn : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  unfold z cost
  apply (le_div_iff₀ (by positivity)).mpr
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity)).mp
  simp (disch := positivity) only [Real.logb_pow, Real.logb_mul,
    Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  push_cast
  linarith only [hm,h,hg]

end
end Approximation.Series
end

section
namespace Approximation.Series
open Real Finset
noncomputable section

def entH (v : ℚ) : ℝ := (v:ℝ) * logb 2 |(v:ℝ)|
def entE (v w : ℚ) : ℝ := entH v - entH w - entH (v-w)
def entF (r : Window) (y : ℚ) : ℝ :=
  entE r.total y + ∑ j ∈ range (r.J+1), entE (y-(r.t-j-r.w j)) (r.w j)

def template (i : Fin 5) := Window.ofRow i 8000000 le_rfl
def MeshInput : Prop :=
  ∀ (i : Fin 5) (m : ℕ), m ≤ 600000 →
    let r := template i
    let y := (m:ℚ)/200000
    (∀ j ≤ r.J, y ≤ r.t-j-r.w j → entF r y ≤ level i y (r.t-j)) ∧
    (y ≤ r.total → entF r y ≤ level i y (r.t-theta i))

def Near (r : Window) (i : ℕ) (y : ℚ) : Prop :=
  0 ≤ y ∧ r.N*y ≤ (i:ℚ) ∧ (i:ℚ) ≤ r.N*(y + 1/200000) + 2

theorem Near.upper {r : Window} {i : ℕ} {y : ℚ} (h : Near r i y) :
    (i:ℚ) ≤ r.N*(y + 1/131072) := by
  linarith [h.2.2,r.large]

def Estimate (r : Window) (v : ℚ) (y : ℚ) : Prop :=
  logb 2 |(v:ℝ)| ≤ (r.N:ℝ)*(entF r y + 0.0017) + ((r.K:ℝ)+3)^2

def EntropyInput : Prop :=
  ∀ (r : Window), r.total ≤ 9/10 →
    (∀ j ≤ r.J, ∀ i < r.L j, r.C i ≠ 0 →
       ∀ y : ℚ, Near r i y → Estimate r (r.C i) y) ∧
    (∀ d ≤ r.R, revCoeff r d ≠ 0 →
       ∀ y : ℚ, Near r (r.R-d) y → Estimate r (revCoeff r d) y)

theorem mesh_round (r : Window) {i : ℕ} {b : ℚ} (hb : 0 ≤ b) (hb' : b ≤ 3)
    (hi : (i:ℚ) ≤ r.N*b + 2) :
    ∃ m : ℕ, m ≤ 600000 ∧ (m:ℚ)/200000 ≤ b ∧ Near r i ((m:ℚ)/200000) := by
  have hp : 0 < r.N := by linarith [r.large]
  let x := min ((i:ℚ)/r.N) b
  have hx : 0 ≤ x := le_min (by positivity) hb
  have hu : x ≤ b := min_le_right _ _
  have hl : r.N*x ≤ (i:ℚ) :=
    (le_div_iff₀' hp).mp (min_le_left _ _)
  have ht : (i:ℚ) ≤ r.N*x+2 := by
    unfold x
    rcases le_total ((i:ℚ)/r.N) b with h|h
    · rw [min_eq_left h, mul_div_cancel₀ _ hp.ne']
      linarith
    · rw [min_eq_right h]; exact hi
  let m := ⌊x*200000⌋₊
  have hm : (m:ℚ) ≤ x*200000 := Nat.floor_le (by positivity)
  have hl' : x*200000 < (m:ℚ)+1 := Nat.lt_floor_add_one _
  have hy : (m:ℚ)/200000 ≤ x := by linarith
  refine ⟨m,by exact_mod_cast (show (m:ℚ) ≤ 600000 by linarith),hy.trans hu,
    by positivity,(mul_le_mul_of_nonneg_left hy hp.le).trans hl,?_⟩
  have hM := mul_lt_mul_of_pos_left hl' hp
  linarith only [ht,hM,r.large]

theorem direct_round (r : Window) {j i : ℕ} (hj : j ≤ r.J) (hi : i < r.L j) :
    ∃ m : ℕ, m ≤ 600000 ∧ (m:ℚ)/200000 ≤ r.t-j-r.w j ∧ Near r i ((m:ℚ)/200000) := by
  have hw := r.widths j hj
  have hj' : (j:ℚ) ≤ r.J := by exact_mod_cast hj
  apply mesh_round
  · linarith [r.last]
  · linarith [r.top, Nat.cast_nonneg (α:=ℚ) j]
  · have hi' : (i:ℚ)+1 ≤ r.L j := by exact_mod_cast hi
    linarith [(r.lower_bounds j hj).2]

theorem table_ranges (i : Fin 5) : (template i).total ≤ 9/10 ∧
    (template i).total ≤ (template i).t-theta i-1/10 := by
  fin_cases i <;> norm_num [template,Window.ofRow,Window.total,Window.width,
    Window.rowData,Window.rowWidth,theta]

theorem reverse_round (r : Window) (h : r.total ≤ 9/10) (d : ℕ) :
    ∃ m : ℕ, m ≤ 600000 ∧ (m:ℚ)/200000 ≤ r.total ∧ Near r (r.R-d) ((m:ℚ)/200000) := by
  have hR := r.degree_bounds.2
  have hN := r.large
  have hi : ((r.R-d:ℕ):ℚ) ≤ r.R := by exact_mod_cast Nat.sub_le _ _
  apply mesh_round _ _ (by linarith) (by linarith)
  have ht : r.total ≥ 1/10 := by
    have hw : ∀ j, 0 ≤ r.width j := by
      intro j
      unfold Window.width
      split
      · next h => linarith [(r.widths j h).1]
      · exact le_rfl
    have h0 : 1/10 ≤ r.width 0 := by
      rw [Window.width,if_pos (Nat.zero_le _)]
      exact (r.widths 0 (Nat.zero_le _)).1
    unfold Window.total
    linarith [hw 1,hw 2]
  linarith

variable {A B c : ℕ} (s : Setup A B c)

theorem estimate_level {v y β : ℚ} (h : Estimate s.r v y)
    (h' : entF (template s.index) y ≤ level s.index y β) :
    logb 2 |(v:ℝ)| ≤ (logBound s y β : ℝ) := by
  have hF : entF s.r y ≤ (level s.index y β:ℝ) := h'
  have hp : 0 ≤ (s.r.N:ℝ) := Rat.cast_nonneg.mpr (by linarith [s.r.large])
  unfold logBound
  push_cast
  apply h.trans
  gcongr

end
end Approximation.Series
end

section
namespace Approximation.Series
open Real Finset
noncomputable section

theorem budget_zero {A B c : ℕ} (s : Setup A B c) : Budget s 0 := by
  intro Ω _
  unfold cost
  positivity

theorem coefficient_of_entropy (entropy : EntropyInput) (mesh : MeshInput) :
    CoefficientInput := by
  intro A B c ha _ _ s
  have htot : s.r.total ≤ 9/10 := (table_ranges s.index).1
  obtain ⟨hdirect,hrev⟩ := entropy s.r htot
  constructor
  · intro j hj i hi
    by_cases hv : s.r.C i = 0
    · rw [hv,abs_zero,zero_mul,zero_mul]
      exact budget_zero s
    obtain ⟨m,hm,hb,hy⟩ := direct_round s.r hj hi
    have he := hdirect j hj i hi hv _ hy
    have hm' := (mesh s.index m hm).1 j hj hb
    have hlog := estimate_level s (β:=s.r.t-j) he hm'
    have hwidth := (s.r.widths j hj).1
    rw [show z B ^ j = (2:ℚ)^((B+2)*j) from (pow_mul _ _ _).symm]
    apply budget_of_log s ha _ hy.upper _ hv hlog
    · linarith
    · push_cast
      linarith
  intro d hd
  by_cases hv : revCoeff s.r d = 0
  · rw [hv,abs_zero,zero_mul,zero_mul]
    exact budget_zero s
  obtain ⟨m,hm,hb,hy⟩ := reverse_round s.r htot d
  have he := hrev d hd hv _ hy
  have hm' := (mesh s.index m hm).2 hb
  have hlog := estimate_level s he hm'
  apply budget_of_log s ha _ hy.upper _ hv hlog
  · exact hb.trans (table_ranges s.index).2
  · have hc : ((c/2:ℕ):ℚ)*2 ≤ c := by exact_mod_cast Nat.div_mul_le_self _ _
    have hc' := (row_min s).2.2
    change ((c/2+1:ℕ):ℚ) ≤ ((B:ℚ)+2)*(s.r.t-(s.r.t-theta s.index))+1
    rw [Nat.cast_add,Nat.cast_one]
    linarith

theorem size_of_entropy (entropy : EntropyInput) (mesh : MeshInput) : SizeInput :=
  comparison (coefficient_of_entropy entropy mesh)

end
end Approximation.Series
end

section
namespace Approximation.Series
open Real Finset
noncomputable section

theorem join_fall (x : ℚ) (m K : ℕ) :
    fallingBinom x m * fallingBinom (x-(m+1:ℕ)) K * (x-m) * (K.factorial:ℚ) =
      fallingBinom x (m+1+K) * ((m+1+K).descFactorial (K+1) : ℚ) := by
  have hp : ∏ i ∈ range (m+1+K), (x-i) = (∏ i ∈ range m, (x-i)) * (x-m) *
      ∏ i ∈ range K, (x-(m+1:ℕ)-i) := by
    rw [prod_range_add,prod_range_succ]
    refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
    rw [Nat.cast_add]
    ring
  have he := Nat.factorial_mul_descFactorial (show K+1 ≤ m+1+K by omega)
  rw [show m+1+K-(K+1)=m by omega] at he
  have hf : ((m+1+K).descFactorial (K+1) : ℚ) =
      ((m+1+K).factorial:ℚ) / m.factorial := by
    rw [eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero m : (m.factorial:ℚ) ≠ 0),mul_comm]
    exact_mod_cast he
  have hn : (K.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hn' : ((m+1+K).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [fallingBinom,fallingBinom,fallingBinom,hp,hf]
  field_simp

theorem restore (x : ℚ) (m K : ℕ) (hx : 1/2 ≤ |x-m|) (hw : m+1+K ≤ 2^K) :
    |fallingBinom x m * fallingBinom (x-(m+1:ℕ)) K| ≤ (2:ℚ)^(K*(K+1)+1) * |fallingBinom x (m+1+K)| := by
  have hm : ((m+1+K).descFactorial (K+1):ℚ) ≤ (2:ℚ)^(K*(K+1)) := by
    rw [pow_mul]
    exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hw (K+1))
  have hf : 1 ≤ (K.factorial:ℚ) := by exact_mod_cast Nat.factorial_pos K
  have he := congrArg abs (join_fall x m K)
  rw [abs_mul,abs_mul _ (x-m),abs_mul _ ((m+1+K).descFactorial (K+1):ℚ),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) K.factorial),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℚ) ((m+1+K).descFactorial (K+1)))] at he
  have hlo := mul_le_mul_of_nonneg_left
    (show (1:ℚ)/2 ≤ |x-m| * K.factorial from
      (by simpa using mul_le_mul hx hf (by norm_num) (abs_nonneg _)))
    (abs_nonneg (fallingBinom x m * fallingBinom (x-(m+1:ℕ)) K))
  rw [← mul_assoc _ |x-m|,he] at hlo
  have hhi := mul_le_mul_of_nonneg_left hm (abs_nonneg (fallingBinom x (m+1+K)))
  rw [pow_succ]
  linarith

def split (r : Window) (Y : ℚ) : ℚ :=
  fallingBinom (Y-r.L 0) (r.k-r.L 0) * fallingBinom (Y-(r.k+1:ℕ)) r.K

theorem restore_window (r : Window) {Y : ℚ} (hY : 1/2 ≤ |Y-r.k|) :
    |split r Y| ≤ (2:ℚ)^(r.K*(r.K+1)+1) * |fallingBinom (Y-r.L 0) (r.W 0)| := by
  have hl := r.retained_range.1.le
  have hw : r.k-r.L 0+1+r.K = r.W 0 := by
    have := r.width_endpoint 0 (Nat.zero_le _)
    have := r.retained_range.2.2
    omega
  have he : r.W 0 ≤ 2^r.K := by
    have hu := (r.width_bounds 0 (Nat.zero_le _)).2
    have hh := (r.widths 0 (Nat.zero_le _)).2
    have hN : 0 < r.N := by linarith [r.large]
    exact_mod_cast (show (r.W 0:ℚ) ≤ 2^r.K by
      linarith [mul_lt_mul_of_pos_left hh hN,(r.scale_iff r.K).mp le_rfl,r.large])
  have h := restore (Y-r.L 0) (r.k-r.L 0) r.K
    (by rw [Nat.cast_sub hl,sub_sub_sub_cancel_right];exact hY) (by omega)
  rw [hw, Nat.cast_add, Nat.cast_sub hl,
      show Y-r.L 0-((r.k:ℚ)-r.L 0+↑(1:ℕ)) = Y-↑(r.k+1:ℕ) by push_cast;ring] at h
  exact h

def LogLE (v : ℚ) (b : ℝ) : Prop := v ≠ 0 → logb 2 |(v:ℝ)| ≤ b

theorem LogLE.mul {v w : ℚ} {a b : ℝ} (h : LogLE v a) (g : LogLE w b) : LogLE (v*w) (a+b) := by
  intro hn
  have hv := left_ne_zero_of_mul hn
  have hw := right_ne_zero_of_mul hn
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw
  rw [Rat.cast_mul,abs_mul,logb_mul (abs_ne_zero.mpr hv') (abs_ne_zero.mpr hw')]
  exact add_le_add (h hv) (g hw)

theorem LogLE.transfer {v w : ℚ} {a : ℝ} {k : ℕ} (h : LogLE w a)
    (g : |v| ≤ (2:ℚ)^k*|w|) : LogLE v (a+k) := by
  intro hv
  have hw : w ≠ 0 := by
    intro he
    rw [he,abs_zero,mul_zero] at g
    exact (abs_pos.mpr hv).not_ge g
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hw' : (w:ℝ) ≠ 0 := by exact_mod_cast hw
  have hr := Rat.cast_mono (K:=ℝ) g
  push_cast at hr
  apply (logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (abs_pos.mpr hv') hr).trans
  rw [logb_mul (by positivity) (abs_ne_zero.mpr hw'),logb_pow,logb_self_eq_one (by norm_num)]
  linarith [h hw]

end
end Approximation.Series
end

section
namespace Approximation.Series
open Finset Real
noncomputable section

def allowance (N : ℚ) (K : ℕ) : ℝ := (N:ℝ)*0.000425 + (K:ℝ)+1

def FactorInput : Prop :=
  ∀ (N : ℚ) (K : ℕ), 8000000 ≤ N → 4*N ≤ 2^K →
  ∀ (V : ℚ) (s : ℕ) (p q : ℚ),
    |p| ≤ 3 → |q| ≤ 3 → |p-q| ≤ 3 →
    |V-N*p| ≤ N/200000+8 →
    |(s:ℚ)-N*q| ≤ N/200000+8 →
    |V-s-N*(p-q)| ≤ N/200000+8 →
    LogLE (fallingBinom V s) ((N:ℝ)*entE p q + allowance N K)

theorem total_lo (r : Window) : 0 ≤ r.total := by
  have hw : ∀ j, 0 ≤ r.width j := by
    intro j
    unfold Window.width
    split
    · next h => linarith [(r.widths j h).1]
    · exact le_rfl
  unfold Window.total
  exact add_nonneg (add_nonneg (hw _) (hw _)) (hw _)

def ax (r : Window) (y : ℚ) (j : ℕ) := entE (y-(r.t-j-r.w j)) (r.w j)

theorem full_factor (bound : FactorInput) (r : Window) {y Y δ : ℚ} {i j : ℕ}
    (hy : Near r i y) (hu : y ≤ 3) (hj : j ≤ r.J)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hY : Y = i+δ) :
    LogLE (fallingBinom (Y-r.L j) (r.W j)) ((r.N:ℝ)*ax r y j + allowance r.N r.K) := by
  apply bound r.N r.K r.large ((r.scale_iff _).mp le_rfl)
  all_goals
    obtain ⟨hw,hw'⟩ := r.widths j hj
    have hJ : (j:ℚ) ≤ r.J := by exact_mod_cast hj
    have h₀ := Nat.cast_nonneg (α:=ℚ) j
    obtain ⟨hy₀,hy₁,hy₂⟩ := hy
    obtain ⟨h₁,h₂⟩ := r.lower_bounds j hj
    obtain ⟨h₃,h₄⟩ := r.width_bounds j hj
  all_goals rw [abs_le]
  all_goals constructor <;> linarith [r.top,r.last,r.large]

theorem padded_factor (bound : FactorInput) (r : Window) {y Y δ : ℚ} {i : ℕ}
    (hy : Near r i y) (hu : y ≤ 3) (j : ℕ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1/2) (hY : Y = i+δ) :
    LogLE (fallingBinom (Y-r.L j) (r.W j))
      ((r.N:ℝ)*(if j ≤ r.J then ax r y j else 0) + allowance r.N r.K) := by
  split
  · next hj => exact full_factor bound r hy hu hj hd hd' hY
  · next hj =>
    intro _
    have hn : 0 ≤ (r.N:ℝ) := Rat.cast_nonneg.mpr (by linarith [r.large])
    simp [Window.W,hj,fallingBinom,allowance]
    positivity

theorem log_gap (bound : FactorInput) (r : Window) {y Y δ : ℚ} {i : ℕ}
    (hy : Near r i y) (hu : y ≤ 3) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hY : Y = i+δ) (hk : 1/2 ≤ |Y-r.k|) :
    LogLE (gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) Y)
      ((r.N:ℝ)*(∑ j ∈ range (r.J+1), ax r y j) +
        3*allowance r.N r.K + ↑(r.K*(r.K+1)+1:ℕ)) := by
  have h := fun j => padded_factor bound r hy hu j hd hd' hY
  have h₀ := (h 0).transfer (restore_window r hk)
  have he := (h₀.mul (h 1)).mul (h 2)
  have hr := r.rows
  have es : (∑ j ∈ range (r.J+1), ax r y j) =
      (if 0 ≤ r.J then ax r y 0 else 0) + (if 1 ≤ r.J then ax r y 1 else 0)
      + (if 2 ≤ r.J then ax r y 2 else 0) := by
    have hc : r.J = 0 ∨ r.J = 1 ∨ r.J = 2 := by omega
    rcases hc with hc|hc|hc <;> rw [hc] <;> norm_num [sum_range_succ]
  rw [es]
  convert he using 1
  · rfl
  ring

theorem joined (bound : FactorInput) (r : Window) {y Y δ : ℚ} {i n : ℕ}
    (hy : Near r i y) (hu : y ≤ 3) (hd : 0 ≤ δ) (hd' : δ ≤ 1/2)
    (hY : Y = i+δ) (hk : 1/2 ≤ |Y-r.k|)
    (h : LogLE (halfChoose r.R n) ((r.N:ℝ)*entE r.total y + allowance r.N r.K)) :
    ∀ v : ℚ, v = halfChoose r.R n *
      gapPoly (r.L 0) r.k r.K (r.L 1) (r.W 1) (r.L 2) (r.W 2) Y →
      v ≠ 0 → Estimate r v y := by
  rintro _ rfl hn
  have g := h.mul (log_gap bound r hy hu hd hd' hY hk) hn
  unfold Estimate entF
  unfold allowance ax at g
  push_cast at g ⊢
  linarith [Nat.cast_nonneg (α:=ℝ) r.K]

end
end Approximation.Series
end

section
namespace Approximation.Series
open Finset Real
noncomputable section

theorem direct_half (bound : FactorInput) (r : Window) (ht : r.total ≤ 9/10)
    {y : ℚ} {i : ℕ} (hy : Near r i y) (hu : y ≤ 3) :
    LogLE (halfChoose r.R i) ((r.N:ℝ)*entE r.total y + allowance r.N r.K) := by
  apply bound r.N r.K r.large ((r.scale_iff _).mp le_rfl) ((r.R:ℚ)+1/2) i
  all_goals
    obtain ⟨h₀,h₁,h₂⟩ := hy
    obtain ⟨h₃,h₄⟩ := r.degree_bounds
    rw [abs_le]
    constructor <;> linarith [r.large,total_lo r]

theorem reverse_half (bound : FactorInput) (r : Window) (ht : r.total ≤ 9/10)
    {y : ℚ} {d : ℕ} (hd : d ≤ r.R) (hy : Near r (r.R-d) y) (hu : y ≤ 3) :
    LogLE (halfChoose r.R d) ((r.N:ℝ)*entE r.total y + allowance r.N r.K) := by
  have he : entE r.total y = entE r.total (r.total-y) := by
    unfold entE
    rw [sub_sub_cancel]
    ring
  rw [he]
  apply bound r.N r.K r.large ((r.scale_iff _).mp le_rfl) ((r.R:ℚ)+1/2) d
  all_goals
    obtain ⟨h₀,h₁,h₂⟩ := hy
    rw [Nat.cast_sub hd] at h₁ h₂
    obtain ⟨h₃,h₄⟩ := r.degree_bounds
    rw [abs_le]
    constructor <;> linarith [r.large,total_lo r]

theorem direct_lt (r : Window) {j i : ℕ} (hj : j ≤ r.J) (hi : i < r.L j) : i < r.k := by
  by_cases h : j = 0
  · rw [h] at hi
    exact hi.trans r.retained_range.1
  · have := r.disjoint (show 0<j by omega) hj
    have := r.room j hj
    have := r.retained_range
    omega

theorem direct_estimate (bound : FactorInput) (r : Window) (ht : r.total ≤ 9/10)
    {j i : ℕ} (hj : j ≤ r.J) (hi : i < r.L j) (hv : r.C i ≠ 0)
    {y : ℚ} (hy : Near r i y) : Estimate r (r.C i) y := by
  have hk := direct_lt r hj hi
  have hu : y ≤ 3 := by
    have h₁ := (r.upper_bounds 0 (Nat.zero_le _)).1
    have h₂ : (i:ℚ) < r.U 0 := by exact_mod_cast hk.trans r.retained_range.2.1
    rw [Nat.cast_zero,sub_zero] at h₁
    apply le_trans _ r.top
    exact le_of_mul_le_mul_left (hy.2.1.trans (h₂.le.trans h₁)) (by linarith [r.large])
  have hdist : 1/2 ≤ |(i:ℚ)-r.k| := by
    have hm : (i:ℚ)+1 ≤ r.k := by exact_mod_cast hk
    linarith [neg_le_abs ((i:ℚ)-r.k)]
  exact joined bound r hy hu le_rfl (by norm_num) (add_zero _).symm hdist
    (direct_half bound r ht hy hu) (r.C i) rfl hv

theorem reverse_estimate (bound : FactorInput) (r : Window) (ht : r.total ≤ 9/10)
    {d : ℕ} (hd : d ≤ r.R) (hv : revCoeff r d ≠ 0)
    {y : ℚ} (hy : Near r (r.R-d) y) : Estimate r (revCoeff r d) y := by
  have hu : y ≤ 3 := by
    have h₁ : ((r.R-d:ℕ):ℚ) ≤ r.R := by exact_mod_cast Nat.sub_le _ _
    have hl := (hy.2.1.trans h₁).trans (r.degree_lt ht).le
    apply le_of_mul_le_mul_left _ (by linarith [r.large] : 0 < r.N)
    linarith [r.large]
  have he : (r.R:ℚ)+1/2-d = ((r.R-d:ℕ):ℚ)+1/2 := by rw [Nat.cast_sub hd];ring
  have hdist : 1/2 ≤ |(r.R:ℚ)+1/2-d-r.k| := by
    rw [he]
    rcases le_or_gt r.k (r.R-d) with h|h
    · have hl : (r.k:ℚ) ≤ (r.R-d:ℕ) := by exact_mod_cast h
      exact le_trans (by linarith) (le_abs_self _)
    · have hl : ((r.R-d:ℕ):ℚ)+1 ≤ r.k := by exact_mod_cast h
      exact le_trans (by linarith) (neg_le_abs _)
  exact joined bound r hy hu (by norm_num) le_rfl he hdist
    (reverse_half bound r ht hd hy hu) (revCoeff r d) rfl hv

theorem entropy_of_factor (bound : FactorInput) : EntropyInput := by
  intro r ht
  exact ⟨fun _ hj _ hi hv _ hy => direct_estimate bound r ht hj hi hv hy,
    fun _ hd hv _ hy => reverse_estimate bound r ht hd hv hy⟩

theorem size_of_factor (bound : FactorInput) (mesh : MeshInput) : SizeInput :=
  size_of_entropy (entropy_of_factor bound) mesh

end
end Approximation.Series
end

section
namespace Approximation.Series
open Real
noncomputable section

private def H (x : ℝ) := x * log x

private theorem Hneg (x : ℝ) : H (-x) = -H x := by simp [H]

private theorem log2_lower : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div (by norm_num) (by norm_num), log_one] at h
  linarith

private theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * log y - H x ≤ y - x := by
  rcases hx.eq_or_lt with h|h
  · subst x; simp [H,hy.le]
  have hl := log_le_sub_one_of_pos (div_pos hy h)
  rw [log_div hy.ne' h.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at hm
  exact hm

private theorem small_cross {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x+y ≤ 1/131072) : |H x+H y| ≤ 18/131072 * log 2 := by
  have he : log ((2:ℝ)^18)⁻¹ = -18*log 2 := by
    rw [log_inv,log_pow];norm_num
  have hp : 0 < ((2:ℝ)^18)⁻¹ := by positivity
  have h₁ := tangent hx hp
  have h₂ := tangent hy hp
  rw [he] at h₁ h₂
  norm_num at h₁ h₂
  have ht := mul_le_mul_of_nonneg_left hs (by linarith [log2_lower] : 0 ≤ 18*log 2-1)
  rw [abs_le]
  constructor
  · linarith
  · have a := mul_nonpos_of_nonneg_of_nonpos hx (log_nonpos hx (by linarith : x ≤ 1))
    have b := mul_nonpos_of_nonneg_of_nonpos hy (log_nonpos hy (by linarith : y ≤ 1))
    unfold H;linarith [log2_lower]

private theorem Hmon {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : H x ≤ x * log y := by
  rcases hx.eq_or_lt with he|he
  · subst x; simp [H]
  exact mul_le_mul_of_nonneg_left (log_le_log he h) hx

private theorem small_pos {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 4)
    (hxy : x ≤ y) (hd : y-x ≤ 1/131072) : |H y - H x| ≤ 18/131072 * log 2 := by
  have hd' := sub_nonneg.mpr hxy
  have hl := (abs_le.mp (small_cross hd' le_rfl (by linarith))).1
  have hz : H 0 = 0 := by simp [H]
  rw [abs_le]
  constructor
  · have h₁ := Hmon hx hxy
    have h₂ := Hmon hd' (by linarith : y-x ≤ y)
    rw [show H y = y*log y from rfl]
    linarith
  · have he : log 4 = 2*log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow];norm_num
    have hb := mul_le_mul_of_nonneg_left hd (by linarith [log2_lower] : 0 ≤ 2*log 2)
    rcases (hx.trans hxy).eq_or_lt with h|h
    · subst y; have : x = 0 := by linarith
      subst x;rw [sub_self];linarith [log2_lower]
    · have hc := tangent hx h
      have hu := mul_le_mul_of_nonneg_right (log_le_log h hy) hd'
      rw [he] at hu
      rw [show H y = y*log y from rfl]
      linarith [log2_lower]

private theorem Hclose {x y : ℝ} (hx : -4 ≤ x) (hy : y ≤ 4)
    (hxy : x ≤ y) (hd : y-x ≤ 1/131072) : |H y - H x| ≤ 18/131072 * log 2 := by
  rcases le_total 0 x with h|h
  · exact small_pos h hy hxy hd
  rcases le_total 0 y with g|g
  · have e := small_cross g (neg_nonneg.mpr h) (by linarith)
    rwa [Hneg,← sub_eq_add_neg] at e
  have e := small_pos (neg_nonneg.mpr g) (neg_le.mpr hx) (neg_le_neg hxy) (by linarith)
  rwa [Hneg,Hneg,neg_sub_neg] at e

theorem entH_close {x y : ℚ} (hx : |x| ≤ 4) (hy : |y| ≤ 4) (hd : |x-y| ≤ 1/131072) :
    |entH x - entH y| ≤ 18/131072 := by
  have hx' := Rat.cast_mono (K:=ℝ) hx
  have hy' := Rat.cast_mono (K:=ℝ) hy
  have hd' := Rat.cast_mono (K:=ℝ) hd
  push_cast at hx' hy' hd'
  unfold entH logb
  rw [log_abs,log_abs,← mul_div_assoc,← mul_div_assoc,← sub_div,abs_div,
    abs_of_pos (by linarith [log2_lower] : 0 < log 2),div_le_iff₀ (by linarith [log2_lower])]
  rcases le_total (y:ℝ) (x:ℝ) with h|h
  · exact Hclose (abs_le.mp hy').1 (abs_le.mp hx').2 h (abs_le.mp hd').2
  · rw [abs_sub_comm]
    exact Hclose (abs_le.mp hx').1 (abs_le.mp hy').2 h (by linarith [(abs_le.mp hd').1])

end
end Approximation.Series
end

section
namespace Approximation.Series
open Real Finset
noncomputable section

def Rounded : Prop :=
  ∀ (V : ℚ) (s : ℕ), ∃ p : ℚ, |p-V| ≤ 1 ∧
    LogLE (fallingBinom V s) (entE p s + logb 2 ((s:ℝ)+1))

theorem Hscale (a x : ℚ) (ha : 0 < a) :
    entH (a*x) = (a:ℝ)*entH x + (a:ℝ)*x*logb 2 a := by
  by_cases hx : x = 0
  · simp [hx,entH]
  have ha' : 0 < (a:ℝ) := Rat.cast_pos.mpr ha
  have hx' : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  simp only [entH,logb_abs,Rat.cast_mul,logb_mul ha'.ne' hx']
  ring

theorem Escale (a x y : ℚ) (ha : 0 < a) :
    entE (a*x) (a*y) = (a:ℝ)*entE x y := by
  rw [entE,entE,← mul_sub,Hscale _ _ ha,Hscale _ _ ha,Hscale _ _ ha,Rat.cast_sub]
  ring

theorem near_log {N x y : ℚ} (hn : 8000000 ≤ N) (hy : |y| ≤ 3)
    (hx : |x-N*y| ≤ N/200000+9) :
    |entH (x/N) - entH y| ≤ 18/131072 := by
  have hp : 0 < N := by linarith
  have hδ : |x/N-y| ≤ 1/131072 := by
    rw [div_sub' hp.ne', abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  exact entH_close (by rw [abs_le] at *;constructor <;> linarith) (by linarith) hδ

theorem factor_of_rounded (h : Rounded) : FactorInput := by
  intro N K hn hk V s p q hp hq hd h₁ h₂ h₃
  obtain ⟨v,hv,hh⟩ := h V s
  have hN : 0 < N := by linarith
  have hN' : 0 < (N:ℝ) := Rat.cast_pos.mpr hN
  have ha := near_log hn hp (x:=v) (by
    rw [abs_le] at hv h₁ ⊢;constructor <;>linarith)
  have hb := near_log hn hq (x:=s) (by linarith)
  have hc := near_log hn hd (x:=v-s) (by
    rw [abs_le] at hv h₃ ⊢;constructor <;>linarith)
  rw [sub_div] at hc
  have he : entE (v/N) (s/N) ≤ entE p q + 0.000425 := by
    unfold entE
    linarith [(abs_le.mp ha).2,(abs_le.mp hb).1,(abs_le.mp hc).1]
  have hm := mul_le_mul_of_nonneg_left he hN'.le
  rw [← Escale _ _ _ hN,mul_div_cancel₀ _ hN.ne',mul_div_cancel₀ _ hN.ne'] at hm
  have hs : (s:ℚ)+1 ≤ 2^K := by
    have hq' := mul_le_mul_of_nonneg_left (abs_le.mp hq).2 hN.le
    linarith [(abs_le.mp h₂).2]
  have hs' := Rat.cast_mono (K:=ℝ) hs
  push_cast at hs'
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hs'
  rw [logb_pow, logb_self_eq_one (by norm_num)] at hl
  intro hv'
  unfold allowance
  linarith [hh hv']

end
end Approximation.Series
end

section
namespace Approximation.Series
open Real Finset
noncomputable section

def mass (a b i : ℕ) := a^i * b^(a+b-i) * (a+b).choose i

theorem increasing {a b i : ℕ} (hi : i < a) : mass a b i ≤ mass a b (i+1) := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < i+1)
  have h : b*(i+1) ≤ a*(a+b-i) := by
    exact (Nat.mul_le_mul_left b hi).trans (by rw [mul_comm b];exact Nat.mul_le_mul_left _ (by omega))
  have hs : a+b-i = (a+b-(i+1))+1 := by omega
  have g := Nat.mul_le_mul_left (a^i*b^(a+b-(i+1))*(a+b).choose i) h
  unfold mass
  calc
    _ = a^i*b^(a+b-(i+1))*(a+b).choose i * (b*(i+1)) := by rw [hs,pow_succ];ring
    _ ≤ _ := g
    _ = a^i*b^(a+b-(i+1))*a * ((a+b).choose i * (a+b-i)) := by ring
    _ = _ := by rw [← Nat.choose_succ_right_eq,pow_succ a];ring

theorem to_mode (a b i : ℕ) (hi : i ≤ a) : mass a b i ≤ mass a b a := by
  have e : ∀ j ≥ i, j ≤ a → mass a b i ≤ mass a b j := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => intro;exact le_rfl
    | succ j _ ih => intro h;exact (ih (by omega)).trans (increasing h)
  exact e a hi le_rfl

theorem mode (a b i : ℕ) (hi : i ≤ a+b) : mass a b i ≤ mass a b a := by
  rcases le_total i a with h|h
  · exact to_mode _ _ _ h
  have eq (j : ℕ) (hj : j ≤ a+b) : mass a b j = mass b a (a+b-j) := by
    rw [mass,mass,add_comm b a,Nat.sub_sub_self hj,Nat.choose_symm hj,mul_comm (a^j)]
  rw [eq i hi,eq a (by omega),Nat.add_sub_cancel_left]
  exact to_mode _ _ _ (by omega)

theorem mass_bounds (a b : ℕ) :
    mass a b a ≤ (a+b)^(a+b) ∧ (a+b)^(a+b) ≤ (a+b+1)*mass a b a := by
  have hm : (a+b)^(a+b) = ∑ i ∈ range (a+b+1), mass a b i := by
    simp [add_pow,mass]
  rw [hm]
  constructor
  · exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  · simpa using sum_le_card_nsmul (range (a+b+1)) (mass a b) (mass a b a)
      (fun i hi => mode a b i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem choose_entropy {n k : ℕ} (h : k ≤ n) :
    logb 2 (n.choose k:ℝ) ≤ entE n k ∧
    entE n k ≤ logb 2 (n.choose k:ℝ) + logb 2 ((n:ℝ)+1) := by
  have hp (i : ℕ) : (0:ℝ) < (i:ℝ)^i := by cases i <;> simp; positivity
  have hn := Nat.choose_ne_zero h
  have hc : (0:ℝ) < n.choose k := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm := mass_bounds k (n-k)
  rw [mass,Nat.add_sub_of_le h] at hm
  have ha := Nat.cast_le (α:=ℝ) |>.mpr hm.1
  have hb := Nat.cast_le (α:=ℝ) |>.mpr hm.2
  push_cast at ha hb
  have hp₁ := hp k
  have hp₂ := hp (n-k)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) ha
  have hu := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (hp n) hb
  simp (disch := positivity) only [logb_mul,logb_pow] at hl hu
  rw [entE,← Nat.cast_sub h]
  simp only [entH,Rat.cast_natCast,logb_abs]
  constructor <;> linarith

end
end Approximation.Series
end

end BBM.Squares
