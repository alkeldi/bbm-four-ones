import Cubes.Reciprocity.Factorization
import Cubes.Reciprocity.Supplements

/-! Cubic reciprocity for primary denominators and the unit and ramified-prime corrections. -/

namespace BBM.Transfer.Eisen
local instance : IsDomain E := domain
variable {x y z : E} {f g : E →* E}

def Normal (a a₀ : E) (j u : ℕ) : Prop :=
  a = w^j * (1-w)^u * a₀ ∨ a = -(w^j * (1-w)^u * a₀)

lemma Normal.dvd {a a₀ : E} {j u : ℕ} (h : Normal a a₀ j u) : a₀ ∣ a := by
  rcases h with rfl|rfl
  · exact dvd_mul_left _ _
  · exact dvd_neg.mpr (dvd_mul_left _ _)

lemma inert_lam {q : ℕ} [hq : Fact q.Prime] (h : q%3=2) :
    inert q h (1-w) = ε (weight (-(q:E)).re) := by
  have h3 : ¬(q:ℤ) ∣ -3 := by
    rw [dvd_neg]
    have hn : ¬ q ∣ 3 := by
      rw [Nat.prime_dvd_prime_iff_eq hq.out (by decide : Nat.Prime 3)]
      omega
    exact_mod_cast hn
  have hr := inert_rat h (-3) h3
  push_cast at hr
  have hw : inert q h w = ε (weight ((-(q:E)).norm)) := (Den.inertP h).wval
  rw [←inert_four h (1-w),show (4:ℕ)=2*2 by decide,pow_mul,←map_pow,
    show (1-w)^2 = -3*w by decide +kernel, map_mul,hr,one_mul,hw,eps_pow]
  apply eps_eq
  have ha := (prim_iff.mp (Den.inertP h).primary).1
  simp only [QuadraticAlgebra.re_neg,QuadraticAlgebra.re_natCast] at ha ⊢
  rw [QuadraticAlgebra.norm_neg,QuadraticAlgebra.norm_natCast,
    show (q:ℤ)^2 = -(q:ℤ) * -(q:ℤ) by ring]
  have he := weight_mul ha ha
  omega

lemma weight_re_mul (hx : (3:E) ∣ x-1) (hy : (3:E) ∣ y-1) :
    weight (x*y).re %3 = (weight x.re+weight y.re)%3 := by
  obtain ⟨h1,h2⟩ := prim_iff.mp hx
  obtain ⟨h3,h4⟩ := prim_iff.mp hy
  have h := weight_mul h1 h3
  have he : (9:ℤ) ∣ x.im*y.im := mul_dvd_mul (show (3:ℤ) ∣ x.im by omega)
    (show (3:ℤ) ∣ y.im by omega)
  change weight (x.re*y.re+ -1*x.im*y.im)%3 = _
  rw [neg_one_mul,neg_mul]
  unfold weight at *
  omega

lemma Den.lam (d : Den x f) : f (1-w) = ε (weight x.re) := by
  induction d with
  | one => rfl
  | split P => exact split_lam P
  | inertP h => exact inert_lam h
  | mul dx dy hi hj =>
    rw [MonoidHom.mul_apply,hi,hj,←eps_add]
    exact eps_eq (weight_re_mul dx.primary dy.primary).symm

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma inert_inert (h : p%3=2) (k : q%3=2) :
    inert p h (q:E) = inert q k (p:E) := by
  by_cases he : p=q
  · subst q; rfl
  have h1 : ¬(p:ℤ) ∣ (q:ℤ) := by
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp he
  have h2 : ¬(q:ℤ) ∣ (p:ℤ) := by
    exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp (Ne.symm he)
  simpa using (inert_rat h q h1).trans (inert_rat k p h2).symm

lemma Den.split_rec (P : Cubic E p) (d : Den y g) :
    splitC P y = g (-P.J) := by
  induction d with
  | one => simp
  | @split q hq T =>
    rw [neg_char _ (split_four P),neg_char _ (split_four T)]
    by_cases h : p=q
    · subst q; exact split_same P T
    · exact P.reciprocity T h
  | inertP h =>
    rw [neg_char _ (split_four P),neg_char _ (Den.inertP h).four,splitC_apply,map_natCast]
    exact (inert_split h P).symm
  | mul _ _ hi hj => rw [map_mul,hi,hj,MonoidHom.mul_apply]

lemma Den.inert_rec (h : p%3=2) (d : Den y g) :
    inert p h y = g (-(p:E)) := by
  induction d with
  | one => simp
  | split P =>
    change (inert p h).toMonoidHom _ = _
    rw [neg_char _ (Den.inertP h).four,neg_char _ (split_four P),splitC_apply,map_natCast]
    exact inert_split h P
  | inertP k =>
    change (inert p h).toMonoidHom _ = _
    rw [neg_char _ (Den.inertP h).four,neg_char _ (Den.inertP k).four]
    exact inert_inert h k
  | mul _ _ hi hj => rw [map_mul,hi,hj,MonoidHom.mul_apply]

theorem Den.reciprocity (d : Den x f) (e : Den y g) : f y = g x := by
  induction d with
  | one => simp
  | split P => exact Den.split_rec P e
  | inertP h => exact Den.inert_rec h e
  | mul _ _ hi hj => rw [MonoidHom.mul_apply,hi,hj,map_mul]

lemma Den.rewrite (d : Den x f) {a a₀ : E} {j u : ℕ} (h : Normal a a₀ j u) :
    f a = ε (j*weight x.norm+u*weight x.re) * f a₀ := by
  have he : f a = f (w^j*(1-w)^u*a₀) := by
    rcases h with h|h
    · rw [h]
    · rw [h,neg_char _ d.four]
  rw [he,map_mul,map_mul,map_pow,map_pow,d.wval,d.lam,eps_pow,eps_pow,←eps_add]

theorem exchange (d : Den x f) (e : Den y g)
    {a b : E} {j u i : ℕ} (ha : Normal a x j u) (hb : Normal b y i 0) :
    g a = f b * ε (j*weight y.norm+u*weight y.re-i*weight x.norm) := by
  rw [e.rewrite ha,d.rewrite hb,Nat.cast_zero,zero_mul,add_zero,
    Den.reciprocity d e,mul_right_comm (ε _),←eps_add]
  rw [show (i:ℤ)*weight x.norm+(j*weight y.norm+u*weight y.re-i*weight x.norm) =
    j*weight y.norm+u*weight y.re by ring]

end BBM.Transfer.Eisen
