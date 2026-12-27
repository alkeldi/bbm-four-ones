import BBM.Squares.ResidueFamilies.CharacterTests
import BBM.Squares.ResidueFamilies.Sieve

/-!
# Three residue families modulo 5040

Sieve the exponents and rule out exceptional classes by quadratic characters.
The conclusion allows each of the three possible choices of the repeated pair.
-/

namespace BBM.Squares

open Reduction (Family Families Expansion Large)
open Lifting (rep rep_mod lift_digit limit_eq jacobi_of_prime_casts)

namespace ResidueFamilies

/-! ## Combining the sieve and the exceptional triples -/

section
namespace Sieve
open Plain

def CenterInput : Prop := ∀ x a b c, Large x a b c → c%2=1 → a≠3 →
    (norm 55440 a b c ∈ free55440 ∨ norm 720720 a b c ∈ free720720 ∨
      (a < 5040 ∧ norm 27720 a b c ∈ low)) → False

private theorem euler_eq (y p : ℕ) :
    euler y p = y^((p-1)/2) % p := by
  unfold euler
  dsimp only
  split
  · rfl
  · rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add,
      Nat.mod_add_div]

theorem square_ok {x a b c m : ℕ} (hs : x^2=1+2^a+2^b+2^c)
    (hm : m ∈ periods) :
    passes (1+2^(a%m)+2^(b%m)+2^(c%m)) (tests m) = true := by
  let N := 1+2^(a%m)+2^(b%m)+2^(c%m)
  suffices ∀ l : List ℕ, (∀ p ∈ l, p ∈ tests m) → passes N l = true from
    this _ (fun _ hp => hp)
  intro l
  induction l with
  | nil => intro; rfl
  | cons p t ih =>
    intro hl
    rw [passes,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,beq_iff_eq,euler_eq]
    refine ⟨?_,ih (fun _ hp => hl _ (List.mem_cons_of_mem p hp))⟩
    obtain ⟨hprime,ho,hpow⟩ := valid m hm p (hl _ List.mem_cons_self)
    have : Fact p.Prime := ⟨hprime⟩
    have : Fact (1 < p) := ⟨hprime.one_lt⟩
    have he : (2:ZMod p)^m = 1 := by
      have hh := congrArg (fun n : ℕ => (n:ZMod p)) hpow
      simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hh
    have hN : (N:ZMod p) = (x:ZMod p)^2 := by
      rw [← Nat.cast_pow, hs]
      unfold N
      push_cast
      rw [pow_eq_pow_mod a he, pow_eq_pow_mod b he, pow_eq_pow_mod c he]
    by_cases hx : (x:ZMod p) = 0
    · left
      rw [← ZMod.val_natCast,hN,hx,sq,zero_mul,ZMod.val_zero]
    · right
      rw [← ZMod.val_natCast,Nat.cast_pow,ZMod.natCast_mod,hN,← pow_mul,
        show 2*((p-1)/2) = p-1 by omega,ZMod.pow_card_sub_one_eq_one hx,ZMod.val_one]

theorem lift_eq (a m q : ℕ) (hm : 0< m) (hq : 0<q) :
    a%m+m*((a/m)%q) = a%(m*q) := by
  have ht := ((Nat.mod_modEq (a/m) q).mul_left' m).add_left (a%m)
  rw [Nat.mod_add_div] at ht
  apply Nat.mod_eq_of_lt (a:=a%m+m*((a/m)%q)) (b:=m*q) ?_ |>.symm.trans
  · exact ht
  · have hu := Nat.mul_le_mul_left m (Nat.mod_lt (a/m) hq)
    rw [Nat.mul_succ] at hu
    have := Nat.mod_lt a hm
    omega

theorem lift_ok {x a b c m q : ℕ} {next : Test} (hs : x^2=1+2^a+2^b+2^c)
    (hm : 0< m) (hq : 0<q) (hp : m*q ∈ periods)
    (h : step m q next (a%m) (b%m) (c%m) = true) :
    next (a%(m*q)) (b%(m*q)) (c%(m*q)) = true := by
  have hi := List.all_eq_true.mp h ((a/m)%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  have hj := List.all_eq_true.mp hi ((b/m)%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  have hk := List.all_eq_true.mp hj ((c/m)%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  dsimp only at hk
  rw [lift_eq a m q hm hq,lift_eq b m q hm hq,lift_eq c m q hm hq] at hk
  simpa only [square_ok hs hp,Bool.not_true,Bool.false_or] using hk

theorem base_ok {x a b c : ℕ} (hs : x^2=1+2^a+2^b+2^c) (ho : c%2=1) :
    atBase (a%M) (b%M) (c%M) = true := by
  have checked' := checked (a%12) (by omega) (c%12) (by omega) (by omega)
  have hb := List.all_eq_true.mp checked' (b%12) (List.mem_range.mpr (by omega))
  simp only [Plain.check,square_ok hs (show 12 ∈ periods by decide),Bool.not_true,Bool.false_or] at hb
  have h₁ := lift_ok hs (by decide) (by decide) (by decide) hb
  have h₂ := lift_ok hs (by decide) (by decide) (by decide) h₁
  have h₃ := lift_ok hs (by decide) (by decide) (by decide) h₂
  have h₄ := lift_ok hs (by decide) (by decide) (by decide) h₃
  exact lift_ok hs (by decide) (by decide) (by decide) h₄

theorem fam_ok {a b c : ℕ} (h : fam (a%M) (b%M) (c%M) = true) : Family a b c := by
  simp only [fam,M,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  unfold Family
  omega

theorem end_ok {x a b c : ℕ} (hs : x^2=1+2^a+2^b+2^c)
    (h : Plain.last (a%55440) (b%55440) (c%55440) = true) :
    norm 55440 a b c ∈ free55440 ∨ norm 720720 a b c ∈ free720720 := by
  unfold Plain.last at h
  simp only [Bool.or_eq_true,List.contains_iff_mem] at h
  rcases h with (h|h)|h
  · exact Or.inl h
  · have h' := lift_ok hs (by decide) (by decide) (by decide) h
    have h'' := lift_ok hs (by decide) (by decide) (by decide) h'
    exact False.elim (Bool.false_ne_true h'')
  · have h' := lift_ok hs (by decide) (by decide) (by decide) h
    exact Or.inr (List.contains_iff_mem.mp h')

theorem family_of_centers (centers : CenterInput) : FamilyInput := by
  intro x a b c h ho ha
  have hs := h.1.2.2.2
  have hh := base_ok hs ho
  unfold atBase at hh
  split at hh
  · rename_i hf
    have hf' : Families a b c := by
      simp only [Bool.or_eq_true] at hf
      rcases hf with (h' | h') | h'
      · exact Or.inl (fam_ok h')
      · exact Or.inr (Or.inl (fam_ok h'))
      · exact Or.inr (Or.inr (fam_ok h'))
    by_cases he : 8≤a ∧ a≠10 ∧ a≠11
    · exact ⟨he.1,he.2.1,he.2.2,hf'⟩
    have := h.1.1
    have hlt : a < 5040 := by omega
    rcases Bool.or_eq_true _ _ |>.mp hh with hsmall|hlift
    · simp [small,M,Nat.mod_eq_of_lt hlt] at hsmall
      omega
    have ht := lift_ok hs (by decide) (by decide) (by decide) hlift
    apply False.elim (centers x a b c h ho ha (Or.inr (Or.inr ⟨hlt,?_⟩)))
    have hz : a%(M*11) = a%M := by unfold M; omega
    simpa only [hz,bne_self_eq_false,Bool.false_or,List.contains_iff_mem,norm,
        Nat.mod_mod_of_dvd _ (by decide : 27720 ∣ M*11),
        show a%M%27720=a%27720 by unfold M; omega] using ht
  · simp only [Bool.or_eq_true] at hh
    rcases hh with ((h'|h')|h')|h'
    · have h1 := lift_ok hs (by decide) (by decide) (by decide) h'
      have h2 := lift_ok hs (by decide) (by decide) (by decide) h1
      exact False.elim (Bool.false_ne_true h2)
    · have h1 := lift_ok hs (by decide) (by decide) (by decide) h'
      exact False.elim (Bool.false_ne_true h1)
    · have h1 := lift_ok hs (by decide) (by decide) (by decide) h'
      exact False.elim (Bool.false_ne_true h1)
    · have h1 := lift_ok hs (by decide) (by decide) (by decide) h'
      rcases end_ok hs h1 with hl | hr
      · exact (centers x a b c h ho ha (Or.inl hl)).elim
      · exact (centers x a b c h ho ha (Or.inr (Or.inl hr))).elim

end Sieve
end

section
namespace Character

theorem transfer_power {a d D k e h w : ℕ} {A : ℤ}
    (_hd : 0 < d) (hD : d ∣ D) (hh : h ∣ 4)
    (hw : 0 ≤ A + w)
    (ha : (a:ℤ) ≡ A + (D*2^k:ℕ)*(e:ℤ) [ZMOD ↑(D*2^k*8)])
    : let m := (2^(d*2^k))^h+1
      (2:ZMod m)^w * 2^a = 2^(A+w).toNat * (2^(d*2^k))^(D/d*e) := by
  intro m
  have hm : (2:ZMod m)^(d*2^k*h*2) = 1 := by
    have he : ((2:ZMod m)^(d*2^k))^h + 1 = 0 := by
      simpa only [m,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self m
    rw [pow_mul,pow_mul,eq_neg_of_add_eq_zero_left he]
    ring
  rw [← pow_add,← pow_mul,← pow_add]
  apply pow_eq_pow_of_modEq _ hm
  rw [show d*2^k*(D/d*e)=D*2^k*e by
    calc
      _ = d*(D/d)*2^k*e := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hD]]
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [Int.toNat_of_nonneg hw]
  have ht := ha.add_left (w:ℤ)
  push_cast at ht
  rw [show (w:ℤ)+(A+D*2^k*(e:ℤ)) = A+w+D*2^k*e by ring] at ht
  apply ht.of_dvd
  obtain ⟨j,hj⟩ := hD
  obtain ⟨i,hi⟩ := hh
  have he : (8:ℤ) = (h:ℤ)*i*2 := by exact_mod_cast (show 8=h*i*2 by omega)
  exact ⟨(i:ℤ)*j,by rw [he,hj]; push_cast; ring⟩

theorem no_scaled {x a b c m w : ℕ} {y : ℤ} (hm : m%8=1)
    (hs : x^2=1+2^a+2^b+2^c)
    (he : (y:ZMod m)=2^w*(1+2^a+2^b+2^c))
    (hj : jacobiSym y m = -1) : False := by
  have hz : jacobiSym y m = jacobiSym (2^w*(x:ℤ)^2) m := by
    apply jacobiSym.mod_left'
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    push_cast
    rw [← Nat.cast_pow,hs,he]
    push_cast
    rfl
  rw [hz,jacobiSym.mul_left,jacobiSym.pow_left,two_symbol (by omega),hm,
    show twoSign 1 = 1 from rfl,one_pow,one_mul,jacobiSym.pow_left] at hj
  have := sq_nonneg (jacobiSym (x:ℤ) m)
  omega

theorem step2 {a e m : ℕ} {A : ℤ} (he : e%2=0)
    (ha : (a:ℤ) ≡ A + (m:ℤ)*(e:ℤ) [ZMOD ↑(m*8)]) :
    (a:ℤ) ≡ A [ZMOD ↑(m*2)] := by
  apply Int.ModEq.trans (ha.of_dvd (by exact_mod_cast (show m*2 ∣ m*8 from
    Nat.mul_dvd_mul_left m (by decide))))
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero he
  exact ⟨(j:ℤ),by rw [hj];push_cast; ring⟩

theorem next_digits {a m : ℕ} {A : ℤ} {f : Bool}
    (ha : (a:ℤ) ≡ A [ZMOD ↑m]) (hf : f → (a:ℤ)=A) :
    ∃ e : ℕ, (f → e=0) ∧ (a:ℤ) ≡ A+(m:ℤ)*(e:ℤ) [ZMOD ↑(m*8)] := by
  by_cases h : f
  · exact ⟨0,fun _ => rfl,by rw [hf h];simp⟩
  obtain ⟨e,_,he⟩ := lift_digit (by decide : 0<8) ha
  exact ⟨e,fun h' => (h h').elim,he⟩

theorem modulus_one {k h d : ℕ} (hk : 2≤k) (hd : 0<d) (hh : h ∣ 4) :
    ((2^(d*2^k))^h+1)%8=1 := by
  have hhp : 0<h := Nat.pos_of_dvd_of_pos hh (by decide)
  have he : 3 ≤ d*2^k*h := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    have h2 := Nat.le_mul_of_pos_left (2^k) hd
    have h3 := Nat.le_mul_of_pos_right (d*2^k) hhp
    omega
  rw [← pow_mul]
  have ha : 8 ∣ 2^(d*2^k*h) := pow_dvd_pow 2 he
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd ha]

end Character
end

section
namespace Character

def Row.At (s : Row) (a b c k : ℕ) :=
  (a:ℤ) ≡ s.a [ZMOD ↑(s.D*2^k)] ∧ (b:ℤ) ≡ s.b [ZMOD ↑(s.D*2^k)] ∧
  (c:ℤ) ≡ s.c [ZMOD ↑(s.D*2^k)]

theorem Row.Sound.lift {s : Row} (hs : s.Sound) {x a b c k : ℕ}
    (he : x^2=1+2^a+2^b+2^c) (hf : s.fixed → (a:ℤ)=s.a)
    (hk : s.k₀ ≤ k) (hk' : 2 ≤ k) (h : s.At a b c k) : s.At a b c (k+1) := by
  obtain ⟨i,hi,ha⟩ := next_digits h.1 hf
  obtain ⟨j,_,hb⟩ := lift_digit (by decide : 0 < 8) h.2.1
  obtain ⟨l,_,hc⟩ := lift_digit (by decide : 0 < 8) h.2.2
  by_cases ho : i%2=1 ∨ j%2=1 ∨ l%2=1
  · obtain ⟨v,d,hv,hd,hD,hj⟩ := hs k hk ⟨i,j,l⟩ hi ho
    let w := (-s.r).toNat
    have hw : (w:ℤ) = -s.r := Int.toNat_of_nonneg (by unfold Row.r; omega)
    have ha' := transfer_power (w:=w) hd hD hv (by rw [hw]; unfold Row.r; omega) ha
    have hb' := transfer_power (w:=w) hd hD hv (by rw [hw]; unfold Row.r; omega) hb
    have hc' := transfer_power (w:=w) hd hD hv (by rw [hw]; unfold Row.r; omega) hc
    exfalso
    refine no_scaled (w:=w) (modulus_one hk' hd hv) he ?_ hj
    have hr := eval_num s ⟨i,j,l⟩ v d (2^(d*2^k))
    simp only [Nat.cast_pow,Nat.cast_ofNat] at hr
    rw [hr,mul_add,mul_add,mul_add,mul_one,ha',hb',hc',hw]
    simp only [sub_eq_add_neg,w]
  unfold At
  rw [pow_succ,← mul_assoc]
  exact ⟨step2 (by omega) ha,step2 (by omega) hb,step2 (by omega) hc⟩

def Row.Valid (s : Row) : Prop :=
  0 < s.D ∧ 2 ≤ s.k₀ ∧ s.a < 2048 ∧ s.b < 2048 ∧ s.c < 2048

instance (s : Row) : Decidable s.Valid := by unfold Row.Valid; infer_instance

theorem Row.Sound.reject {s : Row} (hs : s.Sound) (hv : s.Valid) {x a b c : ℕ}
    (he : x^2=1+2^a+2^b+2^c) (hf : s.fixed → (a:ℤ)=s.a)
    (hl : 2048 ≤ a ∨ 2048 ≤ b ∨ 2048 ≤ c) (h : s.At a b c s.k₀) : False := by
  have hall (k : ℕ) : s.At a b c (s.k₀+k) := by
    induction k with
    | zero => exact h
    | succ k ih => exact hs.lift (k:=s.k₀+k) he hf (by omega) (by have := hv.2.1; omega) ih
  have h0 : 0 < s.D*2^s.k₀ := Nat.mul_pos hv.1 (by positivity)
  have hall' (k : ℕ) := hall k
  simp only [At,pow_add,← mul_assoc] at hall'
  have ha := limit_eq h0 (by decide : 1<2) (fun k => (hall' k).1)
  have hb := limit_eq h0 (by decide : 1<2) (fun k => (hall' k).2.1)
  have hc := limit_eq h0 (by decide : 1<2) (fun k => (hall' k).2.2)
  unfold Valid at hv
  omega

end Character
end

section
namespace Character
open Sieve

abbrev Row.Fit (s : Row) (m : ℕ) (fixed : Bool) (a b c : ℕ) : Prop :=
    s.Valid ∧ s.D*2^s.k₀=m ∧
    (s.fixed → fixed ∧ (a:ℤ)=s.a) ∧
    (a:ℤ)%m=s.a%m ∧ (b:ℤ)%m=s.b%m ∧ (c:ℤ)%m=s.c%m

abbrev Row.Fits (s : Row) (m : ℕ) (f : Bool) (t : Triple) : Prop :=
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  s.Fit m f a b c ∨ s.Fit m f a c b ∨ s.Fit m false b a c ∨
    s.Fit m false b c a ∨ s.Fit m false c a b ∨ s.Fit m false c b a

def covers (rows : List Row) (m : ℕ) (f : Bool) (ts : List Triple) : Bool :=
  ts.all fun t => rows.any fun s => decide (s.Fits m f t)

abbrev Coverage (ss : List Row) : Prop :=
  covers ss 55440 false free55440 ∧ covers ss 720720 false free720720 ∧ covers ss 27720 true low

theorem from_mod {a m : ℕ} {A : ℤ} (h : ((a%m:ℕ):ℤ)%m=A%m) :
    (a:ℤ) ≡ A [ZMOD ↑m] := by
  simpa only [Int.ModEq,Int.natCast_emod,Int.emod_emod] using h

theorem Row.Sound.fit_false {s : Row} (hs : s.Sound) {x a b c m : ℕ} {f : Bool}
    (he : x^2=1+2^a+2^b+2^c) (hl : 2048 ≤ a ∨ 2048 ≤ b ∨ 2048 ≤ c) (hf : f → a< m)
    (h : s.Fit m f (a%m) (b%m) (c%m)) : False := by
  obtain ⟨hv,rfl,hf',ha,hb,hc⟩ := h
  apply hs.reject hv he _ hl ⟨from_mod ha,from_mod hb,from_mod hc⟩
  intro hs'
  simpa only [Nat.mod_eq_of_lt (hf (hf' hs').1)] using (hf' hs').2

theorem covered_false {ss : List Row} {ts : List Triple} {m : ℕ} {f : Bool}
    (h : ∀ s ∈ ss, s.Sound) (hc : covers ss m f ts) {x a b c : ℕ} (hl : Large x a b c)
    (hf : f → a< m) (ht : norm m a b c ∈ ts) : False := by
  obtain ⟨s,hs,hh⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ ht)
  have hs' := h s hs
  have he := hl.1.2.2.2
  have hu := hl.2
  have h0 {i : ℕ} : false = true → i< m := by simp
  have ht' := of_decide_eq_true hh
  simp only [Row.Fits,Sieve.norm] at ht'
  rcases ht' with ha | ha | ha | ha | ha | ha
  · exact hs'.fit_false he (by omega) hf ha
  · exact hs'.fit_false (x:=x) (a:=a) (b:=c) (c:=b) (by omega) (by omega) hf ha
  · exact hs'.fit_false (x:=x) (a:=b) (b:=a) (c:=c) (by omega) (by omega) h0 ha
  · exact hs'.fit_false (x:=x) (a:=b) (b:=c) (c:=a) (by omega) (by omega) h0 ha
  · exact hs'.fit_false (x:=x) (a:=c) (b:=a) (c:=b) (by omega) (by omega) h0 ha
  · exact hs'.fit_false (x:=x) (a:=c) (b:=b) (c:=a) (by omega) (by omega) h0 ha

theorem centers_of_coverage {ss : List Row} (h : ∀ s ∈ ss, s.Sound) (hc : Coverage ss) :
    CenterInput := by
  intro x a b c hl _ _ ht
  rcases ht with ht|ht|⟨ha,ht⟩
  · exact covered_false h hc.1 hl (by simp) ht
  · exact covered_false h hc.2.1 hl (by simp) ht
  · exact covered_false h hc.2.2 hl (by intro;omega) ht

end Character
end

section
namespace Character

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
private def proofData81 : PLift (Coverage rows) := ⟨by decide +kernel⟩
theorem ordered_coverage : Coverage rows := proofData81.down

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem centers : Sieve.CenterInput := centers_of_coverage rows_sound ordered_coverage

end Character

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 20000 in
theorem family_input : FamilyInput := Sieve.family_of_centers Character.centers

end

theorem result : Reduction.ResidueClassification := by
  intro x a b c ha hab hbc hl hc hs
  have he : Expansion x a b c := ⟨by omega,hab,hbc,hs⟩
  have h : Large x a b c := ⟨he, hl⟩
  exact family_input x a b c h hc (by omega)

end ResidueFamilies

end BBM.Squares
