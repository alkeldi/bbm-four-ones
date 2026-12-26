import Cubes.FirstDigit.Tests
import Cubes.FirstDigit.Table

/-! Certify a rejecting test at each state of a finite first-digit orbit. -/

namespace BBM.Direct.Stage
open BBM.Transfer.Eisen

def Hyp (J : E → E → E) : Prop :=
  ∀ C Q : E, CubeMod C Q → ∀ u j : ℕ, ∀ C₀ Q₀ : E, ∀ i : ℕ,
  (3:E) ∣ C₀-1 → (3:E) ∣ Q₀-1 →
  (C = w^j * (1-w)^u * C₀ ∨ C = -(w^j * (1-w)^u * C₀)) →
  (Q = w^i * Q₀ ∨ Q = -(w^i * Q₀)) →
  let v := J C₀ Q * ε ((j:ℤ)*((Q₀.norm-1)/3)+u*((Q₀.re-1)/3)-i*((C₀.norm-1)/3))
  v = 0 ∨ v = 1

def Congr (J : E → E → E) : Prop :=
  ∀ C Q Q' : E, (3:E) ∣ C-1 → C ∣ Q-Q' → J C Q = J C Q'

lemma prime_data (x : E) (hr : (x.re-1)%3=0) (hi : x.im%3=0) :
    (3:E) ∣ x - 1 := by
  have ha : x.re - 1 = 3*((x.re-1)/3) := by omega
  have hb : x.im = 3*(x.im/3) := by omega
  refine ⟨⟨(x.re-1)/3,x.im/3⟩, ?_⟩
  ext <;> simp [show (3:E).re = 3 by rfl, show (3:E).im = 0 by rfl, show (1:E).re = 1 by rfl, show (1:E).im = 0 by rfl] <;> omega

lemma period {x y : E} (hd : (9:E) ∣ x-y) (u j i : ℕ) (c : E) :
    ε (j*((x.norm-1)/3)+u*((x.re-1)/3)-i*((c.norm-1)/3)) =
    ε (j*((y.norm-1)/3)+u*((y.re-1)/3)-i*((c.norm-1)/3)) := by
  obtain ⟨z,hz⟩ := hd
  have he : x = y + 9*z := by rw [← hz]; ring
  have h1 : (9:ℤ) ∣ x.re - y.re := by
    exact ⟨z.re,by rw [he]; simp [show (9:E).re = 9 by rfl, show (9:E).im = 0 by rfl]⟩
  have h2 : (9:ℤ) ∣ x.norm - y.norm := by
    refine ⟨z.re*(2*y.re-y.im)+z.im*(2*y.im-y.re)+9*z.norm, ?_⟩
    rw [he]
    simp [QuadraticAlgebra.norm_def,show (9:E).re = 9 by rfl,show (9:E).im = 0 by rfl]
    ring
  have hm : (3:ℤ) ∣ (x.re-1)/3 - (y.re-1)/3 := by omega
  have hn : (3:ℤ) ∣ (x.norm-1)/3 - (y.norm-1)/3 := by omega
  unfold ε
  congr 2
  apply Int.modEq_iff_dvd.mpr
  obtain ⟨a,ha⟩ := hm
  obtain ⟨b,hb⟩ := hn
  exact ⟨-j*b-u*a,by linear_combination -(j:ℤ)*hb - (u:ℤ)*ha⟩

def smallQ (g : Kind) (d M s : ℕ) : E :=
  qAt g ((2^d*s^(2*d)%M:ℕ) : E) ((2^((d+1)/2)*s^d%M:ℕ) : E)

lemma castDvd {m a b : ℕ} (h : a % m = b) :
    (m:E) ∣ (a:E)-b := by
  have hh : b ≡ a [MOD m] := h ▸ Nat.mod_mod _ _
  obtain ⟨v,hv⟩ := Nat.modEq_iff_dvd.mp hh
  exact ⟨(v:E),by exact_mod_cast hv⟩

lemma qCongr {k d M s : ℕ} (g : Kind) (hd : Odd d) (hs : firstState M k = s) :
    (M:E) ∣ bigQ g d k - smallQ g d M s := by
  obtain ⟨hT,hU⟩ := firstPowers M k d hd
  rw [hs] at hT hU
  have h1 := castDvd hT
  have h2 := castDvd hU
  rw [Nat.cast_pow,Nat.cast_ofNat] at h1 h2
  cases g with
  | direct =>
    simp only [bigQ,smallQ,qAt,sub_sub_sub_cancel_right]; exact h1
  | plus =>
    unfold bigQ smallQ qAt
    convert dvd_add (dvd_mul_of_dvd_right h1 (w^2)) (dvd_mul_of_dvd_right h2 w) using 1
    ring
  | minus =>
    unfold bigQ smallQ qAt
    convert dvd_sub (dvd_mul_of_dvd_right h1 (w^2)) (dvd_mul_of_dvd_right h2 w) using 1
    ring

lemma of_norm {c : E} {M : ℕ} (h : c.norm ∣ (M:ℤ)) : c ∣ (M:E) := by
  have hh := map_dvd (algebraMap ℤ E) h
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, map_natCast] at hh
  exact (dvd_mul_right _ _).trans hh

end BBM.Direct.Stage

namespace BBM.Direct.Stage
open BBM.Transfer.Eisen

structure Trial where
  s : ℕ
  idx : ℕ
  d : ℕ
  h : ℤ
  kind : Kind
  u : ℕ
  j : ℕ
  i : ℕ
  neg : Bool

def Trial.adjust (t : Trial) : E := if t.neg then -(w^t.i) else w^t.i

def valid (a b c : ℕ) (x y z : ℤ) (M : ℕ) (t : Trial) : Bool :=
  let r := entry t.idx
  let C₀ := r.1
  let Q₀ := star t.adjust * r.2.1
  let v := r.2.2 * ε (t.j*((Q₀.norm-1)/3)+t.u*((Q₀.re-1)/3)-t.i*((C₀.norm-1)/3))
  decide (
    t.d%2 = 1 ∧ (4*(t.d:ℤ)) ∣ 560 ∧ (t.d:ℤ)*t.h%3 = 1 ∧
    9 ∣ M ∧ C₀.norm ∣ (M:ℤ) ∧
    (C₀.re-1)%3 = 0 ∧ C₀.im%3 = 0 ∧
    (Q₀.re-1)%3 = 0 ∧ Q₀.im%3 = 0 ∧
    (C a b c x y z t.h = w^t.j * (1-w)^t.u * C₀ ∨
     C a b c x y z t.h = -(w^t.j * (1-w)^t.u * C₀)) ∧
    t.adjust * star t.adjust = 1 ∧
    smallQ t.kind t.d M t.s = r.2.1 ∧ v ≠ 0 ∧ v ≠ 1)

theorem reject {J : E → E → E} (H : Hyp J) (hc : Congr J) (ht : Table J)
    {a b c M k : ℕ} {x y z : ℤ} (pass : testOne a b c k x y z)
    (t : Trial) (hs : firstState M k = t.s) (hv : valid a b c x y z M t) : False := by
  unfold valid at hv
  dsimp only at hv
  obtain ⟨hd,hm,hh,h9,hn,hr,hi,hr',hi',hC,ha,hq,h0,h1⟩ := of_decide_eq_true hv
  have ho := Nat.odd_iff.mpr hd
  have hmod : (t.d:ℤ)*t.h ≡ 1 [ZMOD 3] := hh
  have hcube := cubeMod_test pass t.kind ho hm hmod
  have hdq := qCongr t.kind ho hs
  rw [hq] at hdq
  let Q := bigQ t.kind t.d k
  let q := (entry t.idx).2.1
  let Q₀ := star t.adjust * Q
  let q₀ := star t.adjust * q
  have h9' : (9:E) ∣ (M:E) := by
    obtain ⟨b,hb⟩ := h9
    exact ⟨(b:E), by rw [hb]; push_cast; rfl⟩
  have hp : (9:E) ∣ Q₀ - q₀ := by
    unfold Q₀ q₀
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (h9'.trans hdq) _
  have hC₀ := prime_data (entry t.idx).1 hr hi
  have hQ₀ : (3:E) ∣ Q₀-1 := by
    have hp3 : (3:E) ∣ Q₀-q₀ := dvd_trans ⟨3, by norm_num⟩ hp
    have hq3 := prime_data q₀ hr' hi'
    simpa only [sub_add_sub_cancel] using dvd_add hp3 hq3
  have hQ : Q = w^t.i * Q₀ ∨ Q = -(w^t.i * Q₀) := by
    have hh' : Q = t.adjust * Q₀ := by unfold Q₀; rw [← mul_assoc,ha,one_mul]
    dsimp only [Trial.adjust] at hh'
    split at hh'
    · right; rw [neg_mul] at hh'; exact hh'
    · left; exact hh'
  have he := H _ Q hcube t.u t.j _ Q₀ t.i hC₀ hQ₀ hC hQ
  dsimp only at he
  have hj : J (entry t.idx).1 Q = J (entry t.idx).1 q :=
    hc _ _ _ hC₀ ((of_norm hn).trans hdq)
  unfold q at hj
  rw [hj,lookup ht,period hp] at he
  exact he.elim h0 h1

end BBM.Direct.Stage

namespace BBM.Direct.Stage
open BBM.Transfer.Eisen

def correct (a b c : ℕ) (x y z : ℤ) (M : ℕ) (ts : List Trial) : Bool :=
  decide ((16%M ∈ ts.map Trial.s) ∧
    ∀ t ∈ ts, 2*t.s^3%M ∈ ts.map Trial.s ∧ valid a b c x y z M t = true)

theorem rowReject {J : E → E → E} (H : Hyp J) (hc : Congr J) (ht : Table J)
    {a b c k : ℕ} {x y z : ℤ} (pass : testOne a b c k x y z) (hk : 2 ≤ k)
    (M : ℕ) (ts : List Trial) (hv : correct a b c x y z M ts) : False := by
  obtain ⟨h0,hf⟩ := of_decide_eq_true hv
  have hs : firstState M k ∈ ts.map Trial.s := by
    clear pass
    induction k, hk using Nat.le_induction with
    | base => exact h0
    | succ k _ ih =>
      obtain ⟨t,ht,he⟩ := List.mem_map.mp ih
      rw [firstNext,← he]
      exact (hf t ht).1
  obtain ⟨t,ht',he⟩ := List.mem_map.mp hs
  exact reject H hc ht pass t he.symm (hf t ht').2

end BBM.Direct.Stage
