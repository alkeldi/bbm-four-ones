import Cubes.SecondDigit.Certificate
import Cubes.SecondDigit.Transport
import Cubes.SecondDigit.FactorEvaluation

/-! Transport the fixed certificates at T = 8 to every moving denominator.
The two congruences are identities in the Eisenstein ring. The calculation
keeps common factors and never divides by a zero character value. -/
namespace BBM.Transfer.Eisen
open BBM.Finite BBM.Direct
local instance : IsDomain E := domain

theorem Den.cube {Q Q₀ C : E} {f : E →* E} (d : Den Q₀ f)
    (hd : Q₀ ∣ Q) (h : CubeMod C Q) : f C = 0 ∨ f C = 1 := by
  obtain ⟨r,hr⟩ := h
  have hh := d.congr (hd.trans hr)
  rw [map_pow] at hh
  rw [←hh]
  by_cases hz : f r = 0
  · left; rw [hz]; simp
  · exact Or.inr (four_cube (d.four _) hz)

private theorem odd_polynomial {a b c T : E} (hr : (a.re-1)%2=0) (hi : a.im%2=0)
    (ht : (2:E) ∣ T) : (2:E) ∣ a+b*T+c*T^2-1 := by
  have ha : (2:E) ∣ a-1 := by
    rw [←show ((2:ℤ):E)=2 by norm_num,cast_dvd]
    simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_one,
      QuadraticAlgebra.im_one]
    omega
  rw [show a+b*T+c*T^2-1 = (a-1)+(b+c*T)*T by ring]
  exact dvd_add ha (dvd_mul_of_dvd_right ht _)

private theorem two_value {P : E} {p : Mark} (hp : p.Good P 0)
    (hodd : (2:E) ∣ P-1) : jac p.base 2 = twoMark.swap p 0 := by
  have d : (3:E) ∣ twoMark.base-1 := prim_iff.mpr (by decide +kernel)
  have h : Normal 2 twoMark.base twoMark.j 0 := Or.inr (by decide +kernel)
  have he := exchange (jac_den d) (jac_den hp.1) h hp.2
  have ht : twoMark.base ∣ P-1 := neg_dvd.mpr hodd
  rw [(jac_den d).congr ht,map_one,one_mul] at he
  exact he

private theorem transfer_marks {a b c A B T : E} (h : (9:E) ∣ T-8) :
    (9:E) ∣ (a+b*T+c*T^2)-(a+b*8+c*8^2) ∧
    (9:E) ∣ (T^3-w)-(8^3-w) ∧ (9:E) ∣ (A*T+B)-(A*8+B) := by
  obtain ⟨z,hz⟩ := h
  refine ⟨⟨z*(b+c*(T+8)),?_⟩,⟨z*(T^2+8*T+64),?_⟩,⟨z*A,?_⟩⟩
  · linear_combination (b+c*(T+8))*hz
  · linear_combination (T^2+8*T+64)*hz
  · linear_combination A*hz

private theorem three_exchanges
    {a b c A B T : E} {f g l r : E →* E} {p q v m : Mark}
    (hp : p.Good (a+b*T+c*T^2) 0)
    (hq : q.Good (T^3-w) 0)
    (hv : v.Good (A*T+B) 0)
    (hm : m.Good (a*A^2-b*A*B+c*B^2) 1)
    (df : Den p.base f) (dg : Den q.base g) (dl : Den v.base l) (dr : Den m.base r)
    (hA : 2*A = b^2-a*c) (hB : 2*B = a*b-w*c^2) :
    f c ^ 2 * l A ^ 2 * g (a+b*T+c*T^2) =
      r (A*T+B) * (p.swap q 0 * f 2 * v.swap p 0 * m.swap v 1) := by
  have h1 := df.congr (hp.2.dvd.trans (res1 (T:=T) hA hB))
  have h2 := dl.congr (hv.2.dvd.trans (res2 a b c A B T))
  rw [map_mul,map_pow,map_mul,exchange dl df hv.2 hp.2] at h1
  rw [map_mul,map_pow,exchange dr dl hm.2 hv.2] at h2
  rw [exchange df dg hp.2 hq.2]
  change f c^2 * f (T^3-w) = f 2 * (l (a+b*T+c*T^2) * v.swap p 0) at h1
  change l A^2 * l (a+b*T+c*T^2) = r (A*T+B) * m.swap v 1 at h2
  change _ * (f (T^3-w) * p.swap q 0) = _
  linear_combination (l A ^ 2 * p.swap q 0)*h1 + (f 2 * p.swap q 0 * v.swap p 0)*h2

end BBM.Transfer.Eisen

namespace BBM.Transfer.Eisen
open BBM.Finite BBM.Direct
local instance : IsDomain E := domain

/-- The checked constant at 8 is valid at every signed power with
the same residue modulo 18. -/
theorem Cert.cube {s : Cert} {a b c T : E} {K : ℕ} {r : E →* E}
    (hs : s.verify a b c K)
    (h9 : (9:E) ∣ T-8) (h2 : (2:E) ∣ T)
    (h : CubeMod (a+b*T+c*T^2) (T^3-w))
    (dr : Den s.r.base r) :
    r (s.A*T+s.B) * w^K = 0 ∨ r (s.A*T+s.B) * w^K = 1 := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb,hc,hr,hi⟩,hp⟩,hq⟩,hv⟩,hm⟩,hr'⟩,he⟩,hn,hK⟩ := hs
  obtain ⟨dp,dq,dv⟩ := transfer_marks (a:=a) (b:=b) (c:=c) (A:=s.A) (B:=s.B) h9
  obtain ⟨p,hp',pj,pd⟩ := Mark.transport (Mark.like hp) dp
  obtain ⟨q,hq',qj,qd⟩ := Mark.transport (Mark.like hq) dq
  obtain ⟨v,hv',vj,vd⟩ := Mark.transport (Mark.like hv) dv
  have df := jac_den hp'.1
  have dg := jac_den hq'.1
  have dl := jac_den hv'.1
  have hf := three_exchanges hp' hq' hv' (Mark.like hr') df dg dl dr ha hb
  have he2 := two_value hp' (odd_polynomial hr hi h2)
  have hd (n : Mark) : (9:E) ∣ n.base-n.base := by simp
  rw [Mark.swap_eq (m:=twoMark) (n:=twoMark) rfl pj (hd _) pd] at he2
  have hfc : jac p.base c = s.fc := by
    rw [hc,map_mul,map_pow,map_pow,df.wval,he2,Mark.w_eq (m:=p) (n:=s.p) pd]
    rfl
  have hA : jac v.base s.A = s.fA := by
    have good := Mark.like hm
    have dm := jac_den good.1
    have ex := exchange dm dl good.2 hv'.2
    have hdiv : s.m.base ∣ (s.A*T+s.B)-s.B := by
      rw [add_sub_cancel_right]
      exact dvd_mul_of_dvd_left good.2.dvd _
    rw [dm.congr hdiv,checked_ok he] at ex
    change jac v.base s.A = s.value * s.m.swap v 0 at ex
    rw [Mark.swap_eq (m:=s.m) (n:=s.m) rfl vj (hd _) vd] at ex
    exact ex
  rw [hfc,hA,he2,Mark.swap_eq pj qj pd qd, Mark.swap_eq vj pj vd pd,
    Mark.swap_eq (m:=s.r) (n:=s.r) rfl vj (hd _) vd,←hK] at hf
  have eq : jac q.base (a+b*T+c*T^2) = r (s.A*T+s.B)*w^K := by
    apply mul_left_cancel₀ hn
    rw [hf]
    ring
  rw [←eq]
  exact dg.cube hq'.2.dvd h

theorem Cert.reject {x y z k : ℕ} {s : Cert} {t : Test}
    (hk : 2 ≤ k) (hp : testTwo 1 3 4 k (↑x) (↑y) (↑z))
    (hs : s.fits x y z t) (hit : t.Hit k) : False := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨hd,hv⟩,ht⟩ := hs
  obtain ⟨r,dr,hn,hne⟩ := Test.eval hit ht
  have hmod := signed_mod hk hd
  unfold Int.ModEq at hmod
  have h9 : (9:E) ∣ (signedBase k t.d:E)-8 := by
    simpa using map_dvd (Int.castRingHom E) (show (9:ℤ) ∣ signedBase k t.d-8 by omega)
  have h2 : (2:E) ∣ (signedBase k t.d:E) := by
    simpa using map_dvd (Int.castRingHom E) (show (2:ℤ) ∣ signedBase k t.d by omega)
  have bad := Cert.cube hv h9 h2 (polyCube hp hd hk) dr
  rw [signed_base_cast,←mul_assoc] at bad
  exact bad.elim hn hne

end BBM.Transfer.Eisen
