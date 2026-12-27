import BBM.Squares.Reduction
import BBM.Squares.QuadraticCharacters

/-!
# Reduction of small exponents to lifting tests

For a smallest positive exponent below 16, reduce to a finite set of reference
triples. The two hypotheses are proved in TernaryLifting and BinaryLifting.
-/

namespace BBM.Squares.SmallExponents

open Lifting
open Reduction (Family Families BinaryTests TernaryTests)
open QuadraticCharacters (cancellation checkSign inverse_eq sign_ok)

namespace PowerCheck
open QuadraticCharacters (power power_eq)

theorem valpow {n : ℕ} [NeZero n] (x : ZMod n) (e : ℕ) :
    (x^e).val = power n x.val 16 e := by
  rw [power_eq, ← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]

theorem is_one {n k : ℕ} [NeZero n] : (2:ZMod n)^k = 1 ↔
    power n 2 16 k = 1 % n := by
  rw [← (ZMod.val_injective _).eq_iff, ← Nat.cast_ofNat (R:=ZMod n) (n:=2),
    ← Nat.cast_pow,ZMod.val_natCast, power_eq, ← Nat.cast_one (R:=ZMod n),ZMod.val_natCast]

theorem same {n k j : ℕ} [NeZero n] : (2:ZMod n)^k = 2^j ↔
    power n 2 16 k = power n 2 16 j := by
  rw [← (ZMod.val_injective _).eq_iff, ← Nat.cast_ofNat (R:=ZMod n) (n:=2),
    ← Nat.cast_pow, ← Nat.cast_pow,ZMod.val_natCast,ZMod.val_natCast,power_eq,power_eq]

end PowerCheck

/-! ## The diagonal case at (13, 13, −16) -/

namespace Third13.Product

abbrev P : ℕ := 10676502420576787
abbrev B : ℕ := 178956971
abbrev L : ℕ := 43*101*127
abbrev M : ℕ := 2*23*15585253
def fs : List ℕ := [
  50774697020605,
  1,
  54596944069394581855,
  22887828073365901847036407,
  10568258641788369679,
  9496338751972958664427510709419,
  655882867399669,
  362084677841195562966013,
  161158236012227972585683,
  629944545718908706464451,
  179945590724889308948248945,
  901521556478433920506939,
  324700102398480768898015,
  339358054556815182153473659,
  1389629173561897982623,
  3237998506418778209107,
  18872028743636739912367,
  1218907314742599143991094999262029,
  3025907624264263087469340385,
  16286357022520281762317424407785,
  162820019241805619436095407,
  87734831516575862905614680905,
  114672304520768107791535]

set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

private def proofData1 : PLift ((2:ZMod P)^(P-1) = 1) := ⟨by rw [PowerCheck.is_one]; decide +kernel⟩
theorem base : (2:ZMod P)^(P-1) = 1 := proofData1.down
theorem rprime : Nat.Prime 15585253 := by norm_num

theorem proper (q : ℕ) (hq : q.Prime) (hd : q ∣ P-1) :
    (2:ZMod P)^((P-1)/q) ≠ 1 := by
  rw [show P-1 = 2*3*3*3*23*43*101*127*15585253 by decide] at hd
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq rprime,Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 101),
    Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 127)] at hd
  rcases hd with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;> rw [Ne,PowerCheck.is_one] <;> decide +kernel

instance primeP : Fact P.Prime := ⟨lucas_primality P 2 base proper⟩
theorem order (k : ℕ) (hk : 1 ≤ k) :
    orderOf ((2:ZMod P)^(L*3^(k+2))) = M := by
  have h : orderOf ((2:ZMod P)^(L*27)) = M := by
    rw [orderOf_pow' _ (by decide),orderOf_eq_of_pow_and_pow_div_prime (by decide) base proper]
    decide
  rw [show k+2 = 3+(k-1) by omega, pow_add, ← mul_assoc, pow_mul]
  change orderOf (((2:ZMod P)^(L*27))^(3^(k-1))) = M
  exact (Nat.Coprime.orderOf_pow (by rw [h]; exact Nat.Coprime.pow_right _ (by decide))).trans h

end Third13.Product

namespace Third13.Product
open Polynomial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem factor (t : ZMod P) (ht : orderOf t = M) (a : ZMod P) :
    (fs.map fun f => a + (B:ZMod P)*t^f).prod =
    a^23 + (B:ZMod P)^23 * t^23 := by
  have hfin : IsOfFinOrder t := isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf t,by rw [ht]; decide,pow_orderOf_eq_one t⟩
  have sep : ∀ f ∈ fs, ∀ g ∈ fs, f % 23 = g % 23 → f = g := by decide +kernel
  have modM : ∀ f ∈ fs, (f*23)%M = 23%M := by decide +kernel
  have Bne : (B:ZMod P) ≠ 0 := by decide +kernel
  let xs := fs.map fun f => -(B:ZMod P)*t^f
  let p : (ZMod P)[X] := X^23 - C ((-(B:ZMod P)*t)^23)
  have mp : p.Monic := monic_X_pow_sub_C _ (by decide)
  have dp : p.natDegree = 23 := natDegree_X_pow_sub_C
  have nd : xs.Nodup := by
    apply List.Nodup.map_on _ (by decide +kernel : fs.Nodup)
    intro f hf g hg he
    have h := hfin.pow_eq_pow_iff_modEq.mp (mul_left_cancel₀ (neg_ne_zero.mpr Bne) he)
    rw [ht] at h
    exact sep f hf g hg (h.of_dvd (by decide : 23 ∣ M))
  have sub : (xs : Multiset (ZMod P)) ≤ p.roots := by
    apply (Multiset.le_iff_subset (by exact nd)).mpr
    intro y hy
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (show y ∈ xs from hy)
    rw [mem_roots mp.ne_zero,IsRoot.def]
    simp only [p,eval_sub,eval_pow,eval_X,eval_C,sub_eq_zero,mul_pow,← pow_mul]
    congr 1
    exact hfin.pow_eq_pow_iff_modEq.mpr (by rw [ht]; exact modM _ hf)
  have len : (xs : Multiset (ZMod P)).card = p.natDegree := by
    rw [dp,Multiset.coe_card,List.length_map]; rfl
  have he : (xs : Multiset (ZMod P)) = p.roots :=
    Multiset.eq_of_le_of_card_le sub (by rw [len]; exact card_roots' p)
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq mp (he ▸ len)
  rw [← he] at h
  have heval := congrArg (evalRingHom a) h
  simp only [Multiset.map_coe,Multiset.prod_coe,map_list_prod, List.map_map,
    Function.comp_def,coe_evalRingHom,eval_sub,eval_pow,eval_X,eval_C, xs, p,
    neg_mul,sub_neg_eq_add] at heval
  simpa only [(show Odd 23 by decide).neg_pow,mul_pow,sub_neg_eq_add] using heval

end Third13.Product

namespace Third13.Product

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
def val (a t : ℤ) (f : ℕ) := a + (B:ℤ)*t^f

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem signs (l : List ℕ) (v : ℕ → ℤ) (r : ℤ) :
    (l.map fun f => r * jacobiSym (v f) P).prod =
       r^l.length * jacobiSym (l.map v).prod P := by
  induction l with
  | nil => simp [jacobiSym.one_left]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,ih,pow_succ,jacobiSym.mul_left]
    ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem conflict (a a' r t : ℤ) (ht : orderOf (t:ZMod P) = M)
    (ha : ((a:ZMod P)^23) = (B:ZMod P)^22*(a':ZMod P))
    (hne : (-(a':ZMod P))^M ≠ (B:ZMod P)^M)
    (hr : r = 1 ∨ r = -1)
    (many : ∀ f ∈ fs, r * jacobiSym (val a t f) P ≠ -1)
    (single : (-r) * jacobiSym (val a' t 23) P ≠ -1) : False := by
  have he : (((fs.map (val a t)).prod:ℤ):ZMod P) =
      (((B:ℤ)^22*val a' t 23:ℤ):ZMod P) := by
    simp only [val,Int.cast_mul,Int.cast_pow,Int.cast_add,Int.cast_natCast,
      Int.cast_list_prod,List.map_map,Function.comp_def]
    rw [factor _ ht,ha]
    ring
  have hJ := jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff _ _ P).mp he)
  rw [jacobiSym.mul_left,jacobiSym.pow_left,show (22:ℕ)=2*11 by decide,pow_mul,
    jacobiSym.sq_one (by decide +kernel : Int.gcd (B:ℤ) P=1),one_pow,one_mul] at hJ
  have hn : jacobiSym (val a' t 23) P ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,ne_eq,legendreSym.eq_zero_iff]
    intro hz
    apply hne
    simp only [val,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_pow] at hz
    rw [show -(a':ZMod P) = (B:ZMod P)*(t:ZMod P)^23 by linear_combination -hz,
      mul_pow,← pow_mul,mul_comm 23 M,pow_mul (t:ZMod P) M 23,← ht,pow_orderOf_eq_one,one_pow,mul_one]
  have hh : 0 ≤ (fs.map fun f => r * jacobiSym (val a t f) P).prod := by
    apply List.prod_nonneg
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    have hx := many i hi
    rcases hr with rfl|rfl <;> rcases jacobiSym.trichotomy (val a t i) P with e|e|e <;> omega
  rw [signs,hJ,show fs.length=23 by rfl] at hh
  rcases hr with rfl|rfl <;> rcases jacobiSym.trichotomy (val a' t 23) P with e|e|e <;>
    (first | exact hn e | (rw [e] at hh single; norm_num at hh <;> norm_num at single))

end Third13.Product

namespace Third13

private theorem norm_transfer {P Q W : ℕ} {a B t : ℤ}
    (hp : P%8=3) (hq : Q%8=3) (hw : W≠0)
    (hcop : a.gcd B=1) (hval : a+B*t=3*W)
    (hnorm : a^2+a*B+B^2=3*P) (hcycl : t^2+1-t=3*Q) :
    jacobiSym (W:ℤ) Q = jacobiSym (W:ℤ) P := by
  obtain ⟨k,w,how,he⟩ := Nat.exists_eq_two_pow_mul_odd hw
  have hd : (w:ℤ) ∣ W := Int.natCast_dvd_natCast.mpr (by rw [he]; exact dvd_mul_left _ _)
  have hc : B.gcd (w:ℤ) = 1 := by
    have hb := Int.gcd_dvd_left B (w:ℤ)
    have hlin : (w:ℤ) ∣ a+B*t := by rw [hval]; exact dvd_mul_of_dvd_right hd _
    have ha := dvd_sub (dvd_trans (Int.gcd_dvd_right B (w:ℤ)) hlin)
      (dvd_mul_of_dvd_left hb t)
    rw [add_sub_cancel_right] at ha
    exact Nat.dvd_one.mp (hcop ▸ Int.dvd_gcd ha hb)
  have hm : Int.ModEq w (B^2*Q) P := by
    rw [Int.modEq_iff_dvd,show (P:ℤ)-B^2*Q = W*(a+B-B*t) by
      apply mul_left_cancel₀ (show (3:ℤ) ≠ 0 by decide)
      rw [mul_sub,mul_left_comm 3,←mul_assoc 3 (W:ℤ),←hval,←hnorm,←hcycl]
      ring]
    exact dvd_mul_of_dvd_left hd _
  have hj := jacobiSym.mod_left' hm.eq
  rw [jacobiSym.mul_left,jacobiSym.sq_one' hc,one_mul] at hj
  have hqo : Q%2=1 := by omega
  have hpo : P%2=1 := by omega
  have h2 : jacobiSym 2 Q = jacobiSym 2 P := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr hqo),jacobiSym.at_two (Nat.odd_iff.mpr hpo),
      ZMod.χ₈_nat_eq_if_mod_eight,ZMod.χ₈_nat_eq_if_mod_eight,hqo,hpo,hq,hp]
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,jacobiSym.mul_left,jacobiSym.mul_left,
    jacobiSym.pow_left,jacobiSym.pow_left,h2,
    ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp how) hqo,
    ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp how) hpo,
    hj,show Q%4=3 by omega, show P%4=3 by omega]

private def coeff (e : ℕ) : ℤ := if e=1 then 21845 else -178978816
private def sign (e : ℕ) : ℤ := if e=1 then 1 else -1

private theorem residue {x T Q W e : ℕ} (he : e=1 ∨ e=2)
    (hcycl : (T:ℤ)^2+1-T=3*Q)
    (hval : coeff e + 178956971*(T:ℤ)=3*W)
    (hs : Nat.ModEq Q (x^2) (8193*65536+536870913*T^(2*e))) :
    Int.ModEq Q ((x:ℤ)^2) (sign e*(3^2*(W:ℤ))) := by
  have h := Int.natCast_modEq_iff.mpr hs
  push_cast at h
  apply h.trans
  rw [show sign e*(3^2*(W:ℤ))=sign e*3*(coeff e+178956971*(T:ℤ)) by rw [hval]; ring,
    Int.modEq_iff_dvd]
  rcases he with rfl|rfl
  · refine ⟨-3*536870913,?_⟩
    norm_num [sign,coeff]
    linear_combination -536870913*hcycl
  · refine ⟨-3*536870913*((T:ℤ)^2+T),?_⟩
    norm_num [sign,coeff]
    linear_combination -536870913*((T:ℤ)^2+T)*hcycl

theorem transfer (x T : ℕ) (e : ℕ) (he : e=1 ∨ e=2) (hT : 2^27 ≤ T)
    (h8 : T%8=0) (h9 : T%9=8)
    (hs : Nat.ModEq ((T^2+1-T)/3) (x^2) (8193*65536+536870913*T^(2*e))) :
    (if e=1 then (1:ℤ) else -1) * jacobiSym 3 10676502420576787 *
      jacobiSym ((if e=1 then (21845:ℤ) else -178978816)+178956971*(T:ℤ))
        10676502420576787 ≠ -1 := by
  let Q := (T^2+1-T)/3
  let P : ℕ := 10676502420576787
  have ht := Nat.le_self_pow (by decide : 2 ≠ 0) T
  have h8' : T^2%8=0 := by rw [Nat.pow_mod,h8]
  have h9' : T^2%9=1 := by rw [Nat.pow_mod,h9]
  have hq : Q%8=3 := by unfold Q; omega
  have hq3 : Q%3=1 := by unfold Q; omega
  have hcycl : (T:ℤ)^2+1-T=3*Q := by
    have h : T^2+1=T+3*Q := by unfold Q; omega
    have h' : (T:ℤ)^2+1=T+3*(Q:ℤ) := by exact_mod_cast h
    omega
  obtain ⟨W,hw,hval⟩ : ∃ W : ℕ, W≠0 ∧ coeff e+178956971*(T:ℤ)=3*W := by
    refine ⟨(coeff e+178956971*(T:ℤ)).toNat/3,?_⟩
    rcases he with rfl|rfl <;> norm_num [coeff] <;> omega
  have hcop : (coeff e).gcd 178956971 = 1 := by rcases he with rfl|rfl <;> decide
  have hnorm : (coeff e)^2+coeff e*178956971+178956971^2=3*P := by
    rcases he with rfl|rfl <;> decide
  have hj := norm_transfer (P:=P) (by decide) hq hw hcop hval hnorm hcycl
  have hc3 : (3:ℤ).gcd Q = 1 := by
    rw [Int.gcd_eq_natAbs,Int.natAbs_natCast]
    change Nat.Coprime 3 Q
    exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
  have hsign : jacobiSym (sign e) Q = sign e := by
    unfold sign
    split
    · exact jacobiSym.one_left _
    · rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)),ZMod.χ₄_nat_eq_if_mod_four,
        show Q%2=1 by omega,show Q%4=3 by omega]
      rfl
  have hm := residue he hcycl hval hs
  have hsq : jacobiSym ((x:ℤ)^2) Q = sign e * jacobiSym 3 P *
      jacobiSym (coeff e+178956971*(T:ℤ)) P := by
    rw [jacobiSym.mod_left' hm.eq, jacobiSym.mul_left,hsign,jacobiSym.mul_left,
      jacobiSym.sq_one' hc3,one_mul,hj,hval,jacobiSym.mul_left]
    have h3 := jacobiSym.sq_one (by decide : (3:ℤ).gcd P = 1)
    linear_combination -sign e * jacobiSym (W:ℤ) P * h3
  intro hneg
  have h := hsq.trans hneg
  rw [jacobiSym.pow_left] at h
  nlinarith

end Third13

/-! ## Initial prime tests at (13, 13, −16) -/

namespace Third13

def h0 : ℕ := 71 * H

def D : ℕ := 15376405919935871090729680094229691484174357374949510186282850160

open Lifting.PrimeSieve (Valid period_test combine)

private def rhs (u i j : ℕ) := 8193*65536 + 2^29*u^i + u^j
private abbrev run := PrimeSieve.check rhs (fun q _ => q)

private theorem lift {x a b q : ℕ} {ps : List ℕ} (hq : 0 < q)
    (hv : Valid q ps) (hr : run q ps) (hs : x^2 = rhs (2^5040) a b) : q ∣ a ∧ q ∣ b := by
  refine PrimeSieve.lift hq hv hr hs (Nat.mod_lt b hq) ?_
  intro p pow
  exact (((pow a).mul_left (2^29)).add_left _).add (pow b)

private def primes11 : List ℕ :=
  [23, 67, 89, 199, 353, 397, 463, 617, 661, 683, 881, 991, 2113]

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

private theorem valid11 : Valid 11 primes11 :=
  period_test (by norm_num [primes11]) (by decide +kernel)

private def tested11 : PLift (run 11 primes11 = true) := ⟨by decide +kernel⟩

private def primes13 : List ℕ :=
  [53, 79, 131, 157, 313, 521, 547, 911]

private theorem valid13 : Valid 13 primes13 :=
  period_test (by norm_num [primes13]) (by decide +kernel)

private def tested13 : PLift (run 13 primes13 = true) := ⟨by decide +kernel⟩

private def primes17 : List ℕ :=
  [103, 137, 239, 307, 409, 613, 919, 953, 1021, 1361, 1531, 2143, 2381]

private theorem valid17 : Valid 17 primes17 :=
  period_test (by norm_num [primes17]) (by decide +kernel)

private def tested17 : PLift (run 17 primes17 = true) := ⟨by decide +kernel⟩

private def primes19 : List ℕ :=
  [191, 229, 457, 571, 761, 1217, 1597, 2129, 2281]

private theorem valid19 : Valid 19 primes19 :=
  period_test (by norm_num [primes19]) (by decide +kernel)

private def tested19 : PLift (run 19 primes19 = true) := ⟨by decide +kernel⟩

private def primes23 : List ℕ :=
  [47, 139, 277, 461, 691, 829, 967, 1013, 1289, 1381, 1657, 1933, 3221, 3313]

private theorem valid23 : Valid 23 primes23 :=
  period_test (by norm_num [primes23]) (by decide +kernel)

private def tested23 : PLift (run 23 primes23 = true) := ⟨by decide +kernel⟩

private def primes29 : List ℕ :=
  [59, 233, 349, 523, 929, 1103, 1741, 2089, 2437, 4177, 5569, 6091, 6961, 7309, 8353, 9281]

private theorem valid29 : Valid 29 primes29 :=
  period_test (by norm_num [primes29]) (by decide +kernel)

private def tested29 : PLift (run 29 primes29 = true) := ⟨by decide +kernel⟩

private def primes31 : List ℕ :=
  [311, 373, 1117, 1303, 1489, 1861, 2791, 3907, 5209, 5581]

private theorem valid31 : Valid 31 primes31 :=
  period_test (by norm_num [primes31]) (by decide +kernel)

private def tested31 : PLift (run 31 primes31 = true) := ⟨by decide +kernel⟩

private def primes37 : List ℕ :=
  [149, 223, 593, 1481, 1777, 1999, 2221, 2591, 3109, 3331, 4441, 4663, 6217]

private theorem valid37 : Valid 37 primes37 :=
  period_test (by norm_num [primes37]) (by decide +kernel)

private def tested37 : PLift (run 37 primes37 = true) := ⟨by decide +kernel⟩

private def primes41 : List ℕ :=
  [83, 739, 821, 1231, 1723, 2297, 2953, 3691, 5167, 5741, 10169]

private theorem valid41 : Valid 41 primes41 :=
  period_test (by norm_num [primes41]) (by decide +kernel)

private def tested41 : PLift (run 41 primes41 = true) := ⟨by decide +kernel⟩

private def primes43 : List ℕ :=
  [173, 431, 1033, 1291, 1549, 1721, 3011, 3613, 4129, 4817, 7741, 9719, 10321, 10837]

private theorem valid43 : Valid 43 primes43 :=
  period_test (by norm_num [primes43]) (by decide +kernel)

private def tested43 : PLift (run 43 primes43 = true) := ⟨by decide +kernel⟩

private def primes47 : List ℕ :=
  [283, 659, 941, 1129, 1693, 2351, 2633, 3761, 4231, 4513, 5641]

private theorem valid47 : Valid 47 primes47 :=
  period_test (by norm_num [primes47]) (by decide +kernel)

private def tested47 : PLift (run 47 primes47 = true) := ⟨by decide +kernel⟩

private def primes53 : List ℕ :=
  [107, 743, 1061, 1697, 2969, 3181, 4241, 6043, 6361, 6679, 10177, 11131]

private theorem valid53 : Valid 53 primes53 :=
  period_test (by norm_num [primes53]) (by decide +kernel)

private def tested53 : PLift (run 53 primes53 = true) := ⟨by decide +kernel⟩

private def primes59 : List ℕ :=
  [709, 827, 1063, 1181, 1889, 2833, 3541, 4721, 4957, 11329, 12037, 12391, 13099]

private theorem valid59 : Valid 59 primes59 :=
  period_test (by norm_num [primes59]) (by decide +kernel)

private def tested59 : PLift (run 59 primes59 = true) := ⟨by decide +kernel⟩

private def primes61 : List ℕ :=
  [367, 733, 977, 1709, 1831, 2441, 4271, 5857, 6833, 7321, 7687, 13177, 15373, 17569, 21961, 23059, 25621]

private theorem valid61 : Valid 61 primes61 :=
  period_test (by norm_num [primes61]) (by decide +kernel)

private def tested61 : PLift (run 61 primes61 = true) := ⟨by decide +kernel⟩

private def primes67 : List ℕ :=
  [269, 1609, 1877, 2011, 3217, 4021, 4289, 4691, 8443, 9649, 10453, 11257, 14071]

private theorem valid67 : Valid 67 primes67 :=
  period_test (by norm_num [primes67]) (by decide +kernel)

private def tested67 : PLift (run 67 primes67 = true) := ⟨by decide +kernel⟩

private def primes71 : List ℕ :=
  [569, 853, 1279, 2131, 2273, 2557, 4261, 5113, 6959, 8521, 9941, 12781, 13633, 17041]

private theorem valid71 : Valid 71 primes71 :=
  period_test (by norm_num [primes71]) (by decide +kernel)

private def tested71 : PLift (run 71 primes71 = true) := ⟨by decide +kernel⟩

private def primes73 : List ℕ :=
  [293, 439, 877, 1753, 3067, 3943, 6133, 6571, 8761, 9199, 9929, 10513]

private theorem valid73 : Valid 73 primes73 :=
  period_test (by norm_num [primes73]) (by decide +kernel)

private def tested73 : PLift (run 73 primes73 = true) := ⟨by decide +kernel⟩

private def primes79 : List ℕ :=
  [317, 1423, 2213, 2371, 2687, 3319, 3793, 5531, 5689, 6637, 8849, 12641, 14221, 29863, 33181]

private theorem valid79 : Valid 79 primes79 :=
  period_test (by norm_num [primes79]) (by decide +kernel)

private def tested79 : PLift (run 79 primes79 = true) := ⟨by decide +kernel⟩

private def primes83 : List ℕ :=
  [167, 499, 997, 1163, 1993, 2657, 4649, 10459, 11621, 11953, 17431, 18593, 26561, 29881, 39509, 39841]

private theorem valid83 : Valid 83 primes83 :=
  period_test (by norm_num [primes83]) (by decide +kernel)

private def tested83 : PLift (run 83 primes83 = true) := ⟨by decide +kernel⟩

private def primes89 : List ℕ :=
  [179, 1069, 2137, 2671, 3739, 4273, 7121, 7477, 8011, 18691, 19937, 25633, 59809, 64081]

private theorem valid89 : Valid 89 primes89 :=
  period_test (by norm_num [primes89]) (by decide +kernel)

private def tested89 : PLift (run 89 primes89 = true) := ⟨by decide +kernel⟩

private def primes97 : List ℕ :=
  [389, 971, 1553, 1747, 3881, 4657, 5821, 6791, 8731, 11447, 22699, 25609, 31817, 48889]

private theorem valid97 : Valid 97 primes97 :=
  period_test (by norm_num [primes97]) (by decide +kernel)

private def tested97 : PLift (run 97 primes97 = true) := ⟨by decide +kernel⟩

private def primes101 : List ℕ :=
  [607, 809, 1213, 3637, 4243, 5657, 8081, 9091, 9697, 18181, 21211, 25453, 32321, 33937, 48481, 77569]

private theorem valid101 : Valid 101 primes101 :=
  period_test (by norm_num [primes101]) (by decide +kernel)

private def tested101 : PLift (run 101 primes101 = true) := ⟨by decide +kernel⟩

private def primes103 : List ℕ :=
  [619, 1031, 1237, 2473, 3709, 4327, 7211, 7417, 12979, 15451, 16481, 18541, 19777, 41201, 43261, 46351]

private theorem valid103 : Valid 103 primes103 :=
  period_test (by norm_num [primes103]) (by decide +kernel)

private def tested103 : PLift (run 103 primes103 = true) := ⟨by decide +kernel⟩

private def primes107 : List ℕ :=
  [643, 857, 1499, 2141, 3853, 6421, 9631, 10273, 12841, 17977, 21401, 30817, 32957, 46439, 51361, 57781, 59921, 67411, 77041, 95231]

private theorem valid107 : Valid 107 primes107 :=
  period_test (by norm_num [primes107]) (by decide +kernel)

private def tested107 : PLift (run 107 primes107 = true) := ⟨by decide +kernel⟩

private def primes109 : List ℕ :=
  [1091, 2617, 3271, 5233, 5669, 9157, 9811, 17659, 18313, 26161, 31393, 39241]

private theorem valid109 : Valid 109 primes109 :=
  period_test (by norm_num [primes109]) (by decide +kernel)

private def tested109 : PLift (run 109 primes109 = true) := ⟨by decide +kernel⟩

private def primes113 : List ℕ :=
  [227, 1583, 2713, 3391, 3617, 6329, 6781, 9041, 16273, 19211, 20341, 23279, 28477, 48817, 54919]

private theorem valid113 : Valid 113 primes113 :=
  period_test (by norm_num [primes113]) (by decide +kernel)

private def tested113 : PLift (run 113 primes113 = true) := ⟨by decide +kernel⟩

private def primes127 : List ℕ :=
  [509, 2287, 3049, 3557, 5081, 7621, 15241, 18289, 18797, 22861, 26417, 37339, 56897, 60961, 68581]

private theorem valid127 : Valid 127 primes127 :=
  period_test (by norm_num [primes127]) (by decide +kernel)

private def tested127 : PLift (run 127 primes127 = true) := ⟨by decide +kernel⟩

private def primes131 : List ℕ :=
  [263, 787, 1049, 2621, 3931, 5503, 9433, 12577, 14149, 18341, 23581, 25939, 28297, 33013]

private theorem valid131 : Valid 131 primes131 :=
  period_test (by norm_num [primes131]) (by decide +kernel)

private def tested131 : PLift (run 131 primes131 = true) := ⟨by decide +kernel⟩

private def primes137 : List ℕ :=
  [823, 1097, 2467, 2741, 4111, 4933, 6577, 7673, 8221, 15619, 19181, 23017, 28771, 30689, 51787, 65761, 68501]

private theorem valid137 : Valid 137 primes137 :=
  period_test (by norm_num [primes137]) (by decide +kernel)

private def tested137 : PLift (run 137 primes137 = true) := ⟨by decide +kernel⟩

private def primes139 : List ℕ :=
  [557, 1669, 2503, 5839, 6673, 10009, 11677, 12511, 15569, 38921, 62273, 66721, 83401, 120097, 173473, 175141]

private theorem valid139 : Valid 139 primes139 :=
  period_test (by norm_num [primes139]) (by decide +kernel)

private def tested139 : PLift (run 139 primes139 = true) := ⟨by decide +kernel⟩

private def primes149 : List ℕ :=
  [1193, 1789, 2087, 2683, 8941, 10729, 12517, 13411, 17881, 25033, 26821, 33377, 37549, 62581, 93871]

private theorem valid149 : Valid 149 primes149 :=
  period_test (by norm_num [primes149]) (by decide +kernel)

private def tested149 : PLift (run 149 primes149 = true) := ⟨by decide +kernel⟩

private def primes151 : List ℕ :=
  [907, 1511, 2417, 2719, 4229, 5437, 6343, 13591, 18121, 23557, 36241, 38053, 42281, 54361]

private theorem valid151 : Valid 151 primes151 :=
  period_test (by norm_num [primes151]) (by decide +kernel)

private def tested151 : PLift (run 151 primes151 = true) := ⟨by decide +kernel⟩

private def primes157 : List ℕ :=
  [1571, 3769, 4397, 5653, 7537, 9421, 15073, 25121, 30773, 32971, 43961, 98911, 113041, 135649, 167677, 263761]

private theorem valid157 : Valid 157 primes157 :=
  period_test (by norm_num [primes157]) (by decide +kernel)

private def tested157 : PLift (run 157 primes157 = true) := ⟨by decide +kernel⟩

private def primes163 : List ℕ :=
  [653, 2609, 5869, 6521, 9781, 10433, 11411, 13693, 15649, 18257, 23473, 26407, 34231, 41077, 41729, 45641, 78241, 82153]

private theorem valid163 : Valid 163 primes163 :=
  period_test (by norm_num [primes163]) (by decide +kernel)

private def tested163 : PLift (run 163 primes163 = true) := ⟨by decide +kernel⟩

theorem lifts (x b c : ℕ) (hs : x^2=1+2^13+2^b+2^c)
    (hb : b%5040=13) (hc : c%5040=5024) :
    ∃ u v : ℕ, b=13+D*9*u ∧ c+16=D*9*v := by
  let B := b/5040
  let C := c/5040+1
  have eb : b=13+5040*B := by unfold B; omega
  have ec : c+16=5040*C := by unfold C; omega
  have he : (256*x)^2=rhs (2^5040) B C := by
    rw [mul_pow,hs,eb,pow_add,rhs,← pow_mul,← pow_mul,← ec,pow_add]
    ring
  have h11 := lift (by decide) valid11 tested11.down he
  have h13 := combine (by decide : Nat.Coprime 11 13) h11
    (lift (by decide) valid13 tested13.down he)
  have h17 := combine (by decide : Nat.Coprime 143 17) h13
    (lift (by decide) valid17 tested17.down he)
  have h19 := combine (by decide : Nat.Coprime 2431 19) h17
    (lift (by decide) valid19 tested19.down he)
  have h23 := combine (by decide : Nat.Coprime 46189 23) h19
    (lift (by decide) valid23 tested23.down he)
  have h29 := combine (by decide : Nat.Coprime 1062347 29) h23
    (lift (by decide) valid29 tested29.down he)
  have h31 := combine (by decide : Nat.Coprime 30808063 31) h29
    (lift (by decide) valid31 tested31.down he)
  have h37 := combine (by decide : Nat.Coprime 955049953 37) h31
    (lift (by decide) valid37 tested37.down he)
  have h41 := combine (by decide : Nat.Coprime 35336848261 41) h37
    (lift (by decide) valid41 tested41.down he)
  have h43 := combine (by decide : Nat.Coprime 1448810778701 43) h41
    (lift (by decide) valid43 tested43.down he)
  have h47 := combine (by decide : Nat.Coprime 62298863484143 47) h43
    (lift (by decide) valid47 tested47.down he)
  have h53 := combine (by decide : Nat.Coprime 2928046583754721 53) h47
    (lift (by decide) valid53 tested53.down he)
  have h59 := combine (by decide : Nat.Coprime 155186468939000213 59) h53
    (lift (by decide) valid59 tested59.down he)
  have h61 := combine (by decide : Nat.Coprime 9156001667401012567 61) h59
    (lift (by decide) valid61 tested61.down he)
  have h67 := combine (by decide : Nat.Coprime 558516101711461766587 67) h61
    (lift (by decide) valid67 tested67.down he)
  have h71 := combine (by decide : Nat.Coprime 37420578814667938361329 71) h67
    (lift (by decide) valid71 tested71.down he)
  have h73 := combine (by decide : Nat.Coprime 2656861095841423623654359 73) h71
    (lift (by decide) valid73 tested73.down he)
  have h79 := combine (by decide : Nat.Coprime 193950859996423924526768207 79) h73
    (lift (by decide) valid79 tested79.down he)
  have h83 := combine (by decide : Nat.Coprime 15322117939717490037614688353 83) h79
    (lift (by decide) valid83 tested83.down he)
  have h89 := combine (by decide : Nat.Coprime 1271735788996551673122019133299 89) h83
    (lift (by decide) valid89 tested89.down he)
  have h97 := combine (by decide : Nat.Coprime 113184485220693098907859702863611 97) h89
    (lift (by decide) valid97 tested97.down he)
  have h101 := combine (by decide : Nat.Coprime 10978895066407230594062391177770267 101) h97
    (lift (by decide) valid101 tested101.down he)
  have h103 := combine (by decide : Nat.Coprime 1108868401707130290000301508954796967 103) h101
    (lift (by decide) valid103 tested103.down he)
  have h107 := combine (by decide : Nat.Coprime 114213445375834419870031055422344087601 107) h103
    (lift (by decide) valid107 tested107.down he)
  have h109 := combine (by decide : Nat.Coprime 12220838655214282926093322930190817373307 109) h107
    (lift (by decide) valid109 tested109.down he)
  have h113 := combine (by decide : Nat.Coprime 1332071413418356838944172199390799093690463 113) h109
    (lift (by decide) valid113 tested113.down he)
  have h127 := combine (by decide : Nat.Coprime 150524069716274322800691458531160297587022319 127) h113
    (lift (by decide) valid127 tested127.down he)
  have h131 := combine (by decide : Nat.Coprime 19116556853966838995687815233457357793551834513 131) h127
    (lift (by decide) valid131 tested131.down he)
  have h137 := combine (by decide : Nat.Coprime 2504268947869655908435103795582913870955290321203 137) h131
    (lift (by decide) valid137 tested137.down he)
  have h139 := combine (by decide : Nat.Coprime 343084845858142859455609219994859200320874774004811 139) h137
    (lift (by decide) valid139 tested139.down he)
  have h149 := combine (by decide : Nat.Coprime 47688793574281857464329681579285428844601593586668729 149) h139
    (lift (by decide) valid149 tested149.down he)
  have h151 := combine (by decide : Nat.Coprime 7105630242567996762185122555313528897845637444413640621 151) h149
    (lift (by decide) valid151 tested151.down he)
  have h157 := combine (by decide : Nat.Coprime 1072950166627767511089953505852342863574691254106459733771 157) h151
    (lift (by decide) valid157 tested157.down he)
  have h163 := combine (by decide : Nat.Coprime 168453176160559499241122700418817829581226526894714178202047 163) h157
    (lift (by decide) valid163 tested163.down he)
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := h163
  refine ⟨u,v,?_,?_⟩
  · rw [eb,hu,D]
    ring
  · rw [ec,hv,D]
    ring

end Third13

/-! ## Lifting the equal ternary digits -/

namespace Third13

private theorem digit {k i z : ℕ}
    (h : Nat.ModEq (h0*3^k*3) (D*9*z) (h0*3^k*i)) :
    ∃ u, D*9*z = D*3^(k+2)*u ∧ u%3 = (2*i)%3 := by
  have hd : 9*3^k ∣ h0*3^k := mul_dvd_mul (by decide : 9 ∣ h0) (dvd_refl _)
  have hh : 9*3^k ∣ D*9*z :=
    (h.dvd_iff (dvd_mul_of_dvd_left hd 3)).mpr (dvd_mul_of_dvd_left hd i)
  rw [show D*9*z=9*(D*z) by ring] at hh
  have hc : Nat.Coprime (3^k) D := (by decide : Nat.Coprime 3 D).pow_left _
  have hz : 3^k ∣ z := hc.dvd_of_dvd_mul_left
    ((mul_dvd_mul_iff_left (by decide : (9:ℕ)≠0)).mp hh)
  obtain ⟨u,rfl⟩ := hz
  refine ⟨u,by rw [pow_add];ring,?_⟩
  have hm := h.of_dvd (mul_dvd_mul hd (dvd_refl 3))
  rw [show D*9*(3^k*u)=9*3^k*(D*u) by ring,
    show h0*3^k*i=9*3^k*(h0/9*i) by rw [show h0*3^k*i=(9*(h0/9))*3^k*i by rfl]; ring] at hm
  have hu := Nat.ModEq.mul_left_cancel' (by positivity : 9*3^k ≠ 0) hm
  unfold Nat.ModEq at hu
  rw [Nat.mul_mod,Nat.mul_mod (h0/9),show D%3=1 by decide,
    show (h0/9)%3=2 by decide,one_mul,Nat.mod_mod] at hu
  rw [hu,Nat.mul_mod 2 i]

theorem raise (x b c k : ℕ) (hs : x^2=1+2^13+2^b+2^c)
    (hb0 : b%5040=13) (hc0 : c%5040=5024)
    (i : ℕ) (hi : i=1 ∨ i=2)
    (hb : (b:ℤ) ≡ 13+↑(h0*3^k)*i [ZMOD ↑(h0*3^k*3)])
    (hc : (c:ℤ) ≡ -16+↑(h0*3^k)*i [ZMOD ↑(h0*3^k*3)]) :
    ∃ u v : ℕ, b=13+D*3^(k+2)*u ∧ c+16=D*3^(k+2)*v ∧ u%3=v%3 ∧ u%3≠0 := by
  obtain ⟨U,V,hU,hV⟩ := lifts x b c hs hb0 hc0
  have hb' : Nat.ModEq (h0*3^k*3) (D*9*U) (h0*3^k*i) := by
    apply Int.natCast_modEq_iff.mp
    rw [Nat.cast_mul (h0*3^k)]
    rw [hU,Nat.cast_add,Nat.cast_ofNat] at hb
    exact Int.ModEq.add_left_cancel' 13 hb
  have hc' : Nat.ModEq (h0*3^k*3) (D*9*V) (h0*3^k*i) := by
    apply Int.natCast_modEq_iff.mp
    rw [← hV,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul (h0*3^k)]
    have hz := hc.add_right 16
    rw [show (-16:ℤ)+↑(h0*3^k)*i+16=↑(h0*3^k)*i by ring] at hz
    exact hz
  obtain ⟨u,hu,hu'⟩ := digit hb'
  obtain ⟨v,hv,hv'⟩ := digit hc'
  exact ⟨u,v,by rw [hU,hu],hV.trans hv,hu'.trans hv'.symm,by omega⟩

private theorem minus_one {r : ℕ} (hr : Odd r) : 2^(3*r)%9=8 := by
  obtain ⟨m,rfl⟩ := hr
  have h : Nat.ModEq 9 (2^6) 1 := by decide
  have ht := (h.pow m).mul_right (2^3)
  rw [one_pow,one_mul,←pow_mul,←pow_add] at ht
  rw [show 3*(2*m+1)=6*m+3 by omega]
  exact ht

private theorem cube {T : ℕ} (h9 : T%9=8) :
    ((T : ZMod ((T^2+1-T)/3))^2)^3 = 1 := by
  let Q := (T^2+1-T)/3
  have hle := Nat.le_self_pow (by decide : 2≠0) T
  have h9' : T^2%9=1 := by rw [Nat.pow_mod,h9]
  have hm : Nat.ModEq Q T (T^2+1) :=
    (Nat.modEq_iff_dvd' (by omega)).mpr ⟨3,by unfold Q; omega⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ Q).mpr hm
  push_cast at h
  change ((T : ZMod Q)^2)^3 = 1
  linear_combination -((T:ZMod Q)^4 + T^3 - T - 1) * h

private theorem scaled {x b c i j : ℕ} (hs : x^2=1+2^13+2^b+2^c)
    (hb : b=13+i) (hc : c+16=j) :
    (256*x)^2=8193*65536+2^29*2^i+2^j := by
  rw [mul_pow,hs,hb,←hc,pow_add,pow_add]
  ring

theorem bridge (x b c k u v d : ℕ) (hs : x^2=1+2^13+2^b+2^c)
    (hb : b=13+D*3^(k+2)*u) (hc : c+16=D*3^(k+2)*v)
    (huv : u%3=v%3) (hu : u%3≠0) (hk : 1 ≤ k)
    (hd : 2*d ∣ D) (hodd : d%2=1) (hmod : d%3≠0) :
    (if (D/(2*d)*u)%3=1 then (1:ℤ) else -1) * jacobiSym 3 10676502420576787 *
      jacobiSym ((if (D/(2*d)*u)%3=1 then (21845:ℤ) else -178978816)
        +178956971*(2:ℤ)^(d*3^(k+2))) 10676502420576787 ≠ -1 := by
  let h := D/(2*d)
  let T := 2^(d*3^(k+2))
  let Q := (T^2+1-T)/3
  let e := h*u%3
  have hd0 : d≠0 := by intro hd'; subst d; exact hmod rfl
  have hm : 2*d*h=D := Nat.mul_div_cancel' hd
  have hn : ¬3 ∣ h := by
    intro h3
    apply (by decide : ¬3 ∣ D)
    rw [←hm]
    exact dvd_mul_of_dvd_right h3 _
  have he : e=1 ∨ e=2 := by
    have h' : ¬3 ∣ h*u := fun hw =>
      ((Nat.prime_three.dvd_mul.mp hw).resolve_left hn |> Nat.mod_eq_zero_of_dvd |> hu)
    unfold e
    omega
  have ht : 27 ≤ d*3^(k+2) := by
    have hl := Nat.pow_le_pow_right (by decide : 0<3) (by omega : 3≤k+2)
    exact le_trans hl (Nat.le_mul_of_pos_left _ (by omega))
  have hT : 2^27 ≤ T := Nat.pow_le_pow_right (by decide) ht
  have h8 : T%8=0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 3 ≤ d*3^(k+2)))
  have h9 : T%9=8 := by
    have ho : Odd (d*3^(k+1)) := (Nat.odd_iff.mpr hodd).mul (show Odd 3 by decide).pow
    unfold T
    rw [show d*3^(k+2) = 3*(d*3^(k+1)) by rw [pow_succ 3 (k+1)]; ring]
    exact minus_one ho
  have hpow (w : ℕ) (hw : u%3=w%3) : (2:ZMod Q)^(D*3^(k+2)*w)=(T:ZMod Q)^(2*e) := by
    have hw' : h*w%3=e := (Nat.ModEq.mul_left h (show Nat.ModEq 3 w u from hw.symm))
    have ht' : (2:ZMod Q)^(d*3^(k+2))=(T:ZMod Q) := by unfold T; push_cast; rfl
    rw [show D*3^(k+2)*w = d*3^(k+2)*2*(h*w) by rw [←hm]; ring,
      pow_mul,pow_mul 2 (d*3^(k+2)) 2,ht',pow_eq_pow_mod (h*w) (cube h9),hw',pow_mul]
  have hres : Nat.ModEq Q ((256*x)^2) (8193*65536+536870913*T^(2*e)) := by
    rw [scaled hs hb hc]
    apply (ZMod.natCast_eq_natCast_iff _ _ Q).mp
    push_cast
    rw [hpow u rfl,hpow v huv]
    ring
  have hc' := transfer (256*x) T e he hT h8 h9 hres
  unfold T at hc'
  push_cast at hc'
  exact hc'

open Product

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem data :
    ∀ f ∈ 23 :: fs, 2*(L*f) ∣ D ∧ L*f%2=1 ∧ L*f%3≠0 := by decide +kernel

private theorem orientation :
    ∀ f ∈ fs, (D/(2*(L*f)))%3 = 1 := by decide +kernel

private def proofData36 : PLift (((21845:ℤ):ZMod P)^23 = (B:ZMod P)^22*((-178978816:ℤ):ZMod P)) := ⟨by decide +kernel⟩
private theorem num1 : ((21845:ℤ):ZMod P)^23 = (B:ZMod P)^22*((-178978816:ℤ):ZMod P) := proofData36.down
private def proofData37 : PLift ((-((-178978816:ℤ):ZMod P))^M ≠ (B:ZMod P)^M) := ⟨by rw [Ne, ← (ZMod.val_injective _).eq_iff,PowerCheck.valpow,PowerCheck.valpow]; decide +kernel⟩
private theorem num2 : (-((-178978816:ℤ):ZMod P))^M ≠ (B:ZMod P)^M := proofData37.down
private def proofData38 : PLift (((-178978816:ℤ):ZMod P)^23 = (B:ZMod P)^22*((21845:ℤ):ZMod P)) := ⟨by decide +kernel⟩
private theorem num3 : ((-178978816:ℤ):ZMod P)^23 = (B:ZMod P)^22*((21845:ℤ):ZMod P) := proofData38.down
private def proofData39 : PLift ((-((21845:ℤ):ZMod P))^M ≠ (B:ZMod P)^M) := ⟨by rw [Ne, ← (ZMod.val_injective _).eq_iff,PowerCheck.valpow,PowerCheck.valpow]; decide +kernel⟩
private theorem num4 : (-((21845:ℤ):ZMod P))^M ≠ (B:ZMod P)^M := proofData39.down
private def TestSign (t : ℤ) (f e : ℕ) : Prop :=
  (if e=1 then (1:ℤ) else -1) * jacobiSym 3 P *
      jacobiSym (val (if e=1 then 21845 else -178978816) t f) P ≠ -1
private theorem pos_sign {t : ℤ} {f : ℕ} (h : TestSign t f 1) :
    jacobiSym 3 P * jacobiSym (val 21845 t f) P ≠ -1 := by
  unfold TestSign at h
  simp only [ite_true,one_mul] at h
  exact h
private theorem neg_sign {t : ℤ} {f : ℕ} (h : TestSign t f 2) :
    -jacobiSym 3 P * jacobiSym (val (-178978816) t f) P ≠ -1 := by
  unfold TestSign at h
  simp only [show (2:ℕ)≠1 by decide,ite_false,neg_one_mul] at h
  exact h

theorem diagonal (x b c k : ℕ) (hs : x^2=1+2^13+2^b+2^c)
    (hb0 : b%5040=13) (hc0 : c%5040=5024)
    (i : ℕ) (hi : i=1 ∨ i=2) (hk : 1 ≤ k)
    (hb : (b:ℤ) ≡ 13+↑(h0*3^k)*i [ZMOD ↑(h0*3^k*3)])
    (hc : (c:ℤ) ≡ -16+↑(h0*3^k)*i [ZMOD ↑(h0*3^k*3)]) : False := by
  obtain ⟨u,v,hb',hc',huv,hu⟩ := Third13.raise x b c k hs hb0 hc0 i hi hb hc
  let t := (2:ℤ)^(L*3^(k+2))
  have ht : orderOf (t:ZMod P) = M := by
    simp only [t,Int.cast_pow,Int.cast_ofNat]
    exact Product.order k hk
  have test (f : ℕ) (hf : f ∈ 23 :: fs) :
      TestSign t f (((D/(2*(L*f)))%3*(u%3))%3) := by
    obtain ⟨hd,ho,hm⟩ := data f hf
    have h := bridge x b c k u v (L*f) hs hb' hc' huv hu hk hd ho hm
    rw [Nat.mul_mod (D/(2*(L*f))) u,show L*f*3^(k+2) = L*3^(k+2)*f by ring,pow_mul] at h
    exact h
  have hj := jacobiSym.eq_one_or_neg_one (by decide : Int.gcd 3 P=1)
  have hj' : -jacobiSym 3 P = 1 ∨ -jacobiSym 3 P = -1 := by
    rcases hj with h|h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl ((congrArg Neg.neg h).trans (neg_neg _))
  have many (f : ℕ) (hf : f ∈ fs) : TestSign t f (u%3) := by
    have hx := test f (List.mem_cons_of_mem 23 hf)
    rw [orientation f hf,one_mul,Nat.mod_mod] at hx
    exact hx
  have h23 := test 23 List.mem_cons_self
  rw [show (D/(2*(L*23)))%3=2 by decide] at h23
  have cases : u%3=1 ∨ u%3=2 := by exact (show ∀ z : ℕ, z%3≠0 → z%3=1 ∨ z%3=2 from by intro z hz; omega) u hu
  rcases cases with h|h
  · rw [h] at many h23
    exact conflict 21845 (-178978816) (jacobiSym 3 P) t ht num1 num2 hj
      (fun f hf => pos_sign (many f hf)) (neg_sign h23)
  · rw [h] at many h23
    refine conflict (-178978816) 21845 (-jacobiSym 3 P) t ht num3 num4 hj'
      (fun f hf => neg_sign (many f hf)) ?_
    rw [neg_neg]
    exact pos_sign h23

end Third13

/-! ## Possible triples with smallest exponent below 16 -/

namespace Departure

def Base (a b c : ℕ) : Prop :=
  (a = 8 ∧ ((b%5040 = 13 ∧ c%5040 = 13) ∨ (b%5040 = 5029 ∧ c%5040 = 5029))) ∨
  (a = 9 ∧ ((b%5040 = 9 ∧ c%5040 = 5028) ∨ (b%5040 = 15 ∧ c%5040 = 15))) ∨
  (a = 12 ∧ ((b%5040 = 21 ∧ c%5040 = 21) ∨ (b%5040 = 5025 ∧ c%5040 = 5025))) ∨
  (a = 13 ∧ ((b%5040 = 13 ∧ (c%5040 = 8 ∨ c%5040 = 2528 ∨ c%5040 = 5024)) ∨
             (b%5040 = 23 ∧ c%5040 = 23))) ∨
  (a = 15 ∧ ((b%5040 = 15 ∧ (c%5040 = 9 ∨ c%5040 = 2529)) ∨
             (b%5040 = 27 ∧ c%5040 = 27)))

private theorem matched {a b c : ℕ} (ha : a = 8 ∨ a = 9 ∨ a = 12 ∨ a = 13 ∨ a = 15)
    (hf : Family a b c) (hodd : b%2 = 1 ∨ c%2 = 1) (hc : c%4 ≠ 2) : Base a b c := by
  unfold Family at hf
  unfold Base
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at hf ⊢ <;> omega

private theorem isolated {a b c : ℕ} (ha : a = 8 ∨ a = 9 ∨ a = 12 ∨ a = 13 ∨ a = 15)
    (hf : Family b c a) (hodd : c%2 = 1) (ha' : a%4 ≠ 2) : Base a b c := by
  unfold Family at hf
  unfold Base
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at hf ⊢ <;> omega

theorem bases (x a b c : ℕ) (hab : a < b) (hbc : b < c) (hc : c%2 = 1)
    (ha : a = 8 ∨ a = 9 ∨ a = 12 ∨ a = 13 ∨ a = 15)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^c)
    (hf : Families a b c) :
    Base a b c ∨ Base a c b := by
  rcases hf with hf | hf | hf
  · have heq := hf.1
    exact .inl (matched ha hf (.inr hc) (cancellation x a b c hab (by omega) hsq))
  · have heq := hf.1
    exact .inr (matched ha hf (.inl hc)
      (cancellation x a c b (by omega) (by omega) (by rw [hsq]; ring)))
  · have heq := hf.1
    exact .inl (isolated ha hf hc (cancellation x b c a hbc (by omega) (by rw [hsq]; ring)))

def LiftTest (a u v m q : ℕ) (B C : ℤ) : Prop :=
  ∀ i < q, ∀ j < q,
    ((↑(u+m*i) : ℤ) ≡ B [ZMOD ↑(m*q/2)] ∧ (↑(v+m*j) : ℤ) ≡ C [ZMOD ↑(m*q/2)]) ∨
    ∃ p : ℕ, p ≤ 1905499 ∧ p.Prime ∧ p%2 = 1 ∧
      (2 : ZMod p)^(m*q) = 1 ∧
      let z := (1 + (2 : ZMod p)^a + 2^(u+m*i) + 2^(v+m*j)) ^ ((p-1)/2)
      z ≠ 0 ∧ z ≠ 1

private theorem decomposition (b m q : ℕ) :
    b = b%m + m*((b/m)%q) + m*q*((b/m)/q) := by
  calc
    b = b%m + m*(b/m) := (Nat.mod_add_div b m).symm
    _ = b%m + m*((b/m)%q + q*((b/m)/q)) := by rw [Nat.mod_add_div (b/m) q]
    _ = _ := by ring

private theorem lift_power {m q p : ℕ} (b : ℕ) (hp : (2 : ZMod p)^(m*q) = 1) :
    (2 : ZMod p)^b = 2^(b%m+m*((b/m)%q)) := by
  calc
    (2 : ZMod p)^b = 2^(b%m + m*((b/m)%q) + m*q*((b/m)/q)) :=
      congrArg (fun n : ℕ => (2 : ZMod p)^n) (decomposition b m q)
    _ = _ := by rw [pow_add, pow_mul _ (m*q), hp, one_pow, mul_one]

private theorem square_passes {p : ℕ} (hp : p.Prime) (ho : p%2 = 1) (x : ZMod p) :
    (x^2)^((p-1)/2) = 0 ∨ (x^2)^((p-1)/2) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← pow_mul, show 2*((p-1)/2) = p-1 by omega, ZMod.pow_card_sub_one]
  split <;> simp

theorem lift {a b c x m q : ℕ} {B C : ℤ} (hm : 2 ∣ m) (hq : q > 0)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^c) (h : LiftTest a (b%m) (c%m) m q B C) :
    (b : ℤ) ≡ B [ZMOD ↑(m*q/2)] ∧ (c : ℤ) ≡ C [ZMOD ↑(m*q/2)] := by
  rcases h _ (Nat.mod_lt (b/m) hq) _ (Nat.mod_lt (c/m) hq) with hgood | hbad
  · obtain ⟨hb,hc⟩ := hgood
    have mod (y : ℕ) : (y : ℤ) ≡ ↑(y%m+m*((y/m)%q)) [ZMOD ↑(m*q/2)] := by
      symm
      apply Int.modEq_iff_dvd.mpr
      have hn : m*q/2 ∣ m*q := by

        exact Nat.div_dvd_of_dvd (dvd_mul_of_dvd_left hm q)
      have hd : m*q/2 ∣ m*q*((y/m)/q) := dvd_mul_of_dvd_left hn _
      rw [show (y : ℤ) - ↑(y%m+m*((y/m)%q)) = ↑(m*q*((y/m)/q)) by
        exact sub_eq_iff_eq_add.mpr (by
          rw [add_comm, ← Nat.cast_add]
          exact congrArg Nat.cast (decomposition y m q))]
      exact Int.natCast_dvd_natCast.mpr hd
    exact ⟨(mod b).trans hb,(mod c).trans hc⟩
  · obtain ⟨p,_,hp,ho,hpow,hfail⟩ := hbad
    have hpass := square_passes hp ho (x : ZMod p)
    rw [← Nat.cast_pow, hsq] at hpass
    push_cast at hpass
    rw [lift_power b hpow, lift_power c hpow] at hpass
    exact False.elim (hpass.elim hfail.1 hfail.2)

def factors : List ℕ := [11,13,17,19,23,43,71,97,101,113,127]

private theorem join {z t : ℤ} (ms : List ℕ)
    (h : ∀ m ∈ ms, z ≡ t [ZMOD (m : ℤ)]) :
    z ≡ t [ZMOD ↑(ms.foldr Nat.lcm 1)] := by
  apply Int.modEq_iff_dvd.mpr
  apply Int.dvd_natAbs.mp
  rw [Int.natCast_dvd_natCast]
  induction ms with
  | nil => exact one_dvd _
  | cons m l ih =>
    exact Nat.lcm_dvd
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr
        (Int.modEq_iff_dvd.mp (h m (by simp)))))
      (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem fixed {a b c x : ℕ} {B C : ℤ}
    (hsq : x^2 = 1 + 2^a + 2^b + 2^c)
    (tests : ∀ q ∈ factors, LiftTest a (b%5040) (c%5040) 5040 q B C) :
    (b : ℤ) ≡ B [ZMOD ↑H] ∧ (c : ℤ) ≡ C [ZMOD ↑H] := by
  have pos : ∀ q ∈ factors, 0 < q := by decide +kernel
  let ms := factors.map (fun q => 5040*q/2)
  have heq : H = ms.foldr Nat.lcm 1 := by decide +kernel
  have hh : ∀ m ∈ ms, (b : ℤ) ≡ B [ZMOD ↑m] ∧ (c : ℤ) ≡ C [ZMOD ↑m] := by
    intro m hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    exact lift (by decide) (pos q hq) hsq (tests q hq)
  rw [heq]
  exact ⟨join ms (fun m hm => (hh m hm).1),join ms (fun m hm => (hh m hm).2)⟩

theorem special {b c x : ℕ} (hb : b%5040 = 13) (hc : c%5040 = 5024)
    (hsq : x^2 = 1 + 2^13 + 2^b + 2^c)
    (tests : ∀ q ∈ factors, LiftTest 13 13 5024 5040 q 13 (-16))
    (extra : LiftTest 13 13 (5040*71-16) (5040*71) 71 13 (-16)) :
    (b : ℤ) ≡ 13 [ZMOD ↑(71*H)] ∧ (c : ℤ) ≡ -16 [ZMOD ↑(71*H)] := by
  have tests : ∀ q ∈ factors, LiftTest 13 (b%5040) (c%5040) 5040 q 13 (-16) := by
    rw [hb,hc]; exact tests
  obtain ⟨h1,h2⟩ := fixed hsq tests
  have h3 := lift (by decide) (by decide) hsq (tests 71 (by decide))
  have h4 : b%(5040*71) = 13 ∧ c%(5040*71) = 5040*71-16 := by
    obtain ⟨hb',hc'⟩ := h3
    unfold Int.ModEq at hb' hc'
    omega
  have extra : LiftTest 13 (b%(5040*71)) (c%(5040*71)) (5040*71) 71 13 (-16) := by
    rw [h4.1,h4.2]; exact extra
  obtain ⟨h5,h6⟩ := lift (by decide) (by decide) hsq extra
  have heq : 71*H = [H,5040*71*71/2].foldr Nat.lcm 1 := by decide +kernel
  rw [heq]
  constructor
  · apply join
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h1
    · exact h5
  · apply join
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h2
    · exact h6

end Departure

/-! ## Centers for the initial prime tests -/

namespace Departure

def Center (a : ℕ) (B C : ℤ) : Prop :=
  (a=8 ∧ B=13 ∧ C=13) ∨ (a=8 ∧ B= -11 ∧ C= -11) ∨
  (a=9 ∧ B=9 ∧ C= -12) ∨ (a=9 ∧ B=15 ∧ C=15) ∨
  (a=12 ∧ B=21 ∧ C=21) ∨ (a=12 ∧ B= -15 ∧ C= -15) ∨
  (a=13 ∧ B=13 ∧ C=8) ∨ (a=13 ∧ B=13 ∧ C= -16) ∨
  (a=13 ∧ B=23 ∧ C=23) ∨ (a=15 ∧ B=15 ∧ C=9) ∨
  (a=15 ∧ B=27 ∧ C=27)

set_option maxHeartbeats 40000000
set_option maxRecDepth 20000

private def rows : List (ℕ × ℕ × ℕ × ℤ × ℤ) :=
  [(8,13,13,13,13),(8,5029,5029,-11,-11),
   (9,9,5028,9,-12),(9,15,15,15,15),
   (12,21,21,21,21),(12,5025,5025,-15,-15),
   (13,13,8,13,8),(13,13,2528,13,8),(13,13,5024,13,-16),(13,23,23,23,23),
   (15,15,9,15,9),(15,15,2529,15,9),(15,27,27,27,27)]

private def primes (m q : ℕ) : List ℕ :=
  match m,q with
  | 5040, 11 => [23, 67, 89, 199, 353, 397, 463, 617, 661, 683, 881, 991, 2113]
  | 5040, 13 => [53, 79, 131, 157, 313, 521, 547, 911, 937, 1093]
  | 5040, 17 => [103, 137, 239, 307, 409, 613, 919, 953, 1021, 1361, 1531, 2143, 2381]
  | 5040, 19 => [191, 229, 457, 571, 761, 1217, 1597, 2129, 2281, 3041, 4523, 4561]
  | 5040, 23 => [47, 139, 277, 461, 691, 829, 967, 1013, 1289, 1381, 1657, 1933, 3221, 3313]
  | 5040, 43 => [173, 431, 1033, 1291, 1549, 1721, 3011, 3613, 4129, 4817, 7741, 9719, 10321, 10837, 12041]
  | 5040, 71 => [569, 853, 1279, 2131, 2273, 2557, 4261, 5113, 6959, 8521, 9941, 12781, 13633, 17041, 17467, 22721, 23857]
  | 5040, 97 => [389, 971, 1553, 1747, 3881, 4657, 5821, 6791, 8731, 11447, 22699, 25609, 31817, 48889, 59753, 62081]
  | 5040, 101 => [607, 809, 1213, 3637, 4243, 5657, 8081, 9091, 9697, 18181, 21211, 25453, 32321, 33937, 48481, 77569, 98981, 106657, 127261, 145441]
  | 5040, 113 => [227, 1583, 2713, 3391, 3617, 6329, 6781, 9041, 16273, 19211, 20341, 23279, 28477, 48817, 54919, 58309, 63281, 65089, 65993]
  | 5040, 127 => [509, 2287, 3049, 3557, 5081, 7621, 15241, 18289, 18797, 22861, 26417, 37339, 56897, 60961, 68581, 85091, 121921, 125731]
  | 357840, 71 => [50411, 60493, 80657, 211723, 362953, 483937, 544429, 564593, 1209841, 1270333, 1411481, 1693777, 1905499]
  | _, _ => []

private abbrev Valid (m q : ℕ) : Prop :=
  ∀ p ∈ primes m q, p ≤ 1905499 ∧ p.Prime ∧ p%2 = 1 ∧ (2 : ZMod p)^(m*q) = 1

private def allLt (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && allLt f k

private theorem allLt_at {f : ℕ → Bool} {i k : ℕ} (h : allLt f k) (hi : i < k) : f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hl|hl
    · exact ih h.2 hl
    · exact hl.symm ▸ h.1

private def testPrime (m q p : ℕ) : Bool :=
  decide (p ≤ 1905499 ∧ 2 ≤ p ∧ p%2 = 1 ∧ ((2^m%p)^q)%p = 1) &&
    allLt (fun j => p%(j+2) != 0) (p.sqrt-1)

private theorem prime_ok {m q : ℕ} (h : (primes m q).all (testPrime m q)) : Valid m q := by
  intro p hp
  have ht := List.all_eq_true.mp h p hp
  rw [testPrime,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨hle,hp2,ho,hpow⟩,htrial⟩ := ht
  refine ⟨hle,Nat.prime_def_le_sqrt.mpr ⟨hp2,?_⟩,ho,?_⟩
  · intro j hj hj' hd
    have hn := allLt_at (i:=j-2) htrial (by omega)
    simp [Nat.sub_add_cancel hj,Nat.mod_eq_zero_of_dvd hd] at hn
  · have he := congrArg (fun r : ℕ => (r : ZMod p)) hpow
    rw [ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one,← pow_mul] at he
    exact he

private theorem valid_factors : ∀ q ∈ factors, Valid 5040 q := by
  have h : ∀ q ∈ factors, (primes 5040 q).all (testPrime 5040 q) = true := by decide +kernel
  exact fun q hq => prime_ok (h q hq)

private theorem valid_extra : Valid (5040*71) 71 :=
  prime_ok (by decide +kernel)

private def modpow (x e p : ℕ) :=
  if e < 8192 then x^e%p else (x^(e%1024)*(x^1024%p)^(e/1024))%p

private theorem modpow_eq (x e p : ℕ) : modpow x e p = x^e%p := by
  unfold modpow
  split
  · rfl
  · rw [Nat.mul_mod,←Nat.pow_mod,←Nat.mul_mod,←pow_mul,←pow_add,Nat.mod_add_div]

private def bad (a u v m i j p : ℕ) : Bool :=
  let z := 2^m%p
  let s := 1+2^a+(2^u%p)*z^i+(2^v%p)*z^j
  decide (1 < modpow (s%p) ((p-1)/2) p)

private theorem bad_ok {a u v m i j p : ℕ} (hp : p.Prime) (hb : bad a u v m i j p) :
    let z := (1 + (2 : ZMod p)^a + 2^(u+m*i) + 2^(v+m*j)) ^ ((p-1)/2)
    z ≠ 0 ∧ z ≠ 1 := by
  intro z
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have ht : 1 < z.val := by
    unfold bad at hb
    dsimp only at hb
    rw [decide_eq_true_eq,modpow_eq] at hb
    let s := 1+2^a+(2^u%p)*(2^m%p)^i+(2^v%p)*(2^m%p)^j
    have he : z = (((s%p)^((p-1)/2) : ℕ) : ZMod p) := by
      unfold z s
      rw [Nat.cast_pow,ZMod.natCast_mod,pow_add 2 u,pow_add 2 v,pow_mul 2 m i,pow_mul 2 m j]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
        ZMod.natCast_mod]
    rw [he,ZMod.val_natCast]
    exact hb
  constructor
  · intro he; rw [he,ZMod.val_zero] at ht; omega
  · intro he; rw [he,ZMod.val_one] at ht; omega

private def one (a u v m q : ℕ) (B C : ℤ) (i j : ℕ) : Bool :=
  (primes m q).any (bad a u v m i j) ||
  decide ((↑(u+m*i) : ℤ) ≡ B [ZMOD ↑(m*q/2)] ∧ (↑(v+m*j) : ℤ) ≡ C [ZMOD ↑(m*q/2)])

private def scan (a u v m q : ℕ) (B C : ℤ) : Bool :=
  allLt (fun i => allLt (one a u v m q B C i) (if u=v ∧ B=C then i+1 else q)) q

private theorem checked {a u v m q : ℕ} {B C : ℤ}
    (hp : Valid m q) (h : scan a u v m q B C) : LiftTest a u v m q B C := by
  intro i hi j hj
  unfold scan at h
  have h₁ := allLt_at h hi
  have h₂ := allLt_at h hj
  have he : one a u v m q B C i j := by
    by_cases hs : u=v ∧ B=C
    · obtain ⟨rfl,rfl⟩ := hs
      rcases le_total j i with hle|hle
      · exact allLt_at h₁ (by simp; omega)
      · have hw : one a u u m q B B j i := allLt_at h₂ (by simp; omega)
        have hb : bad a u u m i j = bad a u u m j i := by
          funext p
          unfold bad
          dsimp only
          rw [add_right_comm (1+2^a)]
        simpa only [one,hb,and_comm] using hw
    · exact allLt_at h₁ (by simpa [hs] using hj)
  unfold one at he
  simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at he
  rcases he with ⟨p,hm,hit⟩|he
  · obtain ⟨hle,hprime,ho,hpow⟩ := hp p hm
    exact .inr ⟨p,hle,hprime,ho,hpow,bad_ok hprime hit⟩
  · exact .inl he

private theorem extra : LiftTest 13 13 (5040*71-16) (5040*71) 71 13 (-16) :=
  checked valid_extra (by decide +kernel)

private def testedRow0 : PLift (∀ q ∈ factors, scan 8 13 13 5040 q (13) (13) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow1 : PLift (∀ q ∈ factors, scan 8 5029 5029 5040 q (-11) (-11) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow2 : PLift (∀ q ∈ factors, scan 9 9 5028 5040 q (9) (-12) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow3 : PLift (∀ q ∈ factors, scan 9 15 15 5040 q (15) (15) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow4 : PLift (∀ q ∈ factors, scan 12 21 21 5040 q (21) (21) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow5 : PLift (∀ q ∈ factors, scan 12 5025 5025 5040 q (-15) (-15) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow6 : PLift (∀ q ∈ factors, scan 13 13 8 5040 q (13) (8) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow7 : PLift (∀ q ∈ factors, scan 13 13 2528 5040 q (13) (8) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow8 : PLift (∀ q ∈ factors, scan 13 13 5024 5040 q (13) (-16) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow9 : PLift (∀ q ∈ factors, scan 13 23 23 5040 q (23) (23) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow10 : PLift (∀ q ∈ factors, scan 15 15 9 5040 q (15) (9) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow11 : PLift (∀ q ∈ factors, scan 15 15 2529 5040 q (15) (9) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private def testedRow12 : PLift (∀ q ∈ factors, scan 15 27 27 5040 q (27) (27) = true) := ⟨by
  simp only [factors, List.forall_mem_cons]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,by simp⟩ <;> decide +kernel⟩

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32000 in
private theorem complete :
    ∀ t ∈ rows, ∀ q ∈ factors,
      scan t.1 t.2.1 t.2.2.1 5040 q t.2.2.2.1 t.2.2.2.2 = true := by
  simp only [rows,List.forall_mem_cons]
  exact ⟨testedRow0.down,testedRow1.down,testedRow2.down,testedRow3.down,testedRow4.down,testedRow5.down,testedRow6.down,testedRow7.down,testedRow8.down,testedRow9.down,testedRow10.down,testedRow11.down,testedRow12.down,by simp⟩

private theorem assignment {a b c : ℕ} (hb : Base a b c) :
    ∃ B C : ℤ, (B=C ∨ B=a ∨ C=a) ∧ Center a B C ∧
      (a,b%5040,c%5040,B,C) ∈ rows := by
  rcases hb with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with ⟨s,t⟩ | ⟨s,t⟩ <;> rw [s,t]
    · exact ⟨13,13,by decide,by simp [Center],by decide +kernel⟩
    · exact ⟨-11,-11,by decide,by simp [Center],by decide +kernel⟩
  · rcases h with ⟨s,t⟩ | ⟨s,t⟩ <;> rw [s,t]
    · exact ⟨9,-12,by decide,by simp [Center],by decide +kernel⟩
    · exact ⟨15,15,by decide,by simp [Center],by decide +kernel⟩
  · rcases h with ⟨s,t⟩ | ⟨s,t⟩ <;> rw [s,t]
    · exact ⟨21,21,by decide,by simp [Center],by decide +kernel⟩
    · exact ⟨-15,-15,by decide,by simp [Center],by decide +kernel⟩
  · rcases h with ⟨s,t|t|t⟩ | ⟨s,t⟩ <;> rw [s,t]
    · exact ⟨13,8,by decide,by simp [Center],by decide +kernel⟩
    · exact ⟨13,8,by decide,by simp [Center],by decide +kernel⟩
    · exact ⟨13,-16,by decide,by simp [Center],by decide +kernel⟩
    · exact ⟨23,23,by decide,by simp [Center],by decide +kernel⟩
  · rcases h with ⟨s,t|t⟩ | ⟨s,t⟩ <;> rw [s,t]
    · exact ⟨15,9,by decide,by simp [Center],by decide +kernel⟩
    · exact ⟨15,9,by decide,by simp [Center],by decide +kernel⟩
    · exact ⟨27,27,by decide,by simp [Center],by decide +kernel⟩

theorem centered {a b c x : ℕ} (hb : Base a b c)
    (hsq : x^2 = 1 + 2^a + 2^b + 2^c) :
    ∃ B C : ℤ, (B=C ∨ B=a ∨ C=a) ∧ Center a B C ∧
      (b : ℤ) ≡ B [ZMOD period a B C] ∧ (c : ℤ) ≡ C [ZMOD period a B C] := by
  obtain ⟨B,C,hrep,hcent,hmem⟩ := assignment hb
  refine ⟨B,C,hrep,hcent,?_⟩
  have tests : ∀ q ∈ factors, LiftTest a (b%5040) (c%5040) 5040 q B C :=
    fun q hq => checked (valid_factors q hq) (complete _ hmem q hq)
  unfold period
  split
  · rename_i hs
    obtain ⟨rfl,rfl,rfl⟩ := hs
    simp [rows] at hmem
    rw [hmem.1,hmem.2] at tests
    simpa using special hmem.1 hmem.2 hsq tests extra
  · exact fixed hsq tests

end Departure

/-! ## Constant terms in the ternary tests -/

namespace Departure
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

private def opts : List ℕ := [1,2,5,7,10,11,13,14,17,19,22,23,26]
private theorem factors_ok : ∀ v ∈ opts, 0 < v ∧ 36*v*(H/(36*v)) = H ∧ H/(36*v)%3 ≠ 0 :=
  by decide +kernel

private def check (n z : ℕ) : Bool :=
  opts.any (fun v => checkSign 100 (cycl (z^v)%n) n false)

private def run (n : ℕ) : ℕ → ℕ → Bool
  | 0,z => z == 2^162%n
  | l+1,z => if check n z then run n l (z^3%n) else false

private def Loop (n l : ℕ) : Prop := run n (l+1) (2^162%n) = true
private def start (n k : ℕ) : ℕ := 2^(162*3^k)%n

private theorem any_level {n l : ℕ} (hn : Odd n) (h : Loop n l) (k : ℕ) :
    ∃ v ∈ opts, jacobiSym (↑(cycl (2^(162*3^k*v)))) n = -1 := by
  have inv (i : ℕ) : ∃ j, run n (j+1) (start n i) = true := by
    induction i with
    | zero => exact ⟨l,h⟩
    | succ i ih =>
      obtain ⟨j,hj⟩ := ih
      have hs : start n (i+1) = (start n i)^3%n := by
        unfold start
        rw [pow_succ, ← mul_assoc, pow_mul, Nat.pow_mod _ 3]
      rw [run] at hj
      split at hj
      · rw [hs]
        cases j with
        | zero =>
          rw [run,beq_iff_eq] at hj
          rw [hj]
          exact ⟨l,h⟩
        | succ j => exact ⟨j,hj⟩
      · contradiction
  obtain ⟨j,hj⟩ := inv k
  rw [run] at hj
  split at hj
  · rename_i hw
    unfold check at hw
    obtain ⟨v,hv,hc⟩ := List.any_eq_true.mp hw
    have hjac := sign_ok (Nat.odd_iff.mp hn) hc
    refine ⟨v,hv,Eq.trans (jacobiSym.mod_left' ?_) hjac⟩
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    have e (T : ℕ) : (cycl T : ZMod n) = (T:ZMod n)^2+1-T := by
      unfold cycl
      rw [Nat.cast_sub (Nat.le_succ_of_le (Nat.le_self_pow (by decide) T))]
      push_cast
      rfl
    rw [Int.cast_natCast,Int.cast_natCast,ZMod.natCast_mod,e,e]
    unfold start
    push_cast
    rw [ZMod.natCast_mod]
    push_cast
    rw [pow_mul _ (162*3^k)]
  · contradiction

private theorem fixed_numerator {i j h : ℕ} (hij : i+j=3) (hi : i<3) (hj : j<3)
    (hh : h%3 ≠ 0) (a T : ℕ) (B : ℤ) :
    numerator a i j h T B B = 2^16 + 2^(16+a) - 2^(16+B).toNat := by
  have ht : twist T (h*i%3) + twist T (h*j%3) = -1 := by
    rcases (show (i=1 ∧ j=2) ∨ (i=2 ∧ j=1) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals unfold twist; split_ifs <;> omega
  unfold numerator
  rw [add_assoc (2^16+2^(16+a) : ℤ),← mul_add,ht]
  ring

private theorem constant_jacobi {r n e : ℕ} {A : ℤ} (hn : Odd n) (hr : 3 ≤ r)
    (he : A = 2^e*n ∨ A = -(2^e*n))
    (h : jacobiSym (↑(cycl (2^r))) n = -1) :
    jacobiSym A (cycl (2^r)) = -1 := by
  have h8 : cycl (2^r)%8 = 1 := by
    have hd : 8 ∣ 2^r := pow_dvd_pow 2 hr
    have hs : 8 ∣ (2^r)^2 := dvd_pow hd (by decide)
    have := Nat.le_self_pow (by decide : 2 ≠ 0) (2^r)
    unfold cycl
    omega
  have ho : Odd (cycl (2^r)) := Nat.odd_iff.mpr (by omega)
  have h4 : cycl (2^r)%4 = 1 := by omega
  have h2 : jacobiSym 2 (cycl (2^r)) = 1 := by
    rw [jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h8, Nat.odd_iff.mp ho]
  have hp : jacobiSym (2^e*n) (cycl (2^r)) = -1 := by
    rw [jacobiSym.mul_left,jacobiSym.pow_left,h2,one_pow,one_mul,
      jacobiSym.quadratic_reciprocity_one_mod_four' hn h4,h]
  rcases he with hA|hA
  · rw [hA,hp]
  · rw [hA,jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four h4,one_mul,hp]

private theorem tail {a i j n l e : ℕ} {B : ℤ} (k : ℕ)
    (hi : i<3) (hj : j<3) (hij : i+j=3)
    (hb : -16 ≤ B) (hn : n%2 = 1) (h : Loop n l)
    (he : (2:ℤ)^16 + 2^(16+a) - 2^(16+B).toNat = 2^e*n ∨
          (2:ℤ)^16 + 2^(16+a) - 2^(16+B).toNat = -(2^e*n)) :
    let m := H * 3^(k+2)
    Excluded a (m*3) (B+m*i) (B+m*j) := by
  have hodd := Nat.odd_iff.mpr hn
  obtain ⟨v,hv,hc⟩ := any_level hodd h k
  obtain ⟨hpos,hprod,hmod⟩ := factors_ok v hv
  let r := 162*3^k*v
  have hr : 3 ≤ r := by
    have := Nat.one_le_pow k 3 (by decide)
    have := Nat.le_mul_of_pos_right (162*3^k) hpos
    unfold r
    omega
  have hm : H*3^(k+2) = r*2*(H/(36*v)) := by
    calc
      H*3^(k+2) = (36*v*(H/(36*v)))*3^(k+2) := by rw [hprod]
      _ = _ := by unfold r; rw [pow_add]; ring
  have hp : 0 < H*3^(k+2) := Nat.mul_pos (by decide +kernel) (pow_pos (by decide) _)
  apply ternary_transfer hm hp hb hb
  rw [fixed_numerator hij hi hj hmod]
  exact constant_jacobi hodd hr he hc

theorem constant_kernel {a : ℕ} {B : ℤ}
    (ht : (a=8 ∧ B=13) ∨ (a=8 ∧ B= -11) ∨ (a=12 ∧ B= -15))
    (k i j : ℕ) (hk : 2 ≤ k) (hi : i<3) (hj : j<3) (hij : i+j=3) :
    let m := (period a B B).toNat * 3^k
    Excluded a (m*3) (B+m*i) (B+m*j) := by
  obtain ⟨k,rfl⟩ : ∃ t, k = t+2 := ⟨k-2,by omega⟩
  rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact tail (a:=8) (B:=13) (n:=7935) (l:=54) (e:=16) k hi hj hij
      (by decide) (by decide) (by unfold Loop; decide +kernel) (by decide +kernel)
  · exact tail (a:=8) (B:= -11) (n:=526335) (l:=335) (e:=5) k hi hj hij
      (by decide) (by decide) (by unfold Loop; decide +kernel) (by decide +kernel)
  · exact tail (a:=12) (B:= -15) (n:=134250495) (l:=79) (e:=1) k hi hj hij
      (by decide) (by decide) (by unfold Loop; decide +kernel) (by decide +kernel)

end Departure

/-! ## When just one ternary digit is nonzero -/

namespace Axis13

theorem nonzero {p L : ℕ} {a t : ℤ} (hp : p%3=1)
    (hL : L%2=0) (hl : L%3=2)
    (h₀ : (p:ℤ) ∣ a^2+a+1)
    (h₃ : Int.ModEq p (a^3) 1)
    (ht : Int.ModEq p (t^L) 1) :
    (a+t).gcd p = 1 := by
  let d := (a+t).gcd p
  have hd : (d:ℤ) ∣ p := Int.gcd_dvd_right _ _
  have he : Int.ModEq d (-a) t := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add, add_comm]
    exact Int.gcd_dvd_left _ _
  have hp := (he.pow L).trans (ht.of_dvd hd)
  rw [Even.neg_pow (Nat.even_iff.mpr hL)] at hp
  have hp' := (h₃.of_dvd hd).pow (L/3+1)
  rw [← pow_mul, show 3*(L/3+1)=L+1 by omega, pow_succ, one_pow] at hp'
  have ha : Int.ModEq d a 1 := by
    have h := (hp.mul_right a).symm.trans hp'
    rwa [one_mul] at h
  have h1 : Int.ModEq d (a^2+a+1) 3 := by
    have h := ((ha.pow 2).add ha).add_right 1
    rwa [show (1:ℤ)^2+1+1=3 by decide] at h
  have h2 := h1.dvd_iff.mp (dvd_trans hd h₀)
  have h3 : (d:ℤ) ∣ 1 := by
    rw [show (1:ℤ) = p-3*(↑(p/3):ℤ) by omega]
    exact dvd_sub hd (dvd_mul_of_dvd_left h2 _)
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h3)

def Z (d s : ℕ) : ℤ := 2^(d*3^(s+2))

abbrev Match (p L l r : ℕ) (a b D z w : ℤ) :=
    p%3 = 1 ∧ L%2 = 0 ∧ L%3 = 2 ∧ l%2 = 0 ∧
    D.gcd p = 1 ∧ Int.ModEq p a (D*z) ∧ Int.ModEq p b (D*w) ∧
    (p:ℤ) ∣ z^2+z+1 ∧ Int.ModEq p (z^3) 1 ∧
    (2:ZMod p)^(l*9*L)=1 ∧
    ((z=w ∧ (2:ZMod p)^(l*9) = 2^(r*9)) ∨
    (Int.ModEq p (z*w) 1 ∧ (2:ZMod p)^(l*9+r*9)=1))

theorem matched {p L l r : ℕ} {a b D z w : ℤ}
    (cert : Match p L l r a b D z w) (s : ℕ) :
    jacobiSym (a+D*Z l s) p * jacobiSym (b+D*Z r s) p = 1 := by
  obtain ⟨hp,hL,hl,hl2,hD,ha,hb,h₀,h₃,hpow,way⟩ := cert
  have ht : Int.ModEq p ((Z l s)^L) 1 := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
    unfold Z
    push_cast
    rw [← pow_mul,show l*3^(s+2)*L=l*9*L*3^s by rw [pow_add];ring,pow_mul,hpow,one_pow]
  have h1 : jacobiSym (z+Z l s) p = jacobiSym (w+Z r s) p := by
    rcases way with ⟨rfl,h⟩|⟨hzw,h⟩
    · apply jacobiSym.mod_left'
      apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
      unfold Z
      push_cast
      rw [show l*3^(s+2)=l*9*3^s by rw [pow_add];ring,
          show r*3^(s+2)=r*9*3^s by rw [pow_add];ring,pow_mul,pow_mul _ (r*9),h]
    · apply inverse_eq h₃ hzw
      · apply (ZMod.intCast_eq_intCast_iff' _ _ p).mp
        unfold Z
        push_cast
        rw [← pow_add,show l*3^(s+2)+r*3^(s+2)=(l*9+r*9)*3^s by rw [pow_add];ring,
          pow_mul,h,one_pow]
      · obtain ⟨u,hu⟩ := Nat.even_iff.mpr hl2
        exact ⟨2^(u*3^(s+2)),by rw [Z,hu,add_mul,pow_add]⟩
  have h2 (d : ℕ) (c u : ℤ) (hc : Int.ModEq p c (D*u)) :
      jacobiSym (c+D*Z d s) p = jacobiSym D p * jacobiSym (u+Z d s) p := by
    rw [← jacobiSym.mul_left,mul_add]
    exact jacobiSym.mod_left' (hc.add_right _).eq
  rw [h2 _ _ _ ha,h2 _ _ _ hb,← h1,mul_mul_mul_comm,← sq,← sq,
    jacobiSym.sq_one hD,jacobiSym.sq_one (nonzero hp hL hl h₀ h₃ ht),one_mul]

open Third13 (h0)

def base : ℕ := 71 * 103 * H / 9

def Both : Prop :=
  ∀ k i j : ℕ, 2 ≤ k → i<3 → j<3 → (i=0 ∨ j=0) → (i≠0 ∨ j≠0) →
    Excluded 13 (base*3^k*3) (13+↑(base*3^k)*i) (-16+↑(base*3^k)*j)

theorem extra {x b c : ℕ} (hs : x^2=1+2^13+2^b+2^c)
    (hb : b%5040=13) (hc : c%5040=5024) :
    (b:ℤ) ≡ 13 [ZMOD 103] ∧ (c:ℤ) ≡ -16 [ZMOD 103] := by
  -- The initial lift already includes the factor 103.
  obtain ⟨u,v,hu,hv⟩ := Third13.lifts x b c hs hb hc
  unfold Third13.D at hu hv
  unfold Int.ModEq
  omega

private theorem enlarged (k : ℕ) :
    base*3^(k+2) = 103*(h0*3^k) := by
  rw [pow_add,show base*(3^k*3^2) = base*3^2*3^k by ring,
    show base*3^2=103*h0 by rfl,mul_assoc]

private theorem extend {z t : ℤ} {k : ℕ}
    (hx : z ≡ t [ZMOD 103]) (hz : z ≡ t [ZMOD ↑(h0*3^k)]) :
    z ≡ t [ZMOD ↑(base*3^(k+2))] := by
  have hc : Nat.Coprime 103 (h0*3^k) :=
    Nat.Coprime.mul_right (by decide) ((by decide : Nat.Coprime 103 3).pow_right _)
  have hc' : IsCoprime (103:ℤ) (↑(h0*3^k):ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr hc
  rw [enlarged,Nat.cast_mul,Nat.cast_ofNat,Int.modEq_iff_dvd]
  exact hc'.mul_dvd hx.dvd hz.dvd

private theorem pick {z t : ℤ} {k : ℕ}
    (hx : z ≡ t [ZMOD 103]) (hz : z ≡ t [ZMOD ↑(h0*3^k)]) :
    ∃ i : ℕ, i < 3 ∧ z ≡ t + ↑(base*3^(k+2))*i [ZMOD ↑(base*3^(k+2)*3)] ∧
      (z ≡ t [ZMOD ↑(h0*3^k*3)] → i=0) := by
  by_cases h : z ≡ t [ZMOD ↑(h0*3^k*3)]
  · rw [mul_assoc,← pow_succ] at h
    have hi := extend hx h
    rw [show k+1+2=k+2+1 by omega,pow_succ,← mul_assoc] at hi
    exact ⟨0,by decide,by simpa only [Nat.cast_zero,mul_zero,add_zero] using hi,fun _ => rfl⟩
  obtain ⟨i,hi,he⟩ := lift_digit (by decide : 0<3) (extend hx hz)
  exact ⟨i,hi,he,fun he' => (h he').elim⟩

theorem follow (axis : Both) {x b c k : ℕ}
    (hs : x^2=1+2^13+2^b+2^c) (hb0 : b%5040=13) (hc0 : c%5040=5024)
    (hb : (b:ℤ) ≡ 13 [ZMOD ↑(h0*3^k)])
    (hc : (c:ℤ) ≡ -16 [ZMOD ↑(h0*3^k)])
    (hor : (b:ℤ) ≡ 13 [ZMOD ↑(h0*3^k*3)] ∨ (c:ℤ) ≡ -16 [ZMOD ↑(h0*3^k*3)]) :
    (b:ℤ) ≡ 13 [ZMOD ↑(h0*3^k*3)] ∧ (c:ℤ) ≡ -16 [ZMOD ↑(h0*3^k*3)] := by
  obtain ⟨hb₁,hc₁⟩ := extra hs hb0 hc0
  obtain ⟨i,hi,hb₂,hi₀⟩ := pick hb₁ hb
  obtain ⟨j,hj,hc₂,hj₀⟩ := pick hc₁ hc
  have hz : i=0 ∨ j=0 := hor.imp hi₀ hj₀
  by_cases h : i≠0 ∨ j≠0
  · have hp : 0 < base := by decide
    exact (non_exclusion (by positivity) hs hb₂ hc₂
      (axis (k+2) i j (by omega) hi hj hz h)).elim
  have hd : (↑(h0*3^k*3):ℤ) ∣ ↑(base*3^(k+2)*3) := by
    apply Int.natCast_dvd_natCast.mpr
    rw [enlarged,mul_assoc 103]
    exact dvd_mul_left _ _
  simp only [show i=0 by omega,show j=0 by omega,Nat.cast_zero,mul_zero,add_zero] at hb₂ hc₂
  exact ⟨hb₂.of_dvd hd,hc₂.of_dvd hd⟩

end Axis13

/-! ## Pairs of characters with opposite signs -/

namespace PairCore
open Axis13
structure Test where
  d : ℕ
  a : ℤ
  z : ℤ
  g : ℤ
  u : ℤ
  v : ℕ

abbrev Good (a base : ℕ) (B C : ℤ) (i j n e w : ℕ) (D : ℤ) (t : Test) :=
  let h := base/(t.d*2)
  0<base ∧ -16≤B ∧ -16≤C ∧ base=t.d*2*h ∧ 32≤t.d ∧ 2 ∣ t.d ∧ t.d*3^(w+2) ≡ t.d*9 [MOD e] ∧
    numerator a i j h 0 B C = t.g*t.a ∧
    numerator a i j h 1 B C = t.g*(t.a+D) ∧
    4*t.g.natAbs ∣ 2^32*9 ∧ t.a = 2^t.v*t.u ∧ t.v ≤ 30 ∧
    -(2^32) < t.a ∧ 0 < D ∧ t.u % 2 = 1 ∧ D.gcd t.a = 1 ∧
    n % 8 = 1 ∧ (n : ℤ) = t.a^2 + t.a*D + D^2

def residue (t : Test) (D : ℤ) (m e s : ℕ) :=
    ((t.a + D * (↑(2^((t.d*3^(s+2))%e)%m):ℤ)) % m).toNat

private lemma symbol {a base : ℕ} {B C : ℤ} {i j n e w m s : ℕ} {D : ℤ} {t : Test}
    (hm : m%2=1) (he : (2:ZMod m)^e=1) (hg : Good a base B C i j n e w D t)
    {f : Bool} (hc : checkSign 140 (residue t D m e (s%w)) m f = true) :
    jacobiSym (t.a+D*Z t.d s) m = if f then 1 else -1 := by
  have per : Function.Periodic (fun r : ℕ => (t.d*3^(r+2))%e) w := by
    intro r
    dsimp only
    rw [show r+w+2=w+2+r by omega,pow_add 3 (w+2),← mul_assoc,
      show r+2=2+r by omega,pow_add 3 2,← mul_assoc]
    exact hg.2.2.2.2.2.2.1.mul_right _
  have h := per.nat_mul (s/w) (s%w)
  dsimp only [Nat.cast_id] at h
  rw [mul_comm (s/w), Nat.mod_add_div] at h
  apply Eq.trans _ (sign_ok hm hc)
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ m).mp
  unfold residue Z
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),ZMod.intCast_mod]
  push_cast
  rw [pow_eq_pow_mod (t.d*3^(s+2)) he,h]

private theorem exclude {a base : ℕ} {B C : ℤ} {i j n e w s : ℕ} {D : ℤ} {t : Test}
    (hg : Good a base B C i j n e w D t)
    (hj : jacobiSym (t.a+D*Z t.d s) n = -1) :
    Excluded a (base*3^(s+2)*3) (B+↑(base*3^(s+2))*i) (C+↑(base*3^(s+2))*j) := by
  obtain ⟨hp,hB,hC,hm,hd,he,_,h0,h1,hg,ha,hv,hs,hD,hu,hc,hn,hN⟩ := hg
  have prep : Prepared a i j (base/(t.d*2)) n B C t.a D := by
    refine ⟨t.g,t.u,t.v,h0,h1,hg,ha,hv,hs,hD,hu,hc,by omega,hN,?_⟩
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),ZMod.χ₈_nat_eq_if_mod_eight]
    simp [hn,show n%4=1 by omega,show n%2=1 by omega]
  have hr : 32≤t.d*3^(s+2) := hd.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hr' : 6 ∣ t.d*3^(s+2) := Nat.mul_dvd_mul he (dvd_pow_self 3 (by omega))
  have hp' : base*3^(s+2) = t.d*3^(s+2)*2*(base/(t.d*2)) := by
    calc
      _ = (t.d*2*(base/(t.d*2)))*3^(s+2) := congrArg (· * 3^(s+2)) hm
      _ = _ := by ring
  apply ternary_transfer hp' (by positivity) hB hC
  exact (linear_reduction prep hr hr').trans hj

abbrev Verified (a base : ℕ) (B C : ℤ) (i j m p e w L : ℕ) (D : ℤ) (ts : List (Test × Test)) :=
  m%2=1 ∧ (2:ZMod m)^e=1 ∧ 0<w ∧
  (∀ t ∈ ts, Good a base B C i j (m*p) e w D t.1 ∧ Good a base B C i j (m*p) e w D t.2 ∧
    Match p L t.1.d t.2.d t.1.a t.2.a D t.1.z t.2.z) ∧
  ∀ s ∈ List.range w, ∃ t ∈ ts, ∃ f ∈ [true,false],
    checkSign 140 (residue t.1 D m e s) m f = true ∧
    checkSign 140 (residue t.2 D m e s) m (!f) = true

theorem from_verified {a base : ℕ} {B C : ℤ} {i j m p e w L : ℕ} {D : ℤ} {ts : List (Test × Test)}
    (hv : Verified a base B C i j m p e w L D ts) (s : ℕ) :
    Excluded a (base*3^(s+2)*3) (B+↑(base*3^(s+2))*i) (C+↑(base*3^(s+2))*j) := by
  obtain ⟨hm,he,hw,good,covers⟩ := hv
  obtain ⟨⟨l,r⟩,ht,f,_,hl,hr⟩ := covers (s%w) (List.mem_range.mpr (Nat.mod_lt _ hw))
  obtain ⟨gl,gr,h⟩ := good _ ht
  have : NeZero p := ⟨by have := h.1; omega⟩
  have : NeZero m := ⟨by omega⟩
  have neg : jacobiSym (l.a+D*Z l.d s) (m*p) * jacobiSym (r.a+D*Z r.d s) (m*p) = -1 := by
    rw [jacobiSym.mul_right,jacobiSym.mul_right,mul_mul_mul_comm,matched h s,
      symbol hm he gl hl,symbol hm he gr hr]
    cases f <;> decide
  rcases jacobiSym.trichotomy (l.a+D*Z l.d s) (m*p) with hz|hz|hz
  · rw [hz,zero_mul] at neg
    contradiction
  · rw [hz,one_mul] at neg
    exact exclude gr neg
  · exact exclude gl hz
end PairCore

namespace PairMore
open Departure PairCore

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096

def lower : ℕ := H / 9

private def pairs12_11 : List (Test × Test) := [
  (⟨16320590, 67125247, 67125247, 4, 67125247, 0⟩, ⟨9005076257870, 67125247, 67125247, 4, 67125247, 0⟩),
  (⟨254624030, 67125247, 67125247, 4, 67125247, 0⟩, ⟨11199997666, -67125248, 1057025, -4, -4097, 14⟩),
  (⟨42303446, 67125247, 67125247, 4, 67125247, 0⟩, ⟨349123670, 67125247, 67125247, 4, 67125247, 0⟩)]

private theorem valid12_11 : Verified 12 lower (-15) (-15) 1 1 66084609 68182273 6636 78 15151616 1 pairs12_11 := by
  unfold Verified Good Axis13.Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

private def pairs12_22 : List (Test × Test) := [
  (⟨16320590, -67125248, 1057025, -4, -4097, 14⟩, ⟨9005076257870, -67125248, 1057025, -4, -4097, 14⟩),
  (⟨254624030, -67125248, 1057025, -4, -4097, 14⟩, ⟨11199997666, 67125247, 67125247, 4, 67125247, 0⟩),
  (⟨42303446, -67125248, 1057025, -4, -4097, 14⟩, ⟨349123670, -67125248, 1057025, -4, -4097, 14⟩)]

private theorem valid12_22 : Verified 12 lower (-15) (-15) 2 2 66084609 68182273 6636 78 15151616 1 pairs12_22 := by
  unfold Verified Good Axis13.Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

theorem all12 {i j : ℕ} (k : ℕ) (hi : i<3) (hj : j<3) (hne : i≠0 ∨ j≠0)
    (hh : i=j) :
    let M := (period 12 (-15) (-15)).toNat * 3^k
    Excluded 12 (M*3) (-15+(M:ℤ)*i) (-15+(M:ℤ)*j) := by
  dsimp only
  have he : (period 12 (-15) (-15)).toNat * 3^k = lower*3^(k+2) := by
    rw [pow_add,show (period 12 (-15) (-15)).toNat=lower*9 by rfl]
    ring
  rw [he]
  rcases (show (i=1 ∧ j=1) ∨ (i=2 ∧ j=2) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact from_verified valid12_11 k
  · exact from_verified valid12_22 k

private def pairs8_01 : List (Test × Test) := [
  (⟨1624196, 526336, 526336, 32, 257, 11⟩, ⟨520083542, 526336, 526336, 32, 257, 11⟩)]

private theorem valid8_01 : Verified 8 lower (-11) (-11) 0 1 687 403246159 76 18 19202198 1 pairs8_01 := by
  unfold Verified Good Axis13.Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

private def pairs8_10 : List (Test × Test) := pairs8_01

private theorem valid8_10 : Verified 8 lower (-11) (-11) 1 0 687 403246159 76 18 19202198 1 pairs8_10 := by
  unfold Verified Good Axis13.Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

private def pairs8_02 : List (Test × Test) := [
  (⟨1624196, -526337, 402719822, -32, -526337, 0⟩, ⟨520083542, -526337, 402719822, -32, -526337, 0⟩)]

private theorem valid8_02 : Verified 8 lower (-11) (-11) 0 2 687 403246159 76 18 19202198 1 pairs8_02 := by
  unfold Verified Good Axis13.Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

private def pairs8_20 : List (Test × Test) := pairs8_02

private theorem valid8_20 : Verified 8 lower (-11) (-11) 2 0 687 403246159 76 18 19202198 1 pairs8_20 := by
  unfold Verified Good Axis13.Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

theorem all8 {i j : ℕ} (k : ℕ) (hi : i<3) (hj : j<3) (hne : i≠0 ∨ j≠0)
    (hh : i=0 ∨ j=0) :
    let M := (period 8 (-11) (-11)).toNat * 3^k
    Excluded 8 (M*3) (-11+(M:ℤ)*i) (-11+(M:ℤ)*j) := by
  dsimp only
  have he : (period 8 (-11) (-11)).toNat * 3^k = lower*3^(k+2) := by
    rw [pow_add,show (period 8 (-11) (-11)).toNat=lower*9 by rfl]
    ring
  rw [he]
  rcases (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=2) ∨ (i=2 ∧ j=0) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact from_verified valid8_01 k
  · exact from_verified valid8_10 k
  · exact from_verified valid8_02 k
  · exact from_verified valid8_20 k

end PairMore

namespace Axis13
open PairCore

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 4096

private def row01 : List (Test × Test) := [
  (⟨14911521645020, -1073807360, 103934571029, -1, -16385, 16⟩, ⟨427225460, -1073807360, 103934571029, -1, -16385, 16⟩),
  (⟨283318911255380, -1073807360, 103934571029, -1, -16385, 16⟩, ⟨8117283740, -1073807360, 103934571029, -1, -16385, 16⟩)]

private theorem valid01 : Verified 13 base 13 (-16) 0 1 10980669 105008378389 43452 16 3889174340 1 row01 := by
  unfold Verified Good Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

private def row02 : List (Test × Test) := [
  (⟨14911521645020, 1073807359, 1073807359, 1, 1073807359, 0⟩, ⟨427225460, 1073807359, 1073807359, 1, 1073807359, 0⟩),
  (⟨283318911255380, 1073807359, 1073807359, 1, 1073807359, 0⟩, ⟨8117283740, 1073807359, 1073807359, 1, 1073807359, 0⟩)]

private theorem valid02 : Verified 13 base 13 (-16) 0 2 10980669 105008378389 43452 16 3889174340 1 row02 := by
  unfold Verified Good Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

private def row10 : List (Test × Test) := [
  (⟨50041906180, 65537, 90257306764, 1, 65537, 0⟩, ⟨40675730, -536936449, 70006955348, -1, -536936449, 0⟩),
  (⟨12360350826460, 65537, 90257306764, 1, 65537, 0⟩, ⟨10046905310, -536936449, 70006955348, -1, -536936449, 0⟩),
  (⟨236367939650612, -536936449, 70006955348, -1, -536936449, 0⟩, ⟨192127743082, 65537, 90257306764, 1, 65537, 0⟩),
  (⟨1271064416972, -536936449, 70006955348, -1, -536936449, 0⟩, ⟨1033163542, 65537, 90257306764, 1, 65537, 0⟩)]

private theorem valid10 : Verified 13 base 13 (-16) 1 0 1798689 160264262113 19788 48 3338838794 536870912 row10 := by
  unfold Verified Good Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

private def row20 : List (Test × Test) := [
  (⟨50041906180, -536936449, 70006955348, -1, -536936449, 0⟩, ⟨40675730, 65537, 90257306764, 1, 65537, 0⟩),
  (⟨12360350826460, -536936449, 70006955348, -1, -536936449, 0⟩, ⟨10046905310, 65537, 90257306764, 1, 65537, 0⟩),
  (⟨236367939650612, 65537, 90257306764, 1, 65537, 0⟩, ⟨192127743082, -536936449, 70006955348, -1, -536936449, 0⟩),
  (⟨1271064416972, 65537, 90257306764, 1, 65537, 0⟩, ⟨1033163542, -536936449, 70006955348, -1, -536936449, 0⟩)]

private theorem valid20 : Verified 13 base 13 (-16) 2 0 1798689 160264262113 19788 48 3338838794 536870912 row20 := by
  unfold Verified Good Match Int.ModEq Nat.ModEq
  simp only [PowerCheck.is_one,PowerCheck.same]
  decide +kernel

theorem both : Both := by
  intro k i j hk hi hj hz hn
  obtain ⟨s,rfl⟩ : ∃ s, k=s+2 := ⟨k-2,by omega⟩
  rcases (show (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact from_verified valid01 s
  · exact from_verified valid02 s
  · exact from_verified valid10 s
  · exact from_verified valid20 s

end Axis13

/-! ## Short cycles at (12, −15, −15) -/

namespace ShortCycles

theorem sum_coprime {a t : ℤ}
    (h₀ : 112086642229 ∣ a^2+a+1)
    (h₃ : Int.ModEq 112086642229 (a^3) 1)
    (ht : Int.ModEq 112086642229 (t^37362214076) 1) :
    (a+t).gcd 112086642229 = 1 := by
  let d := (a+t).gcd 112086642229
  have hd : (d:ℤ) ∣ 112086642229 := Int.gcd_dvd_right _ _
  have he : Int.ModEq d (-a) t := by
    rw [Int.modEq_iff_dvd, sub_neg_eq_add, add_comm]
    exact Int.gcd_dvd_left _ _
  have hp := (he.pow 37362214076).trans (ht.of_dvd hd)
  rw [Even.neg_pow (⟨18681107038,rfl⟩ : Even 37362214076)] at hp
  have hp' := (h₃.of_dvd hd).pow 12454071359
  rw [← pow_mul, show 3*12454071359=37362214076+1 by decide, pow_succ, one_pow] at hp'
  have ha : Int.ModEq d a 1 := by
    have h := (hp.mul_right a).symm.trans hp'
    rwa [one_mul] at h
  have h1 : Int.ModEq d (a^2+a+1) 3 := by
    have h := ((ha.pow 2).add ha).add_right 1
    rwa [show (1:ℤ)^2+1+1=3 by decide] at h
  have h2 := h1.dvd_iff.mp (dvd_trans hd h₀)
  have h3 : (d:ℤ) ∣ 1 := by
    have h := dvd_sub hd (dvd_mul_of_dvd_right h2 37362214076)
    exact h
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h3)

theorem big (a b t u : ℤ) (ha : a^2+a+1 = 18023195810496513)
    (hb : a+b = -1) (h : Int.ModEq 112086642229 (t*u) 1)
    (ht : Int.ModEq 112086642229 (t^37362214076) 1)
    (hs : IsSquare t) :
    jacobiSym (a+t) 112086642229 * jacobiSym (b+u) 112086642229 = 1 := by
  have h₀ : 112086642229 ∣ a^2+a+1 := by rw [ha]; decide
  have h₃ : Int.ModEq 112086642229 (a^3) 1 := by
    rw [Int.modEq_iff_dvd, show 1-a^3=(1-a)*(a^2+a+1) by ring]
    exact dvd_mul_of_dvd_right h₀ _
  have h₁ : Int.ModEq 112086642229 (a*b) 1 := by
    rw [Int.modEq_iff_dvd, show 1-a*b=a^2+a+1 by linear_combination -a*hb]
    exact h₀
  have he : Int.ModEq 112086642229 (a*t*(b+u)) (a+t) := by
    rw [show a*t*(b+u)=a*(t*u)+(a*b)*t by ring]
    simpa only [mul_one,one_mul] using (h.mul_left a).add (h₁.mul_right t)
  have ja : jacobiSym a 112086642229 = 1 := by
    have hj := jacobiSym.mod_left' (b:=112086642229) h₃.eq
    rw [jacobiSym.pow_left,jacobiSym.one_left] at hj
    rcases jacobiSym.trichotomy a 112086642229 with hz|hz|hz
    · rw [hz] at hj
      norm_num at hj
    · exact hz
    · rw [hz] at hj
      norm_num at hj
  have jt : jacobiSym t 112086642229 = 1 := by
    have hj := jacobiSym.mod_left' (b:=112086642229) h.eq
    rw [jacobiSym.mul_left,jacobiSym.one_left] at hj
    have hn : 0 ≤ jacobiSym t 112086642229 := by
      obtain ⟨s,hs⟩ := hs
      rw [hs,jacobiSym.mul_left]
      exact mul_self_nonneg _
    rcases jacobiSym.trichotomy t 112086642229 with hz|hz|hz
    · rw [hz,zero_mul] at hj
      contradiction
    · exact hz
    · omega
  have hj := jacobiSym.mod_left' (b:=112086642229) he.eq
  rw [jacobiSym.mul_left,jacobiSym.mul_left,ja,jt,one_mul,one_mul] at hj
  rw [hj,← sq]
  exact jacobiSym.sq_one (sum_coprime h₀ h₃ ht)

set_option maxHeartbeats 30000000
set_option maxRecDepth 10000

set_option maxRecDepth 12000 in
def mult (k : ℕ) : ℕ := if k % 2 = 0 then 1 else 2

set_option maxRecDepth 12000 in
private theorem short_period (c : ℕ) :
    Function.Periodic (fun j : ℕ => (c * mult (j+2) * 3^(j+2)) % 180) 4 := by
  intro j
  dsimp only
  have hm : mult (j+4+2) = mult (j+2) := by
    unfold mult
    rw [show (j+4+2)%2 = (j+2)%2 by omega]
  rw [hm, show j+4+2 = j+(4+2) by omega, pow_add 3 j, pow_add 3 j 2]
  exact ((by decide : (3:ℕ)^(4+2) ≡ 3^2 [MOD 180]).mul_left (3^j)).mul_left _

set_option maxRecDepth 12000 in
private theorem reduce (a : ℤ) (c j : ℕ) :
    jacobiSym (a + (2:ℤ)^(c * mult (j+2) * 3^(j+2))) 160797 =
    jacobiSym (a + (2:ℤ)^((c * mult (j%4+2) * 3^(j%4+2)) % 180)) 160797 := by
  have h := (short_period c).nat_mul (j/4) (j%4)
  dsimp only [Nat.cast_id] at h
  rw [mul_comm (j/4), Nat.mod_add_div] at h
  have h₂ : (2:ZMod 160797)^180 = 1 := by
    have he := (ZMod.natCast_eq_natCast_iff' (2^180) 1 160797).mpr (by decide +kernel)
    push_cast at he
    exact he
  apply jacobiSym.mod_left'
  apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
  push_cast
  rw [pow_eq_pow_mod (c * mult (j+2) * 3^(j+2)) h₂, h]

set_option maxRecDepth 12000 in
theorem small (a b : ℤ) (k : ℕ) (hk : 2 ≤ k)
    (hab : (a=134250496 ∧ b= -134250497) ∨ (a= -134250497 ∧ b=134250496)) :
    jacobiSym (a+(2:ℤ)^(112058928542*mult k*3^k)) 160797 *
    jacobiSym (b+(2:ℤ)^(27713686*mult k*3^k)) 160797 = -1 := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
  rw [reduce a, reduce b]
  have hj := Nat.mod_lt j (by decide : 0 < 4)
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    interval_cases (j%4) <;> norm_num [mult]

def base : ℕ := 1489144286568998753974280
def l : ℕ := 112058928542
def r : ℕ := 27713686
def A : ℤ := 134250496
def B : ℤ := -134250497
def N : ℕ := 18023195810496513
lemma power : (2:ℤ)^112086642228 ≡ 1 [ZMOD 112086642229] := by
  apply (ZMod.intCast_eq_intCast_iff' _ _ 112086642229).mp
  rw [Int.cast_pow, Int.cast_ofNat, Int.cast_one]
  reduce_mod_char

lemma powers (m k : ℕ) (hk : 2 ≤ k) :
    let t := (2:ℤ)^(l*m*3^k)
    let u := (2:ℤ)^(r*m*3^k)
    t*u ≡ 1 [ZMOD 112086642229] ∧ t^37362214076 ≡ 1 [ZMOD 112086642229] ∧ IsSquare t := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← pow_add,← add_mul,← add_mul,show l+r=112086642228 by rfl,
      mul_assoc, pow_mul]
    simpa only [one_pow] using power.pow (m*3^k)
  · obtain ⟨s,rfl⟩ : ∃ s, k=s+1 := ⟨k-1,by omega⟩
    rw [← pow_mul,pow_succ,show l*m*(3^s*3)*37362214076=112086642228*(l*m*3^s) by ring,
      pow_mul]
    simpa only [one_pow] using power.pow (l*m*3^s)
  · refine ⟨(2:ℤ)^(56029464271*m*3^k),?_⟩
    rw [← pow_add]
    congr 1
    unfold l
    ring

lemma sign (h : ℕ) (j : ℕ) (a : ℤ)
    (hcase : (h*j%3=1 ∧ a=A) ∨ (h*j%3=2 ∧ a=B)) :
    Prepared 12 0 j h N (-15) (-15) a 1 := by
  rcases hcase with ⟨hh,rfl⟩|⟨hh,rfl⟩
  · refine ⟨2,4097,15,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [numerator,hh,Nat.mul_zero]
    all_goals try decide
    all_goals (rw [jacobiSym.at_two (by decide : Odd N),ZMod.χ₈_nat_eq_if_mod_eight]; decide)
  · refine ⟨-2,-134250497,0,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals try simp only [numerator,hh,Nat.mul_zero]
    all_goals try decide
    all_goals (rw [pow_zero]; decide)

lemma data_pair (m j : ℕ) (hm : m=1 ∨ m=2) (hj : j=1 ∨ j=2) :
    ∃ h g : ℕ, ∃ a b : ℤ, base = l*m*2*h ∧ base = r*m*2*g ∧
      ((a=A ∧ b=B) ∨ (a=B ∧ b=A)) ∧
      Prepared 12 0 j h N (-15) (-15) a 1 ∧ Prepared 12 0 j g N (-15) (-15) b 1 := by
  rcases hm with rfl|rfl <;> rcases hj with rfl|rfl
  · exact ⟨6644469592670,26866586540833990,B,A,rfl,rfl,by decide,sign _ _ _ (by decide),sign _ _ _ (by decide)⟩
  · exact ⟨6644469592670,26866586540833990,A,B,rfl,rfl,by decide,sign _ _ _ (by decide),sign _ _ _ (by decide)⟩
  · exact ⟨3322234796335,13433293270416995,A,B,rfl,rfl,by decide,sign _ _ _ (by decide),sign _ _ _ (by decide)⟩
  · exact ⟨3322234796335,13433293270416995,B,A,rfl,rfl,by decide,sign _ _ _ (by decide),sign _ _ _ (by decide)⟩

lemma opposite (a b : ℤ) (k : ℕ) (hk : 2 ≤ k)
    (hab : (a=A ∧ b=B) ∨ (a=B ∧ b=A)) :
    jacobiSym (a+(2:ℤ)^(l*mult k*3^k)) N *
    jacobiSym (b+(2:ℤ)^(r*mult k*3^k)) N = -1 := by
  obtain ⟨hu,ht,hs⟩ := powers (mult k) k hk
  have h₁ : a^2+a+1 = 18023195810496513 := by
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h₂ : a+b = -1 := by
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hbig := big a b _ _ h₁ h₂ hu ht hs
  have hsmall := small a b k hk hab
  change jacobiSym (a+(2:ℤ)^(l*mult k*3^k)) 160797 *
    jacobiSym (b+(2:ℤ)^(r*mult k*3^k)) 160797 = -1 at hsmall
  rw [show N = 160797*112086642229 by rfl,jacobiSym.mul_right,
    jacobiSym.mul_right,mul_mul_mul_comm,hsmall,hbig,mul_one]

lemma use_test {d m h k j : ℕ} {a : ℤ} (hk : 2 ≤ k)
    (hd : d=l ∨ d=r) (hm : m=1 ∨ m=2) (he : base = d*m*2*h)
    (prep : Prepared 12 0 j h N (-15) (-15) a 1)
    (hneg : jacobiSym (a+(2:ℤ)^(d*m*3^k)) N = -1) :
    Excluded 12 (base*3^k*3) (-15) (-15+↑(base*3^k)*j) := by
  have hd' : 32 ≤ d*m ∧ 2 ∣ d*m := by
    rcases hd with rfl|rfl <;> rcases hm with rfl|rfl <;> decide
  have h₁ : 32 ≤ d*m*3^k := hd'.1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h₂ : 6 ∣ d*m*3^k := Nat.mul_dvd_mul hd'.2 (dvd_pow_self 3 (by omega))
  have h₃ : base*3^k = d*m*3^k*2*h := by rw [he]; ring
  have h₄ : 0 < base*3^k := Nat.mul_pos (by decide) (by positivity)
  have main := linear_reduction prep h₁ h₂
  rw [one_mul,hneg] at main
  simpa only [Nat.cast_zero,mul_zero,add_zero] using
    ternary_transfer h₃ h₄ (by decide) (by decide) main

theorem axis (k j : ℕ) (hk : 2 ≤ k) (hj : j=1 ∨ j=2) :
    Excluded 12 (base*3^k*3) (-15) (-15+↑(base*3^k)*j) := by
  have hm : mult k=1 ∨ mult k=2 := by unfold mult; split <;> simp
  obtain ⟨h,g,a,b,hl,hr,hab,ha,hb⟩ := data_pair _ _ hm hj
  have neg := opposite a b k hk hab
  rcases jacobiSym.trichotomy (a+(2:ℤ)^(l*mult k*3^k)) N with hz|hz|hz
  · rw [hz,zero_mul] at neg
    contradiction
  · rw [hz,one_mul] at neg
    exact use_test hk (.inr rfl) hm hr hb neg
  · exact use_test hk (.inl rfl) hm hl ha hz

private def primes107 : List ℕ :=
  [643,857,1499,2141,3853,6421,9631,10273,12841,17977,21401,30817,32957]

private def primes109 : List ℕ :=
  [1091,2617,3271,5233,5669,9157,9811,17659,18313,26161,31393,39241,41203,52321]

open Lifting.PrimeSieve (Valid period_test)

private def rhs (u i j : ℕ) := 4097*65536 + 2*(u^i + u^j)
private abbrev run := PrimeSieve.check rhs (fun _ i => i+1)

private theorem valid107 : Valid 107 primes107 :=
  period_test (by norm_num [primes107]) (by decide +kernel)

private theorem valid109 : Valid 109 primes109 :=
  period_test (by norm_num [primes109]) (by decide +kernel)

private def tested107 : PLift (run 107 primes107 = true) := ⟨by decide +kernel⟩
private def tested109 : PLift (run 109 primes109 = true) := ⟨by decide +kernel⟩

private theorem ordered {x a b q : ℕ} {ps : List ℕ} (hq : 0 < q)
    (hv : Valid q ps) (hr : run q ps) (hs : x^2 = rhs (2^5040) a b)
    (ho : b%q ≤ a%q) : q ∣ a ∧ q ∣ b := by
  refine PrimeSieve.lift hq hv hr hs (Nat.lt_succ_of_le ho) ?_
  intro p pow
  exact (((pow a).add (pow b)).mul_left 2).add_left _

private theorem lift {x a b q : ℕ} {ps : List ℕ} (hq : 0 < q) (hv : Valid q ps)
    (hr : run q ps) (hs : x^2 = rhs (2^5040) a b) : q ∣ a ∧ q ∣ b := by
  rcases le_total (b%q) (a%q) with h|h
  · exact ordered hq hv hr hs h
  · have hs' : x^2 = rhs (2^5040) b a := by rw [hs,rhs,rhs,add_comm (_^b)]
    exact (ordered hq hv hr hs' h).symm

theorem extra (x b c : ℕ) (hb : b % 5040 = 5025) (hc : c % 5040 = 5025)
    (hs : x^2=1+2^12+2^b+2^c) : 107*109 ∣ b+15 ∧ 107*109 ∣ c+15 := by
  let B := b/5040+1
  let C := c/5040+1
  have eb : b+15 = 5040*B := by unfold B; omega
  have ec : c+15 = 5040*C := by unfold C; omega
  have he : (256*x)^2 = rhs (2^5040) B C := by
    rw [mul_pow,hs,rhs,← pow_mul,← pow_mul,← eb,← ec,pow_add,pow_add]
    ring
  obtain ⟨hb₁,hc₁⟩ := lift (by decide) valid107 tested107.down he
  obtain ⟨hb₂,hc₂⟩ := lift (by decide) valid109 tested109.down he
  have hcop : Nat.Coprime 107 109 := by decide
  rw [eb,ec]
  exact ⟨dvd_mul_of_dvd_right (hcop.mul_dvd_of_dvd_of_dvd hb₁ hb₂) _,
    dvd_mul_of_dvd_right (hcop.mul_dvd_of_dvd_of_dvd hc₁ hc₂) _⟩

theorem extend (k z : ℕ) (hx : 107*109 ∣ z+15) (hz : (z:ℤ) ≡ -15 [ZMOD ↑(H*3^k)]) :
    (z:ℤ) ≡ -15 [ZMOD ↑(base*3^(k+2))] := by
  have hc : Nat.Coprime (107*109) (H*3^k) :=
    Nat.Coprime.mul_right (by decide) ((by decide : Nat.Coprime (107*109) 3).pow_right _)
  have hd : H*3^k ∣ z+15 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_add,Nat.cast_ofNat]
    simpa only [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hz.symm
  have h := Int.natCast_dvd_natCast.mpr (hc.mul_dvd_of_dvd_of_dvd hx hd)
  symm
  rw [Int.modEq_iff_dvd,sub_neg_eq_add,
    show base*3^(k+2) = 107*109*(H*3^k) by
      rw [pow_add,show base*(3^k*3^2) = base*3^2*3^k by ring,
        show base*3^2=107*109*H by rfl,mul_assoc]]
  push_cast at h ⊢
  exact h

theorem follows {x b c k : ℕ}
    (hs : x^2=1+2^12+2^b+2^c)
    (hb0 : b%5040=5025) (hc0 : c%5040=5025)
    (hb : (b:ℤ) ≡ -15 [ZMOD ↑(H*3^k*3)])
    (hc : (c:ℤ) ≡ -15 [ZMOD ↑(H*3^k)]) :
    (c:ℤ) ≡ -15 [ZMOD ↑(H*3^k*3)] := by
  obtain ⟨h₁,h₂⟩ := extra _ _ _ hb0 hc0 hs
  rw [mul_assoc,← pow_succ] at hb
  have hi := extend (k+1) _ h₁ hb
  rw [show k+1+2=k+2+1 by omega,pow_succ,← mul_assoc] at hi
  obtain ⟨j,hj,hd⟩ := lift_digit (by decide : 0<3) (extend k _ h₂ hc)
  by_cases hj0 : j=0
  · simp only [hj0,Nat.cast_zero,mul_zero,add_zero] at hd
    apply hd.of_dvd
    apply Int.natCast_dvd_natCast.mpr
    have h : base*3^(k+2)*3 = H*3^k*3*(107*109) := by
      rw [pow_add,show base*(3^k*3^2) = base*3^2*3^k by ring,
        show base*3^2=H*(107*109) by rfl]
      ring
    rw [h]
    exact dvd_mul_right _ _
  have hp : 0 < base := by decide
  exact (non_exclusion (by positivity) hs hi hd (axis _ j (by omega) (by omega))).elim

end ShortCycles

/-! ## The first four ternary digits -/

namespace Departure

private def candidates : ℕ → List ℕ
  | 0 => [271,379,541,757,811]
  | 1 => [163,1297,1621,1783,2269,3079,3889]
  | 2 => [487,1459,2917,4861,8263,12637,17011]
  | _ => [32077,36451,58321,80191,81649,87481]

set_option maxHeartbeats 4000000 in
private theorem ternary_primes (k : ℕ) (hk : k < 4) :
    ∀ p ∈ candidates k, p.Prime ∧ 2 < p := by
  interval_cases k <;> norm_num [candidates]

private def residue (a m p : ℕ) (B C : ℤ) : ℕ :=
  (1 + 2^a + 2^(rep B m % (p-1)) + 2^(rep C m % (p-1))) % p

private abbrev Test (a m p : ℕ) (B C : ℤ) : Prop :=
  2^(m%(p-1))%p=1 ∧ 1 < (residue a m p B C)^(p/2)%p

private theorem test_implies {a m p : ℕ} {B C : ℤ} (hp : p.Prime) (hl : 2<p)
    (h : Test a m p B C) : Excluded a m B C := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h₂ : (2:ZMod p) ≠ 0 := by
    have hh : ((2:ℕ):ZMod p) ≠ ((0:ℕ):ZMod p) := by
      rw [ne_eq,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hl,Nat.zero_mod]
      decide
    simpa using hh
  have per (e : ℕ) : (2:ZMod p)^e = 2^(e%(p-1)) :=
    pow_eq_pow_mod e (ZMod.pow_card_sub_one_eq_one h₂)
  refine ⟨p,?_,?_⟩
  · have hm := congrArg (fun n : ℕ => (n:ZMod p)) h.1
    rw [ZMod.natCast_mod,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hm
    exact (per m).trans hm
  · apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    push_cast
    have hs : ((residue a m p B C):ZMod p) =
        1 + 2^a + 2^(rep B m) + 2^(rep C m) := by
      rw [residue,ZMod.natCast_mod,per (rep B m),per (rep C m)]
      push_cast
      rfl
    rw [← hs]
    intro hsq
    apply not_le.mpr h.2
    have hz : ((residue a m p B C : ℕ):ZMod p)^(p/2) = 0 ∨
        ((residue a m p B C : ℕ):ZMod p)^(p/2) = 1 := by
      by_cases he : ((residue a m p B C : ℕ):ZMod p)=0
      · exact .inl (by rw [he,zero_pow (by omega : p/2 ≠ 0)])
      · exact .inr ((ZMod.euler_criterion p he).mp hsq)
    rw [← Nat.cast_pow] at hz
    rcases hz with hz|hz
    · have he := congrArg ZMod.val hz
      rw [ZMod.val_natCast,ZMod.val_zero] at he
      exact he.trans_le (by decide)
    · have he := congrArg ZMod.val hz
      rw [ZMod.val_natCast,ZMod.val_one] at he
      exact he.le

private abbrev TernaryChecks (a : ℕ) (B C : ℤ) : Prop :=
  ∀ k ∈ List.range 4, ∀ i ∈ List.range 3, ∀ j ∈ List.range 3,
    i=0 ∧ j=0 ∨
    let m := (period a B C).toNat * 3^k
    ∃ q ∈ candidates k, Test a (m*3) q (B+m*i) (C+m*j)

private def triples : List (ℕ × ℤ × ℤ) :=
  [(8,13,13), (8,-11,-11), (9,9,-12), (12,21,21), (12,-15,-15),
   (13,13,8), (13,13,-16), (15,15,9)]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 10000 in
private theorem complete_ternary_small :
    ∀ t ∈ triples, TernaryChecks t.1 t.2.1 t.2.2 := by decide +kernel

theorem first_four_ternary {a : ℕ} {B C : ℤ} (ht : Center a B C)
    (hn : ¬ ((a=9 ∧ B=15 ∧ C=15) ∨ (a=13 ∧ B=23 ∧ C=23) ∨ (a=15 ∧ B=27 ∧ C=27)))
    (k : ℕ) (hk : k<4) : RejectStep a ((period a B C).toNat * 3^k) 3 B C := by
  have hm : (a,B,C) ∈ triples := by
    rcases ht with
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ <;> simp [triples] at hn ⊢
  intro i j hi hj hne
  have h := complete_ternary_small (a,B,C) hm k (List.mem_range.mpr hk)
    i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  rcases h with hz | ⟨q,hm,hq⟩
  · omega
  · exact test_implies (ternary_primes k hk q hm).1 (ternary_primes k hk q hm).2 hq

def BinaryCenter (a : ℕ) (B C : ℤ) : Prop :=
  (a=9 ∧ B=15 ∧ C=15) ∨ (a=13 ∧ B=23 ∧ C=23) ∨ (a=15 ∧ B=27 ∧ C=27)

lemma period_pos (a : ℕ) (B C : ℤ) : 0 < period a B C := by
  unfold period H
  split <;> decide

end Departure

/-! ## Combining the binary and ternary tests -/

namespace ReducedCycles
open Departure

private lemma eq_center {a : ℕ} {B : ℤ} (ht : Center a B B) (hn : ¬BinaryCenter a B B)
    (h21 : ¬(a=12 ∧ B=21 ∧ B=21)) :
    (a=8 ∧ B=13) ∨ (a=8 ∧ B= -11) ∨ (a=12 ∧ B= -15) := by
  unfold Center at ht
  unfold BinaryCenter at hn
  rcases ht with h|h|h|h|h|h|h|h|h|h|h <;> omega

set_option maxHeartbeats 2000000 in
theorem regular (input : TernaryTests) {a : ℕ} {B C : ℤ}
    (ht : Center a B C) (hn : ¬BinaryCenter a B C)
    (hnine : ¬(a=9 ∧ B=9 ∧ C= -12)) (h21 : ¬(a=12 ∧ B=21 ∧ C=21))
    (h15 : ¬(a=15 ∧ B=15 ∧ C=9)) :
    ∀ k i j : ℕ, i < 3 → j < 3 → (i≠0 ∨ j≠0) →
    ¬(a=12 ∧ B= -15 ∧ C= -15 ∧ (i=0 ∨ j=0)) →
    ¬(a=13 ∧ B=13 ∧ C= -16 ∧ (i=0 ∨ j=0)) →
    ¬(a=13 ∧ B=13 ∧ C= -16 ∧ i=j) →
    let m := (period a B C).toNat*3^k
    Excluded a (m*3) (B+m*i) (C+m*j) := by
  intro k i j hi hj hij hother h13 hd
  dsimp only
  by_cases hk : k < 4
  · exact first_four_ternary ht hn k hk i j hi hj hij
  by_cases hcon : B=C ∧ i+j=3
  · obtain ⟨rfl,hs⟩ := hcon
    exact constant_kernel (eq_center ht hn h21) k i j (by omega) hi hj hs
  by_cases h12 : a=12 ∧ B= -15 ∧ C= -15
  · obtain ⟨rfl,rfl,rfl⟩ := h12
    exact PairMore.all12 k hi hj hij (by omega)
  by_cases h8 : a=8 ∧ B= -11 ∧ C= -11 ∧ (i=0 ∨ j=0)
  · obtain ⟨rfl,rfl,rfl,hz⟩ := h8
    exact PairMore.all8 k hi hj hij hz

  apply input a B C i j k (Nat.le_of_not_gt hk) hi hj hij
  rcases ht with h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    exact .inl ⟨rfl,rfl,fun e => hcon ⟨rfl,e⟩,.inl rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := h
    have nz := not_or.mp (fun hz => h8 ⟨rfl,rfl,rfl,hz⟩)
    exact .inl ⟨rfl,rfl,fun e => hcon ⟨rfl,e⟩,.inr ⟨rfl,nz⟩⟩
  · exact (hnine h).elim
  · exact (hn (.inl h)).elim
  · exact (h21 h).elim
  · exact (h12 h).elim
  · exact .inr ⟨h.1,h.2.1,.inl h.2.2⟩
  · have nz := not_or.mp (fun hz => h13 ⟨h.1,h.2.1,h.2.2,hz⟩)
    exact .inr ⟨h.1,h.2.1,.inr ⟨h.2.2,nz.1,nz.2,fun e => hd ⟨h.1,h.2.1,h.2.2,e⟩⟩⟩
  · exact (hn (.inr (.inl h))).elim
  · exact (h15 h).elim
  · exact (hn (.inr (.inr h))).elim

set_option maxHeartbeats 2000000 in
theorem at_center (extra : BinaryTests) (input : TernaryTests) {x a b c : ℕ} {B C : ℤ}
    (hsq : x^2=1+2^a+2^b+2^c) (ht : Center a B C) (hbase : Base a b c)
    (hb : (b:ℤ) ≡ B [ZMOD period a B C]) (hc : (c:ℤ) ≡ C [ZMOD period a B C]) :
    (b:ℤ)=B ∧ (c:ℤ)=C := by
  obtain ⟨fifteen,extra⟩ := extra
  by_cases h15 : a=15 ∧ B=15 ∧ C=9
  · obtain ⟨rfl,rfl,rfl⟩ := h15
    have h := fifteen x b c hb hc hsq
    omega
  by_cases hnine : a=9 ∧ B=9 ∧ C= -12
  · obtain ⟨rfl,rfl,rfl⟩ := hnine
    have hb₂ := hb.of_dvd (by decide : 2520 ∣ period 9 9 (-12))
    unfold Base at hbase
    unfold Int.ModEq at hb₂
    exact (extra.1 x b c (by omega) (by omega) hsq).elim

  by_cases h21 : a=12 ∧ B=21 ∧ C=21
  · obtain ⟨rfl,rfl,rfl⟩ := h21
    have hb₂ := hb.of_dvd (by decide : 2520 ∣ period 12 21 21)
    unfold Base at hbase
    unfold Int.ModEq at hb₂
    have h := extra.2.1 x b c (by omega) (by omega) hsq
    omega
  by_cases hn : BinaryCenter a B C
  · have hd : ((27720:ℕ) : ℤ) ∣ period a B C := by
      unfold period H; split <;> decide
    exact rigid (by decide) (by decide) hsq (hb.of_dvd hd) (hc.of_dvd hd) (extra.2.2 a B C hn)
  let m := (period a B C).toNat
  have hp := period_pos a B C
  have hm : 0 < m := by unfold m; omega
  have all (k : ℕ) :
      (b:ℤ) ≡ B [ZMOD ↑(m*3^k)] ∧ (c:ℤ) ≡ C [ZMOD ↑(m*3^k)] := by
    induction k with
    | zero => simpa [m,Int.toNat_of_nonneg hp.le] using And.intro hb hc
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      obtain ⟨i,hi,hb'⟩ := lift_digit (by decide : 0<3) ih.1
      obtain ⟨j,hj,hc'⟩ := lift_digit (by decide : 0<3) ih.2
      by_cases hij : i≠0 ∨ j≠0
      · by_cases hax : a=12 ∧ B= -15 ∧ C= -15 ∧ (i=0 ∨ j=0)
        · obtain ⟨rfl,rfl,rfl,hz⟩ := hax
          have hb₂ := hb.of_dvd (by decide : 2520 ∣ period 12 (-15) (-15))
          have hc₂ := hc.of_dvd (by decide : 2520 ∣ period 12 (-15) (-15))
          unfold Base at hbase
          unfold Int.ModEq at hb₂ hc₂
          have hx : b%5040=5025 ∧ c%5040=5025 := by omega
          rcases hz with rfl|rfl
          · simp only [Nat.cast_zero,mul_zero,add_zero] at hb'
            exact ⟨hb',ShortCycles.follows (k:=k) hsq hx.1 hx.2 hb' ih.2⟩
          · simp only [Nat.cast_zero,mul_zero,add_zero] at hc'
            rw [add_right_comm (1+2^12)] at hsq
            exact ⟨ShortCycles.follows (k:=k) hsq hx.2 hx.1 hc' ih.1,hc'⟩
        · by_cases h13 : a=13 ∧ B=13 ∧ C= -16 ∧ (i=0 ∨ j=0)
          · obtain ⟨rfl,rfl,rfl,hz⟩ := h13
            have hc₂ := hc.of_dvd (by decide : 2520 ∣ period 13 13 (-16))
            unfold Base at hbase
            unfold Int.ModEq at hc₂
            have hx : b%5040=13 ∧ c%5040=5024 := by omega
            apply Axis13.follow Axis13.both (k:=k) hsq hx.1 hx.2 ih.1 ih.2
            rcases hz with rfl|rfl
            · left
              simp only [Nat.cast_zero,mul_zero,add_zero] at hb'
              exact hb'
            · right
              simp only [Nat.cast_zero,mul_zero,add_zero] at hc'
              exact hc'
          · by_cases hd : a=13 ∧ B=13 ∧ C= -16 ∧ i=j
            · obtain ⟨rfl,rfl,rfl,rfl⟩ := hd
              by_cases hk : k < 4
              · exact (non_exclusion (by positivity) hsq hb' hc'
                  (first_four_ternary ht hn k hk i i hi hi hij)).elim
              have hc₂ := hc.of_dvd (by decide : 2520 ∣ period 13 13 (-16))
              unfold Base at hbase
              unfold Int.ModEq at hc₂
              have hx : b%5040=13 ∧ c%5040=5024 := by omega
              exact (Third13.diagonal x b c k hsq hx.1 hx.2 i (by omega) (by omega) hb' hc').elim
            · exact (non_exclusion (by positivity) hsq hb' hc'
                (regular input ht hn hnine h21 h15 k i j hi hj hij hax h13 hd)).elim
      · have hi0 : i=0 := by omega
        have hj0 : j=0 := by omega
        simpa [hi0,hj0] using And.intro hb' hc'
  exact ⟨limit_eq hm (by decide : 1<3) (fun k => (all k).1),
    limit_eq hm (by decide : 1<3) (fun k => (all k).2)⟩

theorem no_base (extra : BinaryTests) (input : TernaryTests) {x a b c : ℕ} (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hsq : x^2=1+2^a+2^b+2^c) (hb : Base a b c) : False := by
  obtain ⟨B,C,hrep,ht,hb2,hc⟩ := centered hb hsq
  have := at_center extra input hsq ht hb hb2 hc
  omega

theorem finish (extra : BinaryTests) (input : TernaryTests) {x a b c : ℕ} (hab : a<b) (hbc : b<c) (hc : c%2=1)
    (ha : a=8 ∨ a=9 ∨ a=12 ∨ a=13 ∨ a=15)
    (hsq : x^2=1+2^a+2^b+2^c) (hf : Families a b c) : False := by
  rcases bases x a b c hab hbc hc ha hsq hf with h|h
  · exact no_base extra input hab.ne (lt_trans hab hbc).ne hbc.ne hsq h
  · rw [add_right_comm (1+2^a)] at hsq
    exact no_base extra input (lt_trans hab hbc).ne hab.ne hbc.ne' hsq h

end ReducedCycles

theorem result : Reduction.SmallExponentReduction := by
  intro tests extra x a b c ha hab hbc hl hc hs h8 h10 h11 hf
  have h14 : a ≠ 14 := by
    intro he
    unfold Families Family at hf
    have hmod : b%4 = c%4 := by omega
    have hn := cancellation x b c a hbc hmod (by rw [hs]; ring)
    omega
  by_contra! hg
  exact ReducedCycles.finish extra tests hab hbc hc (by omega) hs hf

end BBM.Squares.SmallExponents
