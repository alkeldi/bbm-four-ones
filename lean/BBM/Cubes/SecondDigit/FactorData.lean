import BBM.Cubes.SecondDigit.OrbitTypes
import BBM.Cubes.Reciprocity.Products

/-! Prime factors, evaluation maps and their verification for each second-digit test. -/

namespace BBM.Cubes.SecondDigit

open Reciprocity.Eisenstein

def primeList : List ℕ := [37, 631, 5059, 5869, 77383, 156007, 3099403, 5763691, 5899627, 6193963, 6395203]

def Factor.gen (f : Factor) : E :=
  match f.p, f.r with
  | 37, 10 => ⟨7, 3⟩
  | 37, 26 => ⟨4, -3⟩
  | 631, 43 => ⟨-14, 15⟩
  | 631, 587 => ⟨-29, -15⟩
  | 5059, 1912 => ⟨37, -45⟩
  | 5059, 3146 => ⟨82, 45⟩
  | 5869, 777 => ⟨-83, -15⟩
  | 5869, 5091 => ⟨-68, 15⟩
  | 77383, 2472 => ⟨313, 219⟩
  | 77383, 74910 => ⟨94, -219⟩
  | 156007, 15302 => ⟨367, -51⟩
  | 156007, 140704 => ⟨418, 51⟩
  | 3099403, 571304 => ⟨1123, -906⟩
  | 3099403, 2528098 => ⟨2029, 906⟩
  | 5763691, 1914117 => ⟨1891, -810⟩
  | 5763691, 3849573 => ⟨2701, 810⟩
  | 5899627, 2202077 => ⟨2797, 1578⟩
  | 5899627, 3697549 => ⟨1219, -1578⟩
  | 6193963, 43178 => ⟨1291, -1578⟩
  | 6193963, 6150784 => ⟨2869, 1578⟩
  | 6395203, 2142496 => ⟨2773, 594⟩
  | 6395203, 4252706 => ⟨2179, -594⟩
  | _, _ => 0

def Factor.reduce (f : Factor) (X : E) : ℤ := (X.re + X.im * f.r) % f.p

def Factor.valid (f : Factor) (A B : E) : Bool := decide (
  f.p ∈ primeList ∧
  (f.r^2 + f.r + 1)%f.p = 0 ∧ f.r%f.p ≠ 1%f.p ∧
  f.gen.re%3 = 1 ∧ f.gen.im%3 = 0 ∧ f.gen.norm = (f.p:ℤ) ∧
  f.reduce f.gen = 0 ∧ f.reduce A = (f.a:ℤ) ∧ f.reduce B = (f.b:ℤ))

def denProd (fs : List Factor) : E := (fs.map fun f => f.gen^f.mult).prod

def Test.valid (t : Test) (A B R₀ : E) : Bool :=
  (t.fs.all fun f => f.valid A B) &&
  decide (R₀ = denProd t.fs ∨ (R₀ = 64 * denProd t.fs ∧ t.d ≠ 0 ∧
    (B.re%2 ≠ 0 ∨ B.im%2 ≠ 0)))

end BBM.Cubes.SecondDigit
