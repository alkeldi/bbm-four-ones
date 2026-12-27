import BBM.Cubes.SecondDigit.OrbitTypes

/-! Evaluate a block of the cubing orbit and check its final residue. -/

namespace BBM.Cubes.SecondDigit

def stepPow (x p n z : ℕ) := (z^64 * x^(n%64)) % p

def smallPow (x p n : ℕ) :=
  let x := x%p
  stepPow x p n <| stepPow x p (n/64) <| stepPow x p (n/4096) <| (x^(n/262144))%p

def Factor.code (f : Factor) (u : ℕ) : ℕ :=
  let z := smallPow (f.a*u+f.b) f.p ((f.p-1)/3)
  if z == 1%f.p then 0 else if z == f.r%f.p then 1 else if z == f.r^2%f.p then 2 else 3

def Test.ok (t : Test) (s : ℕ) : Bool :=
  let u := s^t.d
  (t.fs.all fun f => f.code u < 3) &&
  ((t.K + (t.fs.map fun f => f.mult * f.code u).sum)%3 != 0)

def run (m : ℕ) (ts : List Test) (target : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == target
  | n+1, x => ts.any (fun t => t.ok x) && run m ts target n (x^3%m)

def divides (m : ℕ) (ts : List Test) : Bool :=
  ts.all fun t => t.fs.all fun f => m%f.p == 0

end BBM.Cubes.SecondDigit
