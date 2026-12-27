import BBM.Squares.Approximation.FinalRow
import BBM.Squares.Approximation.Gaps
import BBM.Squares.Approximation.MiddleExponent

/-!
# Simultaneous approximation and the upper bound

The estimates on the middle exponent and on gaps in the binomial series
rule out a solution with a ≥ 16 and c ≥ 28 · 10²³ when c is odd.
The last argument combines a divisibility bound with a strict size bound.
-/

namespace BBM.Squares

open Reduction (Large Expansion)

open Approximation Pade

theorem Approximation.result : Reduction.AnalyticExclusion := by
  intro x a b c ha hab hbc hu hc hs
  have he : Expansion x a b c := ⟨by omega,hab,hbc,hs⟩
  have h : Large x a b c := ⟨he, by omega⟩
  have hg := cubic (Sparse.gap extraction) h
  have hm := Pade.Bounds.strong Pade.Bounds.proved_mass he hc hu
  obtain ⟨hb,hr,hh⟩ := parameter_range hu hg hm
  have := at_most15 series_input size_input Divisors.last_divisor hab hbc hs hb (by omega) hh
  omega

end BBM.Squares
