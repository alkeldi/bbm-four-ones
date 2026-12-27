import BBM.Cubes.Reciprocity.Evaluation
import BBM.Cubes.FirstDigit.Table

/-! Check the first-digit table of cubic characters and recover its mathematical specification. -/

namespace BBM.Cubes.FirstDigit

open Reciprocity.Eisenstein

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem table_checks :
    ∀ t ∈ triples, checked t.1 t.2.1 t.2.2 = true := by decide +kernel

theorem table_ok : Table (fun x y => jac x y) := by
  intro t ht
  exact checked_ok (table_checks t ht)

end BBM.Cubes.FirstDigit
