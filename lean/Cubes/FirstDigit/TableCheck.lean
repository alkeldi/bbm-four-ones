import Cubes.FirstDigit.Evaluation
import Cubes.FirstDigit.Table

/-! Check the first-digit table of cubic characters and recover its mathematical specification. -/

namespace BBM.Direct.Stage
open BBM.Transfer.Eisen

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem table_checks :
    ∀ t ∈ triples, checked t.1 t.2.1 t.2.2 = true := by decide +kernel

theorem table_ok : Table (fun x y => jac x y) := by
  intro t ht
  exact checked_ok (table_checks t ht)

end BBM.Direct.Stage
