/-
Deduplicated CAP-M1 inventory for Doubled. Both lists are recomputed
from all routings inside Lean.
-/
import Msverify.K3.Q2.Selectors.Carriers
import Msverify.K3.Q2.Selectors.Doubled

namespace Msverify.K3.Q2.Selectors.Doubled

def inventory : Sample.Inventory Arc where
  vectors :=
   [![3,0,0,0,1,2,0,0,0,1,2,0,0,1,0],
    ![3,0,0,0,1,2,0,0,1,0,2,0,0,1,1],
    ![3,0,0,0,2,1,0,1,0,1,2,0,0,1,0],
    ![3,0,0,0,1,2,0,1,0,0,2,0,1,1,0],
    ![3,0,0,0,2,1,0,1,1,0,2,0,0,1,1],
    ![3,0,0,0,1,2,0,1,0,0,2,1,0,1,1],
    ![3,0,0,0,1,1,1,1,0,0,2,0,0,2,1],
    ![3,0,0,0,1,2,0,1,0,0,3,0,0,2,1]]
  labelled :=
   [[3,0,0,0,1,2,0,0,1,0,2,0,0,1,1],
    [3,0,0,0,2,1,0,1,0,1,2,0,0,1,0],
    [3,0,0,0,1,2,0,1,0,0,2,0,1,1,0],
    [3,0,0,0,2,1,0,1,1,0,2,0,0,1,1],
    [3,0,0,0,1,2,0,1,0,0,2,1,0,1,1],
    [3,0,0,0,1,1,1,1,0,0,2,0,0,2,1],
    [3,0,0,0,1,2,0,1,0,0,3,0,0,2,1]]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16000 in
theorem exact_inventory : sample.Complete inventory := by
  constructor <;> decide +kernel

theorem carrier_count : Nat.card {N // Cap sound.X N} = 8 :=
  (exact_inventory.cardinality sound).trans (by decide +kernel)

end Msverify.K3.Q2.Selectors.Doubled
