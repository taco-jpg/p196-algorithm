import P196.Periodic.Rec0.UniversalPump.Iteration

/-! Exact finite two-inlet shield data for the existing rec0 phase tables.
The recurrence is the published Agent1P8Ref80Lift two-inlet prefix calculation,
extended to 160 steps. Only the cut lengths are new data; the coefficient rows
use the existing imported cap and tile words. Every edge is kernel-checked in
Trace160. No centre return is asserted by these finite guard data. -/
namespace P8SharpShield
open Agent120.Neutral LatticeBand P8UniversalPump

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

private def cutLengths : Array Nat := #[
  199,199,198,198,197,197,196,196,195,195,194,194,193,193,192,191,189,189,188,188,187,186,184,184,183,183,182,181,179,179,178,178,177,176,174,174,173,173,172,171,169,169,168,168,167,166,164,164,163,163,162,161,159,159,158,158,157,156,154,154,153,153,152,151,149,149,148,148,147,146,144,144,143,143,142,141,139,139,138,138,137,136,134,134,133,133,132,131,129,129,128,128,127,126,124,124,123,123,122,121,119,119,118,118,117,116,114,114,113,113,112,111,109,109,108,108,107,106,104,104,103,103,102,101,99,99,98,98,97,96,94,94,93,93,92,91,89,89,88,88,87,86,84,84,83,83,82,81,79,79,78,78,77,76,74,74,73,73,72,71,69
]

def row (n : Fin 161) : List Nat :=
  (cap (phaseIter 0 n.val) ++ rp (tile (phaseIter 0 n.val)) 8).take
    (cutLengths.getD n.val 0)

theorem row_initial : row 0 = cap 0 ++ rp (tile 0) 8 := by
  decide +kernel

theorem row_initial_length : (row 0).length = 199 := by decide +kernel

theorem row_final_length : (row 160).length = 69 := by decide +kernel

end P8SharpShield
