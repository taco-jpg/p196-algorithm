import P196.Periodic.Rec0.UniversalPump.Iteration

/-! Only the final80 edges are new. The initial prefix is old q8/time160
transported to q11 by three exact tile insertions. Coefficients use
imported phase data; only the following cut lengths are new. -/
namespace P8SharpShield240
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

private def cutLengths : Array Nat := #[
  129,129,128,128,127,126,124,124,
  123,123,122,121,119,119,118,118,
  117,116,114,114,113,113,112,111,
  109,109,108,108,107,106,104,104,
  103,103,102,101,99,99,98,98,
  97,96,94,94,93,93,92,91,
  89,89,88,88,87,86,84,84,
  83,83,82,81,79,79,78,78,
  77,76,74,74,73,73,72,71,
  69,69,68,68,67,66,64,64,
  63
]

def row (n : Fin 81) : List Nat :=
  (cap (phaseIter 0 n.val) ++ rp (tile (phaseIter 0 n.val)) 11).take
    (cutLengths.getD n.val 0)

theorem row_initial :
    row 0 = cap 0 ++ rp (tile 0) 4 ++ (tile 0).take 10 := by
  decide +kernel

theorem row_initial_length : (row 0).length = 129 := by
  decide +kernel

theorem row_final_length : (row 80).length = 63 := by
  decide +kernel

end P8SharpShield240
