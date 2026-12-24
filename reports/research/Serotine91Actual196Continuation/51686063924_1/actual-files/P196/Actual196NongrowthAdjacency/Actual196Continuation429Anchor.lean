import P196.Actual196NongrowthAdjacency.Actual196Continuation429To2000
import P196.Actual196NongrowthAdjacency.OuterElevenActualZeroControls

/- The existing accepted eight-row equality supplies row 429 by list projection.
This adapter does not evaluate any previous orbit row. -/

namespace P196.Actual196NongrowthAdjacency.Actual196Continuation429Anchor

open Lychrel196
open P196.Actual196NongrowthAdjacency.Actual196Continuation429To2000

/-- Finite actual-orbit consequence of the accepted anchor and the saved
1571-transition certificate. No claim is made outside 430 ≤ t ≤ 2000. -/
theorem actual196_no_1715_neighbors_430_to_2000
    (t : Nat) (ht0 : 430 ≤ t) (ht1 : t ≤ 2000) :
    ¬ (pairedDigit (orbit 196 t) 0 = 1 ∧ pairedDigit (orbit 196 t) 1 = 7 ∧
      pairedDigit (orbit 196 t) 2 = 15 ∧
      (pairedDigit (orbit 196 t) 3 = 10 ∨ pairedDigit (orbit 196 t) 3 = 11 ∨
       pairedDigit (orbit 196 t) 3 = 14)) := by
  have h := congrArg (fun rows : List Nat => rows[7]!)
    OuterElevenActualZeroControls.actual196_second_zero_at_422.1
  change orbit 196 429 = 89245963601372041747856135693294619293235757891515622088801406153251208201472942160486820697456469702859505134917510280215136159310888132651409984752239302540328752166875605028201637943298 at h
  exact anchored_actual196_no_1715_neighbors h t ht0 ht1

#print axioms actual196_no_1715_neighbors_430_to_2000

end P196.Actual196NongrowthAdjacency.Actual196Continuation429Anchor
