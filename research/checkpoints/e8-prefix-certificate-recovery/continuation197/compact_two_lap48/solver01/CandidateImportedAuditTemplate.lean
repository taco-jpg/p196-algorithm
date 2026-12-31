import Candidate
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactArbitraryCycle Root197TwoLap48
example : compactCycleCheck 0 2 cycleRows = true := witness
example : (compactRun 0 firstCore 80).1 ≠ firstCore := first_lap_distinct
example (q : Nat) (hq : 160 ≤ q) :
    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧
      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧
      wordIter 160 (template 0 q (replaceCore 0 periodicDonor firstCore)) =
        template 0 (q+2) (replaceCore 0 periodicDonor firstCore) :=
  Root197TwoLap48.seed q hq
#print axioms Root197TwoLap48.witness
#print axioms Root197TwoLap48.first_lap_distinct
#print axioms Root197TwoLap48.seed
