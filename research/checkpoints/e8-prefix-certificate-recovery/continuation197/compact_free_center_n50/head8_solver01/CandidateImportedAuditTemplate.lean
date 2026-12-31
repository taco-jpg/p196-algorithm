import Candidate
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactArbitraryCycle Root197FreeCenterN50Head8
set_option autoImplicit false
set_option Elab.async false
example : compactCycleCheck 0 3 cycleRows=true := witness
example :
    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧
    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧
    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := core_data
example : (compactRun 0 firstCore 25).1.head?=some 8 := head25_eight
example (q : Nat) (hq : 240≤q) :
    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧
      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧
      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =
        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) :=
  Root197FreeCenterN50Head8.seed q hq
#print axioms Root197FreeCenterN50Head8.witness
#print axioms Root197FreeCenterN50Head8.core_data
#print axioms Root197FreeCenterN50Head8.head25_eight
#print axioms Root197FreeCenterN50Head8.seed
