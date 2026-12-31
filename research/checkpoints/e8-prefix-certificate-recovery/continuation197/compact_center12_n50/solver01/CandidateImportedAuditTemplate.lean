import Candidate
open Agent120.Neutral LatticeBand P8UniversalPump Rec0Rotation
open Rec0Rotation.CompactArbitraryCycle Root197Center12N50
set_option autoImplicit false
set_option Elab.async false
example : compactCycleCheck 0 3 cycleRows=true := witness
example :
    firstCore.length=50 ∧ firstCore.reverse=firstCore ∧
    secondCore.length=50 ∧ secondCore.reverse=secondCore ∧
    thirdCore.length=50 ∧ thirdCore.reverse=thirdCore := core_data
example : firstCore≠secondCore ∧ firstCore≠thirdCore ∧ secondCore≠thirdCore :=
  three_cores_distinct
example : (compactRun 0 firstCore 25).1.head?=some 6 := head25_six
example : ∀ t : Fin 241, actualCenter t.val=expectedCenter t.val :=
  complete_center_trace
example (q : Nat) (hq : 240≤q) :
    0 < val 10 (template 0 q (replaceCore 0 periodicDonor firstCore)) ∧
      Lychrel 10 (val 10 (template 0 q (replaceCore 0 periodicDonor firstCore))) ∧
      wordIter 240 (template 0 q (replaceCore 0 periodicDonor firstCore)) =
        template 0 (q+3) (replaceCore 0 periodicDonor firstCore) :=
  Root197Center12N50.seed q hq
#print axioms Root197Center12N50.witness
#print axioms Root197Center12N50.core_data
#print axioms Root197Center12N50.three_cores_distinct
#print axioms Root197Center12N50.head25_six
#print axioms Root197Center12N50.complete_center_trace
#print axioms Root197Center12N50.seed
