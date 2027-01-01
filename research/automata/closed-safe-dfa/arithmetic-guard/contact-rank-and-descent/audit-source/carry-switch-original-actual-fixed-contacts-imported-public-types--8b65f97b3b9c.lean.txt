import P196.CarrySwitchOriginalActualFixedContacts

namespace N152CarrySeparation.CarrySwitchOriginalActualFixedContacts.ImportedPublicTypes

open PaperThreeRun
open Agent107.FoldedTransducer (inputCenter)
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchOriginalFirstReserveLoss
open N152CarrySeparation.CarrySwitchOriginalFirstContact
open N152CarrySeparation.CarrySwitchPositiveStockCycle
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open N152CarrySeparation.CarrySwitchOriginalActualMixedContacts
open N152CarrySeparation.CarrySwitchOriginalFixedContacts (FixedContactCore)
open N152CarrySeparation.CarrySwitchOriginalContactRank (candidateRank periodic_phase_rank)

noncomputable section

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 : Nat) (hNegative : cycleStockShift c p i0<0) :
    ∃ g r i : Nat, ∃ v : Int,
      g<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p g ∧
      r<p ∧ i<rank (markedPattern c.1.1 c.2) ∧
      i≠g ∧ cycleStockShift c p i<0 ∧
      (v=1 ∨ v=2) ∧
      ∀ H T : Nat, ∃ n t : Nat, T≤n ∧
        FixedContactCore q L threshold c p i0 g r i v n t ∧
        (H : Int)≤actualStock q L c n t g := by
  exact N152CarrySeparation.CarrySwitchOriginalActualFixedContacts.actual_cofinal_fixed_contacts
    q L threshold ha c hc p hp hReturn i0 hNegative

#print axioms N152CarrySeparation.CarrySwitchOriginalActualFixedContacts.actual_cofinal_fixed_contacts

end
end N152CarrySeparation.CarrySwitchOriginalActualFixedContacts.ImportedPublicTypes
