import P196.CarrySwitchOriginalSuppliedStockStep

namespace N152CarrySeparation.CarrySwitchOriginalSuppliedStockStep.ImportedPublicTypes

open PaperThreeRun
open Agent107.FoldedTransducer (inputCenter)
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchOriginalContactRank (candidateRank)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example :
  (∀ (c : Candidate),
       markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2 =
         successor (markedPattern c.1.1 c.2) c.1.2.head?) :=
  @N152CarrySeparation.CarrySwitchOriginalSuppliedStockStep.profileSuccessor_markedPattern

example :
  (∀ (q : Nat → Nat) (L threshold : Nat)
       (ha : FoldedDecimal.Admissible L q)
       (c : Candidate)
       (hRanks : candidateRank (profileSuccessor c)=candidateRank c) (n : Nat)
       (hReal : Realizes q L threshold c 3 n),
       centerWord (rows q L (n+1)) (fullWidth q L (n+1)) =
           (profileSuccessor c).1.2 ∧
       Fits 1 (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
         (actualRuns q L (n+1)) ∧
       ∀ i : Nat,
         Int.ofNat ((stockLengths
           (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
           (actualRuns q L (n+1))).getD i 0) =
         Int.ofNat ((stockLengths (markedPattern c.1.1 c.2)
           (actualRuns q L n)).getD i 0) +
         signedStockShift (markedPattern c.1.1 c.2) c.1.2.head? i) :=
  @N152CarrySeparation.CarrySwitchOriginalSuppliedStockStep.supplied_rank_preserving_stock_step

#print axioms N152CarrySeparation.CarrySwitchOriginalSuppliedStockStep.profileSuccessor_markedPattern
#print axioms N152CarrySeparation.CarrySwitchOriginalSuppliedStockStep.supplied_rank_preserving_stock_step

end N152CarrySeparation.CarrySwitchOriginalSuppliedStockStep.ImportedPublicTypes
