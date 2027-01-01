import P196.CarrySwitchStockLineage

namespace N152CarrySeparation.CarrySwitchStockLineage.ImportedTypes
open PaperThreeRun
open Agent107.FoldedTransducer
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open N152CarrySeparation.CarrySwitchRunControl
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchRunNormalize
open N152CarrySeparation.CarrySwitchOriginalBoundary
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate GreatestActual)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)
noncomputable section

example : List MarkedRun → List Run → List Nat :=
  N152CarrySeparation.CarrySwitchStockLineage.stockLengths

example : List MarkedRun → List Run → List Run → List Int :=
  N152CarrySeparation.CarrySwitchStockLineage.stockDifferences

example (K : Nat) (ps : List MarkedRun) (rs : List Run)
    (h : Fits K ps rs) : (stockLengths ps rs).length=rank ps :=
  N152CarrySeparation.CarrySwitchStockLineage.stock_lengths_length K ps rs h

example (K : Nat)
    (ps : List MarkedRun) (rs ss : List Run)
    (hR : Fits K ps rs) (hS : Fits K ps ss) (i : Nat) : (stockDifferences ps rs ss).getD i 0 =
      Int.ofNat ((stockLengths ps rs).getD i 0) -
        Int.ofNat ((stockLengths ps ss).getD i 0) :=
  N152CarrySeparation.CarrySwitchStockLineage.stock_differences_getD K ps rs ss hR hS i

example (ps : List MarkedRun) (rs ss : List Run)
    (hR : Fits 1 ps rs) (hS : Fits 1 ps ss)
    (hRank : rank (normalizeProfile ps)=rank ps) : stockDifferences (normalizeProfile ps) (normalizeRuns rs) (normalizeRuns ss) =
      stockDifferences ps rs ss :=
  N152CarrySeparation.CarrySwitchStockLineage.normalize_stock_differences ps rs ss hR hS hRank

example (ps : List MarkedRun) (rs ss : List Run) (center : Option Nat)
    (hR : Fits 3 ps rs) (hS : Fits 3 ps ss) : stockDifferences (completeProfileFragments ps center)
      (completeFragments rs center) (completeFragments ss center) =
      stockDifferences ps rs ss :=
  N152CarrySeparation.CarrySwitchStockLineage.complete_fragment_stock_differences ps rs ss center hR hS

example (ps : List MarkedRun) (rs ss : List Run) (center : Option Nat)
    (hR : Fits 3 ps rs) (hS : Fits 3 ps ss)
    (hRank : rank (successor ps center)=rank ps) : stockDifferences (successor ps center)
      (normalizeRuns (completeFragments rs center))
      (normalizeRuns (completeFragments ss center)) =
      stockDifferences ps rs ss :=
  N152CarrySeparation.CarrySwitchStockLineage.successor_stock_differences ps rs ss center hR hS hRank

example (ps : List MarkedRun) : List Run :=
  N152CarrySeparation.CarrySwitchStockLineage.referenceRuns ps

example (ps : List MarkedRun) : Fits 3 ps (referenceRuns ps) :=
  N152CarrySeparation.CarrySwitchStockLineage.reference_runs_fit ps

example (ps : List MarkedRun) (center : Option Nat) (i : Nat) : Int :=
  N152CarrySeparation.CarrySwitchStockLineage.signedStockShift ps center i

example (ps : List MarkedRun) (rs : List Run) (center : Option Nat)
    (hR : Fits 3 ps rs) (hRank : rank (successor ps center)=rank ps) (i : Nat) : Int.ofNat ((stockLengths (successor ps center)
      (normalizeRuns (completeFragments rs center))).getD i 0) =
      Int.ofNat ((stockLengths ps rs).getD i 0)+signedStockShift ps center i :=
  N152CarrySeparation.CarrySwitchStockLineage.successor_stock_affine ps rs center hR hRank i

example (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q) (n : Nat) : actualRuns q L (n+1) =
      normalizeRuns (completeFragments (actualRuns q L n)
        (inputCenter (fullWidth q L n) (rows q L n))) :=
  N152CarrySeparation.CarrySwitchStockLineage.actual_runs_normalized_successor q L ha n

example (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q)
    (n : Nat) (ps : List MarkedRun) (center : Option Nat)
    (hFit : Fits 3 ps (actualRuns q L n))
    (hCenter : inputCenter (fullWidth q L n) (rows q L n)=center)
    (hRank : rank (successor ps center)=rank ps) : centerWord (rows q L (n+1)) (fullWidth q L (n+1)) =
        (successorCenter ps center).toList ∧
    Fits 1 (successor ps center) (actualRuns q L (n+1)) ∧
    ∀ i : Nat,
      Int.ofNat ((stockLengths (successor ps center)
        (actualRuns q L (n+1))).getD i 0) =
      Int.ofNat ((stockLengths ps (actualRuns q L n)).getD i 0) +
        signedStockShift ps center i :=
  N152CarrySeparation.CarrySwitchStockLineage.actual_stock_step_affine q L ha n ps center hFit hCenter hRank

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c) (n : Nat)
    (hReal : Realizes q L threshold c 3 n) : centerWord (rows q L (n+1)) (fullWidth q L (n+1)) =
        (profileSuccessor c).1.2 ∧
    Fits 1 (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
      (actualRuns q L (n+1)) ∧
    ∀ i : Nat,
      Int.ofNat ((stockLengths
        (markedPattern (profileSuccessor c).1.1 (profileSuccessor c).2)
        (actualRuns q L (n+1))).getD i 0) =
      Int.ofNat ((stockLengths (markedPattern c.1.1 c.2)
        (actualRuns q L n)).getD i 0) +
      signedStockShift (markedPattern c.1.1 c.2) c.1.2.head? i :=
  N152CarrySeparation.CarrySwitchStockLineage.greatest_actual_stock_step q L B threshold ha hLow c hc n hReal

example (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ t, threshold≤t →
      (transitionSupport (halfWidth q L t) (low q L t)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (t T H : Nat) : ∃ n, T≤n ∧
      (∀ j, j≤t →
        FoldedDecimal.Admissible (fullWidth q L (n+j)) (rows q L (n+j)) ∧
        Reduced (actualRuns q L (n+j)) ∧
        expand (actualRuns q L (n+j))=
          halfWord (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        Realizes q L threshold (iterate profileSuccessor j c) H (n+j)) ∧
      (∀ j, j<t →
        rows q L (n+(j+1))=
          FoldedDecimal.nextColumns (rows q L (n+j)) (fullWidth q L (n+j)) ∧
        fullWidth q L (n+(j+1))=
          FoldedDecimal.nextWidth (rows q L (n+j)) (fullWidth q L (n+j))) ∧
      (∀ j, j<t → ∀ i : Nat,
        Int.ofNat ((stockLengths
          (markedPattern (iterate profileSuccessor (j+1) c).1.1
            (iterate profileSuccessor (j+1) c).2)
          (actualRuns q L (n+(j+1)))).getD i 0) =
        Int.ofNat ((stockLengths
          (markedPattern (iterate profileSuccessor j c).1.1
            (iterate profileSuccessor j c).2)
          (actualRuns q L (n+j))).getD i 0) +
        signedStockShift
          (markedPattern (iterate profileSuccessor j c).1.1
            (iterate profileSuccessor j c).2)
          (iterate profileSuccessor j c).1.2.head? i) :=
  N152CarrySeparation.CarrySwitchStockLineage.original_common_window_signed_steps q L B threshold ha hLow c hc t T H

#print axioms N152CarrySeparation.CarrySwitchStockLineage.stock_lengths_length
#print axioms N152CarrySeparation.CarrySwitchStockLineage.stock_differences_getD
#print axioms N152CarrySeparation.CarrySwitchStockLineage.normalize_stock_differences
#print axioms N152CarrySeparation.CarrySwitchStockLineage.complete_fragment_stock_differences
#print axioms N152CarrySeparation.CarrySwitchStockLineage.successor_stock_differences
#print axioms N152CarrySeparation.CarrySwitchStockLineage.reference_runs_fit
#print axioms N152CarrySeparation.CarrySwitchStockLineage.successor_stock_affine
#print axioms N152CarrySeparation.CarrySwitchStockLineage.actual_runs_normalized_successor
#print axioms N152CarrySeparation.CarrySwitchStockLineage.actual_stock_step_affine
#print axioms N152CarrySeparation.CarrySwitchStockLineage.greatest_actual_stock_step
#print axioms N152CarrySeparation.CarrySwitchStockLineage.original_common_window_signed_steps

end
end N152CarrySeparation.CarrySwitchStockLineage.ImportedTypes
