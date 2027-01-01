import P196.CarrySwitchOriginalMixedContacts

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
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate GreatestActual)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes realizes_downward)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchOriginalFirstReserveLoss
open N152CarrySeparation.CarrySwitchOriginalFirstContact
open N152CarrySeparation.CarrySwitchPositiveStockCycle
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000


open N152CarrySeparation.CarrySwitchOriginalMixedContacts

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ r, threshold≤r →
      (transitionSupport (halfWidth q L r) (low q L r)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (g : Nat) (hg : g<rank (markedPattern c.1.1 c.2))
    (hPositive : 0<cycleStockShift c p g)
    (H n t : Nat)
    (hInitial : ∀ r, r≤p →
      Realizes q L threshold (iterate profileSuccessor r c) H (n+r))
    (hBefore : ∀ r, r<t →
      Realizes q L threshold (iterate profileSuccessor r c) 3 (n+r))
    (hOne : Realizes q L threshold (iterate profileSuccessor t c) 1 (n+t)) :
    g<(stockLengths
      (markedPattern (iterate profileSuccessor t c).1.1
        (iterate profileSuccessor t c).2)
      (actualRuns q L (n+t))).length ∧
    (H : Int)≤actualStock q L c n t g := by
  exact original_first_contact_keeps_growing_stock q L B threshold ha hLow c hc p hp hReturn g hg hPositive H n t hInitial hBefore hOne

example
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ r, threshold≤r →
      (transitionSupport (halfWidth q L r) (low q L r)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 : Nat) (hNegative : cycleStockShift c p i0<0) :
    ∃ g : Nat, g<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p g ∧
      ∀ H T : Nat, ∃ n t : Nat,
        T≤n ∧ p<t ∧ t≤reserveLossHorizon q L c n p i0 ∧
        (∀ r, r<t →
          Realizes q L threshold (iterate profileSuccessor r c) 3 (n+r)) ∧
        Realizes q L threshold (iterate profileSuccessor t c) 1 (n+t) ∧
        ¬ Realizes q L threshold (iterate profileSuccessor t c) 3 (n+t) ∧
        iterate profileSuccessor t c=iterate profileSuccessor (t%p) c ∧
        g<(stockLengths
          (markedPattern (iterate profileSuccessor t c).1.1
            (iterate profileSuccessor t c).2)
          (actualRuns q L (n+t))).length ∧
        (H : Int)≤actualStock q L c n t g ∧
        ∃ i : Nat,
          i<(stockLengths
            (markedPattern (iterate profileSuccessor t c).1.1
              (iterate profileSuccessor t c).2)
            (actualRuns q L (n+t))).length ∧
          i≠g ∧
          1≤actualStock q L c n t i ∧ actualStock q L c n t i≤2 ∧
          cycleStockShift c p i<0 ∧
          actualStock q L c n t i =
            actualStock q L c n (t%p) i+
              ((t/p : Nat) : Int)*cycleStockShift c p i := by
  exact original_cofinal_mixed_first_contacts q L B threshold ha hLow c hc p hp hReturn i0 hNegative

#print axioms N152CarrySeparation.CarrySwitchOriginalMixedContacts.original_first_contact_keeps_growing_stock
#print axioms N152CarrySeparation.CarrySwitchOriginalMixedContacts.original_cofinal_mixed_first_contacts
