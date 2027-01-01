import P196.CarrySwitchOriginalActualContactApproach

/-! Exact finite original-history approach for any actual cofinal full profile.
The supplied positive full return and exact first-contact witnesses are retained.
Only the strict-prefix and quotient suppliers change from the original donor.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard35. -/
namespace N152CarrySeparation.CarrySwitchOriginalActualContactApproach.ImportedPublicTypes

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
open N152CarrySeparation.CarrySwitchSeedBound (transitionSupport)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open N152CarrySeparation.CarrySwitchOriginalMixedContacts

open N152CarrySeparation.CarrySwitchOriginalFixedContacts

open N152CarrySeparation.CarrySwitchOriginalContactQuotients
open N152CarrySeparation.CarrySwitchOriginalActualContactQuotients
open N152CarrySeparation.CarrySwitchOriginalActualFirstContact


example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 g r i : Nat) (v : Int) (n t s : Nat)
    (hCore : FixedContactCore q L threshold c p i0 g r i v n t)
    (hs : p*s≤t) :
    iterate profileSuccessor (t-p*s) c=iterate profileSuccessor r c ∧
    (∀ j : Nat,
      actualStock q L c n (t-p*s) j+
        (s : Int)*cycleStockShift c p j=actualStock q L c n t j) ∧
    (0<s → Realizes q L threshold
      (iterate profileSuccessor r c) 3 (n+(t-p*s))) ∧
    (0<s → ∀ j : Nat,
      j<(stockLengths
        (markedPattern (iterate profileSuccessor t c).1.1
          (iterate profileSuccessor t c).2)
        (actualRuns q L (n+t))).length →
      (3 : Int)+(s : Int)*cycleStockShift c p j≤actualStock q L c n t j) ∧
    actualStock q L c n (t-p*s) i=v-(s : Int)*cycleStockShift c p i := by
  exact N152CarrySeparation.CarrySwitchOriginalActualContactApproach.actual_supplied_contact_periodic_approach
    q L threshold ha c hc p hp hReturn i0 g r i v n t s hCore hs

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 g r i : Nat) (v : Int) (n t : Nat)
    (hCore : FixedContactCore q L threshold c p i0 g r i v n t) :
    (3 : Int)≤v-cycleStockShift c p i ∧
    (cycleStockShift c p i = -1 → v=2) ∧
    (v=1 → cycleStockShift c p i≤-2) := by
  exact N152CarrySeparation.CarrySwitchOriginalActualContactApproach.actual_first_contact_cycle_shift_obstruction
    q L threshold ha c hc p hp hReturn i0 g r i v n t hCore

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
      ((3 : Int)≤v-cycleStockShift c p i ∧
        (cycleStockShift c p i = -1 → v=2) ∧
        (v=1 → cycleStockShift c p i≤-2)) ∧
      ∀ H T Q : Nat, ∃ n t : Nat, T≤n ∧ Q<t/p ∧
        FixedContactCore q L threshold c p i0 g r i v n t ∧
        (∀ j, j≤p →
          Realizes q L threshold (iterate profileSuccessor j c) H (n+j)) ∧
        (H : Int)≤actualStock q L c n t g ∧
        ∀ s : Nat, s≤Q → p*s≤t ∧
          iterate profileSuccessor (t-p*s) c=iterate profileSuccessor r c ∧
          (∀ j : Nat,
            actualStock q L c n (t-p*s) j+
              (s : Int)*cycleStockShift c p j=actualStock q L c n t j) ∧
          (0<s → Realizes q L threshold
            (iterate profileSuccessor r c) 3 (n+(t-p*s))) ∧
          (0<s → ∀ j : Nat,
            j<(stockLengths
              (markedPattern (iterate profileSuccessor t c).1.1
                (iterate profileSuccessor t c).2)
              (actualRuns q L (n+t))).length →
            (3 : Int)+(s : Int)*cycleStockShift c p j≤actualStock q L c n t j) ∧
          actualStock q L c n (t-p*s) i=v-(s : Int)*cycleStockShift c p i := by
  exact N152CarrySeparation.CarrySwitchOriginalActualContactApproach.actual_cofinal_finite_contact_approaches
    q L threshold ha c hc p hp hReturn i0 hNegative

#print axioms N152CarrySeparation.CarrySwitchOriginalActualContactApproach.actual_supplied_contact_periodic_approach
#print axioms N152CarrySeparation.CarrySwitchOriginalActualContactApproach.actual_first_contact_cycle_shift_obstruction
#print axioms N152CarrySeparation.CarrySwitchOriginalActualContactApproach.actual_cofinal_finite_contact_approaches

end N152CarrySeparation.CarrySwitchOriginalActualContactApproach.ImportedPublicTypes
