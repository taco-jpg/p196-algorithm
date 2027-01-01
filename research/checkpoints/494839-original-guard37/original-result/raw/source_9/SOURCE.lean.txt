import P196.CarrySwitchOriginalContactRank
import P196.CarrySwitchOriginalContactForward

/-! Joint descent and finite future at one original first contact.
One inherited contact profile is selected; its strict positive rank loss and
the entire backward ContactWindow remain on the SAME actual n,t that supplies
every requested finite forward window. No second profile extraction occurs.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalContactDescent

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

open N152CarrySeparation.CarrySwitchOriginalFixedContacts

open N152CarrySeparation.CarrySwitchOriginalContactQuotients

open N152CarrySeparation.CarrySwitchOriginalContactApproach

open N152CarrySeparation.CarrySwitchOriginalContactStratum
open N152CarrySeparation.CarrySwitchGlobalRank (infiniteRank_mono)

open N152CarrySeparation.CarrySwitchOriginalContactCandidate
open N152CarrySeparation.CarrySwitchOriginalNondepletingTail
  (original_realizes_step_with_reserve)

open N152CarrySeparation.CarrySwitchOriginalContactRank
open N152CarrySeparation.CarrySwitchOriginalContactForward

theorem original_contact_descent_windows
    (q : Nat → Nat) (L B threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (hLow : ∀ u, threshold≤u →
      (transitionSupport (halfWidth q L u) (low q L u)).length≤B)
    (c : Candidate) (hc : GreatestActual q L threshold c)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)
    (i0 : Nat) (hNegative : cycleStockShift c p i0<0) :
    ∃ g r i : Nat, ∃ v : Int,
      ∃ profile : Fin (contactRank c r) → Option Nat,
      g<rank (markedPattern c.1.1 c.2) ∧
      0<cycleStockShift c p g ∧
      r<p ∧ i<rank (markedPattern c.1.1 c.2) ∧
      i≠g ∧ cycleStockShift c p i<0 ∧
      (v=1 ∨ v=2) ∧
      ((3 : Int)≤v-cycleStockShift c p i ∧
        (cycleStockShift c p i = -1 → v=2) ∧
        (v=1 → cycleStockShift c p i≤-2)) ∧
      g<contactRank c r ∧ i<contactRank c r ∧
      (∀ j : Fin (contactRank c r),
        0<cycleStockShift c p j.val → profile j=none) ∧
      (∀ hi : i<contactRank c r, profile ⟨i,hi⟩=some v.toNat) ∧
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.ActualProfile
        q L threshold (contactCandidate c r profile) ∧
      0<candidateRank (contactCandidate c r profile) ∧
      candidateRank (contactCandidate c r profile)<candidateRank c ∧
      ∀ H T Q S K : Nat, ∃ n t : Nat,
        T≤n ∧ ContactWindow q L threshold c p i0 g r i v H Q n t ∧
        (∀ j : Fin (contactRank c r),
          coordinateMatch (profile j) K
            ((contactStocks q L c r (n+t)).getD j.val 0)) ∧
        Realizes q L threshold (contactCandidate c r profile) K (n+t) ∧
        ∀ j, j≤S →
          Realizes q L threshold
            (iterate profileSuccessor j (contactCandidate c r profile))
            K ((n+t)+j) := by
  obtain ⟨g,r,i,v,profile,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,
      hObstruction,hgRank,hiRank,hPositiveTags,hContactTag,hActual,
      hNewPositive,hRankLoss,hJoint⟩ :=
    original_contact_candidate_rank_bounds q L B threshold ha hLow
      c hc p hp hReturn i0 hNegative
  refine ⟨g,r,i,v,profile,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,
    hObstruction,hgRank,hiRank,hPositiveTags,hContactTag,hActual,
    hNewPositive,hRankLoss,?_⟩
  exact contact_candidate_forward_witnesses q L threshold ha
    c p i0 g r i v profile hJoint

end N152CarrySeparation.CarrySwitchOriginalContactDescent

#print axioms N152CarrySeparation.CarrySwitchOriginalContactDescent.original_contact_descent_windows
