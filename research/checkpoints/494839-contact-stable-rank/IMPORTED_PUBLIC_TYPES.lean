import P196.CarrySwitchOriginalContactStableRank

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

open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (ActualProfile ActualEdge)
open N152CarrySeparation.CarrySwitchOriginalContactDescent
open N152CarrySeparation.CarrySwitchOriginalActualProfilePositiveRank
  (actual_profile_rank_pos)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate_add)

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    ∀ j : Nat,
      ActualProfile q L threshold (iterate profileSuccessor j c) ∧
      ActualEdge q L threshold (iterate profileSuccessor j c)
        (profileSuccessor (iterate profileSuccessor j c)) ∧
      0<candidateRank (iterate profileSuccessor j c) := by
  exact N152CarrySeparation.CarrySwitchOriginalContactStableRank.actual_profile_forward_rank q L threshold ha c hc

example
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    ∃ s : Nat,
      0<candidateRank (iterate profileSuccessor s c) ∧
      ∀ j : Nat,
        ActualProfile q L threshold (iterate profileSuccessor (s+j) c) ∧
        ActualEdge q L threshold (iterate profileSuccessor (s+j) c)
          (profileSuccessor (iterate profileSuccessor (s+j) c)) ∧
        candidateRank (iterate profileSuccessor (s+j) c)=
          candidateRank (iterate profileSuccessor s c) := by
  exact N152CarrySeparation.CarrySwitchOriginalContactStableRank.actual_profile_stable_rank q L threshold ha c hc

example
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
      ∃ s : Nat,
        0<candidateRank
          (iterate profileSuccessor s (contactCandidate c r profile)) ∧
        candidateRank
          (iterate profileSuccessor s (contactCandidate c r profile))<
          candidateRank c ∧
        (∀ j : Nat,
          ActualProfile q L threshold
            (iterate profileSuccessor (s+j) (contactCandidate c r profile)) ∧
          ActualEdge q L threshold
            (iterate profileSuccessor (s+j) (contactCandidate c r profile))
            (profileSuccessor
              (iterate profileSuccessor (s+j) (contactCandidate c r profile))) ∧
          candidateRank
            (iterate profileSuccessor (s+j) (contactCandidate c r profile))=
            candidateRank
              (iterate profileSuccessor s (contactCandidate c r profile))) ∧
        ∀ H T Q S K : Nat, ∃ n t : Nat,
          T≤n ∧ ContactWindow q L threshold c p i0 g r i v H Q n t ∧
          (∀ j : Fin (contactRank c r),
            coordinateMatch (profile j) K
              ((contactStocks q L c r (n+t)).getD j.val 0)) ∧
          Realizes q L threshold (contactCandidate c r profile) K (n+t) ∧
          (∀ j, j≤s+S →
            Realizes q L threshold
              (iterate profileSuccessor j (contactCandidate c r profile))
              K ((n+t)+j)) ∧
          ∀ j, j≤S →
            Realizes q L threshold
              (iterate profileSuccessor (s+j) (contactCandidate c r profile))
              K ((n+t)+(s+j)) := by
  exact N152CarrySeparation.CarrySwitchOriginalContactStableRank.original_contact_stable_rank_windows q L B threshold ha hLow c hc p hp hReturn i0 hNegative

#print axioms N152CarrySeparation.CarrySwitchOriginalContactStableRank.actual_profile_forward_rank
#print axioms N152CarrySeparation.CarrySwitchOriginalContactStableRank.actual_profile_stable_rank
#print axioms N152CarrySeparation.CarrySwitchOriginalContactStableRank.original_contact_stable_rank_windows
