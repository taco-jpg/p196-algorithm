import P196.CarrySwitchOriginalContactDescent
import P196.CarrySwitchOriginalActualProfilePositiveRank

/-! A positive stable rank after the SAME original first contact.
Existing physical successor and rank contraction are reused. The minimum is
taken along one fixed forward profile sequence, before requesting actual
windows; no new greatest-profile assumption or recurrence is introduced.
SOURCE_ONLY_NOT_COMPILED; outside the fixed Guard32 cohort. -/
namespace N152CarrySeparation.CarrySwitchOriginalContactStableRank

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

private theorem attained_rank_minimum (f : Nat → Nat) :
    ∀ N, (∃ n, f n≤N) → ∃ n, ∀ j, f n≤f j := by
  classical
  intro N
  induction N with
  | zero =>
      intro h
      obtain ⟨n,hn⟩ := h
      refine ⟨n,?_⟩
      intro j
      omega
  | succ N ih =>
      intro h
      by_cases hSmall : ∃ n, f n≤N
      · exact ih hSmall
      · obtain ⟨n,hn⟩ := h
        refine ⟨n,?_⟩
        intro j
        have hHigh : ¬ f j≤N := by
          intro hj
          exact hSmall ⟨j,hj⟩
        omega

theorem actual_profile_forward_rank
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c) :
    ∀ j : Nat,
      ActualProfile q L threshold (iterate profileSuccessor j c) ∧
      ActualEdge q L threshold (iterate profileSuccessor j c)
        (profileSuccessor (iterate profileSuccessor j c)) ∧
      0<candidateRank (iterate profileSuccessor j c) := by
  have hAll : ∀ j : Nat,
      ActualProfile q L threshold (iterate profileSuccessor j c) := by
    intro j
    induction j with
    | zero => exact hc
    | succ j ih =>
        exact (original_realized_profile_successor q L threshold ha
          (iterate profileSuccessor j c).1.1
          (iterate profileSuccessor j c).1.2
          (iterate profileSuccessor j c).2 ih).2.1
  intro j
  have hActual := hAll j
  refine ⟨hActual,?_,actual_profile_rank_pos q L threshold ha
    (iterate profileSuccessor j c) hActual⟩
  exact (original_realized_profile_successor q L threshold ha
    (iterate profileSuccessor j c).1.1
    (iterate profileSuccessor j c).1.2
    (iterate profileSuccessor j c).2 hActual).1

theorem actual_profile_stable_rank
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
  let f : Nat → Nat := fun j => candidateRank (iterate profileSuccessor j c)
  obtain ⟨s,hMin⟩ := attained_rank_minimum f (f 0) ⟨0,Nat.le_refl _⟩
  have hForward := actual_profile_forward_rank q L threshold ha c hc
  refine ⟨s,(hForward s).2.2,?_⟩
  intro j
  refine ⟨(hForward (s+j)).1,(hForward (s+j)).2.1,?_⟩
  have hLower := hMin (s+j)
  have hUpper := profile_iterate_rank_le (iterate profileSuccessor s c) j
  rw [← iterate_add profileSuccessor s j c] at hUpper
  change f (s+j)≤f s at hUpper
  change f (s+j)=f s
  omega

theorem original_contact_stable_rank_windows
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
  obtain ⟨g,r,i,v,profile,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,
      hObstruction,hgRank,hiRank,hPositiveTags,hContactTag,hActual,
      hNewPositive,hRankLoss,hForward⟩ :=
    original_contact_descent_windows q L B threshold ha hLow
      c hc p hp hReturn i0 hNegative
  obtain ⟨s,hStablePositive,hTail⟩ :=
    actual_profile_stable_rank q L threshold ha
      (contactCandidate c r profile) hActual
  have hStableBound := profile_iterate_rank_le (contactCandidate c r profile) s
  have hStableLoss : candidateRank
      (iterate profileSuccessor s (contactCandidate c r profile))<
        candidateRank c := by omega
  refine ⟨g,r,i,v,profile,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,
    hObstruction,hgRank,hiRank,hPositiveTags,hContactTag,hActual,
    hNewPositive,hRankLoss,s,hStablePositive,hStableLoss,hTail,?_⟩
  intro H T Q S K
  obtain ⟨n,t,hn,hWindow,hMatch,hReal,hAllForward⟩ :=
    hForward H T Q (s+S) K
  refine ⟨n,t,hn,hWindow,hMatch,hReal,hAllForward,?_⟩
  intro j hj
  exact hAllForward (s+j) (by omega)

end N152CarrySeparation.CarrySwitchOriginalContactStableRank

#print axioms N152CarrySeparation.CarrySwitchOriginalContactStableRank.actual_profile_forward_rank
#print axioms N152CarrySeparation.CarrySwitchOriginalContactStableRank.actual_profile_stable_rank
#print axioms N152CarrySeparation.CarrySwitchOriginalContactStableRank.original_contact_stable_rank_windows
