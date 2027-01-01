import P196.CarrySwitchOriginalContactCandidate
import P196.CarrySwitchOriginalNondepletingTail

/-! SAME actual first-contact witnesses with arbitrary finite forward windows.
The original physical one-step theorem is reused. Increasing endpoint reserve
covers the requested horizon without any renewed greatest-profile assumption.
The profile is chosen before H,T,Q,S,K; the actual n,t are retained throughout.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalContactForward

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

theorem supplied_reserve_forward_window
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (K S n : Nat)
    (hStart : Realizes q L threshold c (max K 1+2*S) n) :
    ∀ j, j≤S →
      Realizes q L threshold (iterate profileSuccessor j c) K (n+j) := by
  have hOne : 1≤max K 1 := Nat.le_max_right K 1
  have hK : K≤max K 1 := Nat.le_max_left K 1
  have hWindow : ∀ j, j≤S →
      Realizes q L threshold (iterate profileSuccessor j c)
        (max K 1+2*S-2*j) (n+j) := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa only [iterate,Nat.mul_zero,Nat.sub_zero,Nat.add_zero] using hStart
    | succ j ih =>
        intro hj
        have hCurrent := ih (by omega)
        have he : max K 1+2*S-2*j=(max K 1+2*S-2*(j+1))+2 := by omega
        rw [he] at hCurrent
        have hNext := original_realizes_step_with_reserve q L threshold ha
          (iterate profileSuccessor j c) (max K 1+2*S-2*(j+1)) (n+j)
          (by omega) hCurrent
        simpa only [iterate,Nat.add_assoc] using hNext
  intro j hj
  exact realizes_downward q L threshold (iterate profileSuccessor j c)
    K (max K 1+2*S-2*j) (n+j) (by omega) (hWindow j hj)

theorem contact_candidate_forward_witnesses
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p i0 g r i : Nat) (v : Int)
    (profile : Fin (contactRank c r) → Option Nat)
    (hJoint : ∀ H T Q K : Nat, ∃ n t : Nat,
      T≤n ∧ ContactWindow q L threshold c p i0 g r i v H Q n t ∧
      (∀ j : Fin (contactRank c r),
        coordinateMatch (profile j) K
          ((contactStocks q L c r (n+t)).getD j.val 0)) ∧
      Realizes q L threshold (contactCandidate c r profile) K (n+t)) :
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
  intro H T Q S K
  let R : Nat := max K 1+2*S
  have hK : K≤R := by
    have hk := Nat.le_max_left K 1
    dsimp only [R]
    omega
  obtain ⟨n,t,hn,hWindow,hMatch,hReal⟩ := hJoint H T Q R
  have hForward := supplied_reserve_forward_window q L threshold ha
    (contactCandidate c r profile) K S (n+t) hReal
  refine ⟨n,t,hn,hWindow,?_,?_,hForward⟩
  · intro j
    exact coordinateMatch_downward (profile j) K R
      ((contactStocks q L c r (n+t)).getD j.val 0) hK (hMatch j)
  · exact realizes_downward q L threshold (contactCandidate c r profile)
      K R (n+t) hK hReal

theorem original_cofinal_contact_forward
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
      hObstruction,hgRank,hiRank,hPositiveTags,hContactTag,hActual,hJoint⟩ :=
    original_cofinal_contact_candidate q L B threshold ha hLow
      c hc p hp hReturn i0 hNegative
  refine ⟨g,r,i,v,profile,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,
    hObstruction,hgRank,hiRank,hPositiveTags,hContactTag,hActual,?_⟩
  exact contact_candidate_forward_witnesses q L threshold ha
    c p i0 g r i v profile hJoint

end N152CarrySeparation.CarrySwitchOriginalContactForward

#print axioms N152CarrySeparation.CarrySwitchOriginalContactForward.supplied_reserve_forward_window
#print axioms N152CarrySeparation.CarrySwitchOriginalContactForward.contact_candidate_forward_witnesses
#print axioms N152CarrySeparation.CarrySwitchOriginalContactForward.original_cofinal_contact_forward
