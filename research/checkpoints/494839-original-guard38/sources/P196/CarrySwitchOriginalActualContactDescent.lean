import P196.CarrySwitchOriginalActualContactApproach
import P196.CarrySwitchOriginalContactDescent

/-! A negative stock in any actual full-profile cycle gives a smaller positive
actual contact profile, preserving the same backward and forward windows.
A separate endpoint retains an explicit global least-actual-rank premise.
SOURCE_ONLY_NOT_COMPILED; outside fixed Guard35. -/
namespace N152CarrySeparation.CarrySwitchOriginalActualContactDescent

open PaperThreeRun
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchStockCycleReturns
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalContactStratum
open N152CarrySeparation.CarrySwitchOriginalContactCandidate
open N152CarrySeparation.CarrySwitchOriginalContactRank
open N152CarrySeparation.CarrySwitchOriginalContactForward
open N152CarrySeparation.CarrySwitchOriginalActualContactApproach
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem actual_contact_descent_windows
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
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
  obtain ⟨g,r,i,v,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,
      hObstruction,hCofinal⟩ :=
    actual_cofinal_finite_contact_approaches q L threshold ha
      c hc p hp hReturn i0 hNegative
  have hWindows : ∀ H T Q : Nat, ∃ n t : Nat,
      T≤n ∧ ContactWindow q L threshold c p i0 g r i v H Q n t := by
    intro H T Q
    exact hCofinal H T Q
  obtain ⟨profile,hgRank,hiRank,hPositiveTags,hContactTag,hActual,hJoint⟩ :=
    cofinal_contact_candidate q L threshold c p i0 g r i v hWindows
  have hBounds := contact_rank_bounds c p r hReturn (by omega) profile
    ⟨g,hgRank⟩ ⟨i,hiRank⟩ v.toNat
    (hPositiveTags ⟨g,hgRank⟩ hPositive) (hContactTag hiRank)
  refine ⟨g,r,i,v,profile,hg,hPositive,hr,hi,hDistinct,hNegativeI,hValue,
    hObstruction,hgRank,hiRank,hPositiveTags,hContactTag,hActual,
    hBounds.1,hBounds.2,?_⟩
  exact contact_candidate_forward_witnesses q L threshold ha
    c p i0 g r i v profile hJoint

/-- Global rank minimality is an explicit hypothesis; orbit minimality is insufficient. -/
theorem least_rank_actual_cycle_nondepleting
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (hLeast : ∀ d : Candidate, ActualProfile q L threshold d →
      candidateRank c≤candidateRank d)
    (p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c) :
    ∀ i : Nat, 0≤cycleStockShift c p i := by
  intro i
  by_cases hNonnegative : 0≤cycleStockShift c p i
  · exact hNonnegative
  · have hNegative : cycleStockShift c p i<0 := by omega
    obtain ⟨g,r,k,v,profile,hg,hPositive,hr,hk,hDistinct,hNegativeK,hValue,
        hObstruction,hgRank,hkRank,hPositiveTags,hContactTag,hActual,
        hRankPositive,hRankLoss,hJoint⟩ :=
      actual_contact_descent_windows q L threshold ha
        c hc p hp hReturn i hNegative
    have hMinimal := hLeast (contactCandidate c r profile) hActual
    omega

#print axioms actual_contact_descent_windows
#print axioms least_rank_actual_cycle_nondepleting

end N152CarrySeparation.CarrySwitchOriginalActualContactDescent
