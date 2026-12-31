import P196.Actual196FirstGrowingFifteenRemainingActual
import P196.Actual196FirstGrowingFifteenETwoTenthOriginal

/-!
Attach the remaining E3/E4 alternatives to the SAME original four-step tuple.
The complete earlier E2-excluded history, all witnesses, maps, incoming
attachments 和 every unselected first-growing case are retained.
-/
namespace Actual196FirstGrowingFifteenRemainingOriginal

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenETwoOriginalAttachment
open Actual196FirstGrowingFifteenETwoHeadTailOriginal
open Actual196FirstGrowingFifteenETwoTenthOriginal
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingActual
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingFifteenRemainingHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c ∧
  ∃ f g h i,
    SameNongrowingSixStep t L e f
      [18,13,5,4,9,16+v] [9,6,12,11,14,7+v] ∧
    SameNongrowingSixStep (t-1) L f g
      [9,6,12,11,14,7+v] [4,13,5,15,16,13] ∧
    SameNongrowingSixStep (t-2) L g h
      [4,13,5,15,16,13] [2,6,12,17,7,16] ∧
    SameNongrowingSixStep (t-3) L h i
      [2,6,12,17,7,16] [1,3,6,8,13,17] ∧
    FirstGrowingEighthRestriction L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) ∧
    ((v=0 ∧ columnSum i L 6=15 ∧
        9≤columnSum i L 7 ∧ columnSum i L 7≤14) ∨
     (v=0 ∧ columnSum i L 6=16 ∧ columnSum i L 7=9) ∨
     (v=1 ∧ columnSum i L 6=16 ∧ 9≤columnSum i L 7) ∨
     (v=1 ∧ columnSum i L 6=17 ∧
       (columnSum i L 7=8 ∨ columnSum i L 7=9 ∨ 14≤columnSum i L 7))) ∧
    (columnSum i L 6=15 → FifteenIncomingHistory (t-3-1) L i) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoBranchAttachment (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoHeadTailBranch (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6=2 →
      FifteenETwoTenthBranch (t-3-1) L N M V i h g f e a p c) ∧
    (columnSum i L 6=15 → columnSum e L 6≠2) ∧
    (columnSum i L 6=15 →
      FifteenRemainingFrame L N M V v
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)) ∧
    (columnSum i L 6=15 →
      FifteenRemainingTerminalFrame L N M V v
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      columnSum e L 6=3 ∧ (columnSum i L 7=10 ∨ columnSum i L 7=11))

theorem refine_first_growing_fifteen_remaining
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c) :
    FirstGrowingFifteenRemainingHistory t L N M V v e a p c := by
  have saved := history
  have attached : FirstGrowingFifteenAttachedHistory t L N M V v e a p c :=
    saved.1.1.1.1
  have actual : FirstGrowingActualFrame t L N M V v e a p c :=
    attached.1.1.1
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot⟩ := history
  have hremaining : columnSum i L 6=15 →
      FifteenRemainingFrame L N M V v
        (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
        (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) := by
    intro hi15
    exact refine_fifteen_remaining_frame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      restriction hi15 (hnot hi15)
  refine ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,?_,?_⟩
  · intro hi15
    exact refine_fifteen_remaining_terminal_frame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      (hremaining hi15)
  · intro K W s original hi15
    exact fifteen_remaining_actual_cases t L N M V K W v e a p c s
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      actual (hremaining hi15) original

theorem refine_first_growing_fifteen_remaining_from_original
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c) :
    FirstGrowingFifteenRemainingHistory t L N M V v e a p c :=
  refine_first_growing_fifteen_remaining t L N M V v e a p c
    (refine_first_growing_fifteen_e_two_exclusion_from_original
      t L N M V v e a p c history)

theorem first_growing_fifteen_remaining_preserves
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c) :
    FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_fifteen_remaining
#print axioms refine_first_growing_fifteen_remaining_from_original
#print axioms first_growing_fifteen_remaining_preserves

end Actual196FirstGrowingFifteenRemainingOriginal
