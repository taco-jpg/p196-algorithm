import P196.Actual196FirstGrowingFifteenEThreeEightActual
import P196.Actual196FirstGrowingFifteenEThreeSevenOriginal

/-!
Retain the complete original record and the identical four-witness tuple.
The selected I7=11, I8=8 alternative gains two terminal cases only under
the already retained SAME original R/S history.
-/
namespace Actual196FirstGrowingFifteenEThreeEightOriginal

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenETwoOriginalAttachment
open Actual196FirstGrowingFifteenETwoHeadTailOriginal
open Actual196FirstGrowingFifteenETwoTenthOriginal
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingOriginal
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreePortsOriginal
open Actual196FirstGrowingFifteenEThreeNinthActual
open Actual196FirstGrowingFifteenEThreeNinthOriginal
open Actual196FirstGrowingFifteenEThreeSevenActual
open Actual196FirstGrowingFifteenEThreeSevenOriginal
open Actual196FirstGrowingFifteenEThreeEightActual

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingFifteenEThreeEightHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenEThreeSevenHistory t L N M V v e a p c ∧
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
      columnSum e L 6=3 ∧ (columnSum i L 7=10 ∨ columnSum i L 7=11)) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeActualIncomingHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeNinthActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeSevenActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeEightActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s)

theorem refine_first_growing_fifteen_e_three_eight
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeSevenHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeEightHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,hterminal,hactualcases,hports,hninth,hseven⟩ := history
  refine ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,hterminal,hactualcases,hports,hninth,hseven,?_⟩
  intro K W s original hi15
  exact refine_fifteen_e_three_eight_actual t (t-3-1) L N M V K W v
    i h g f e a p c s (hseven K W s original hi15)

theorem refine_first_growing_fifteen_e_three_eight_from_remaining
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeEightHistory t L N M V v e a p c :=
  refine_first_growing_fifteen_e_three_eight t L N M V v e a p c
    (refine_first_growing_fifteen_e_three_seven_from_remaining
      t L N M V v e a p c history)

theorem first_growing_fifteen_e_three_eight_preserves
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeEightHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeSevenHistory t L N M V v e a p c :=
  history.1

end Actual196FirstGrowingFifteenEThreeEightOriginal

#print axioms Actual196FirstGrowingFifteenEThreeEightOriginal.refine_first_growing_fifteen_e_three_eight
#print axioms Actual196FirstGrowingFifteenEThreeEightOriginal.refine_first_growing_fifteen_e_three_eight_from_remaining
#print axioms Actual196FirstGrowingFifteenEThreeEightOriginal.first_growing_fifteen_e_three_eight_preserves
