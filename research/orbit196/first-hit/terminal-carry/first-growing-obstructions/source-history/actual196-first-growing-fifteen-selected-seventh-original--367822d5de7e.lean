import P196.Actual196FirstGrowingFifteenSelectedSeventhActual
import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationOriginal

/-!
The complete original record and its literal four witnesses are retained.
The existing conditional actual successor input is unchanged.  Only the
same selected R tuple receives the new actual predecessor classification.
-/
namespace Actual196FirstGrowingFifteenSelectedSeventhOriginal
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

open Actual196FirstGrowingFifteenEThreeEightOriginal
open Actual196FirstGrowingFifteenEThreeEightFollowingActual

open Actual196FirstGrowingFifteenEThreeEightFollowingOriginal
open Actual196FirstGrowingFifteenEThreeEightNineExclusionActual

open Actual196FirstGrowingFifteenEThreeEightNineExclusionOriginal
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingActual
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingOriginal
open Actual196FirstGrowingFifteenEThreeTwelvePositiveActual
open Actual196FirstGrowingFifteenEThreeTwelvePositiveOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveDownstreamOriginal
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationActual
open Actual196FirstGrowingFifteenEThreeTwelveFiveNineContinuationOriginal
open Actual196FirstGrowingFifteenSelectedSeventhActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingFifteenSelectedSeventhHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenEThreeTwelveFiveDownstreamHistory t L N M V v e a p c ∧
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
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeEightFollowingActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeEightTwelveActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeEightTwelveIncomingActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelvePositiveActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelveFivePortsActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelveFiveEleventhActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelveFiveDownstreamActualHistory t (t-3-1) L N M V K W v
        i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenEThreeTwelveFiveNineContinuationActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s) ∧
    (∀ (K W : Nat) (s : Nat → Nat),
      OriginalFifthActualSuccessorHistory t K W s →
      columnSum i L 6=15 →
      FifteenSelectedSeventhActualHistory
        t (t-3-1) L N M V K W v i h g f e a p c s)

theorem refine_first_growing_fifteen_selected_seventh
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreeTwelveFiveNineContinuationHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeTwelveFiveNineContinuationHistory t L N M V v e a p c ∧
    FirstGrowingFifteenSelectedSeventhHistory t L N M V v e a p c := by
  have saved := history
  have previous := history.1
  obtain ⟨f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,hterminal,hactualcases,hports,hninth,hseven,
    height,hfollowing,htwelve,hincoming,hpositive,hfive,heleventh,hdownstream,
    hnine⟩ := history.2
  refine ⟨saved,previous,f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,hterminal,hactualcases,hports,hninth,hseven,
    height,hfollowing,htwelve,hincoming,hpositive,hfive,heleventh,hdownstream,
    hnine,?_⟩
  intro K W s original hi15
  exact (refine_fifteen_selected_seventh_actual
    t (t-3-1) L N M V K W v i h g f e a p c s
    (hnine K W s original hi15)).2

theorem refine_first_growing_fifteen_selected_seventh_from_remaining
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreeTwelveFiveNineContinuationHistory t L N M V v e a p c ∧
    FirstGrowingFifteenSelectedSeventhHistory t L N M V v e a p c :=
  refine_first_growing_fifteen_selected_seventh
    t L N M V v e a p c
    (refine_first_growing_fifteen_e_three_twelve_five_nine_continuation_from_remaining
      t L N M V v e a p c history)

end Actual196FirstGrowingFifteenSelectedSeventhOriginal

#print axioms Actual196FirstGrowingFifteenSelectedSeventhOriginal.refine_first_growing_fifteen_selected_seventh
#print axioms Actual196FirstGrowingFifteenSelectedSeventhOriginal.refine_first_growing_fifteen_selected_seventh_from_remaining
