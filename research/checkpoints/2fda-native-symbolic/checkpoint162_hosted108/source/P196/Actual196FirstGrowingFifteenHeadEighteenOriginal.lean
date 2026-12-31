import P196.Actual196FirstGrowingFifteenOriginalAttachment
import P196.Actual196FirstGrowingFifteenHeadEighteenIncoming

/-!
The complete original I15 attachment remains the sole input. Its exact
f/g/h/i tuple and all four original alternatives are retained. Only the
selected I6=15 branch gains the SAME q head18 extension; no new original
age, width, carry or entrance premise is assumed.
-/
namespace Actual196FirstGrowingFifteenHeadEighteenOriginal

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenHeadEighteenIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingFifteenHeadEighteenHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenAttachedHistory t L N M V v e a p c ∧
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
    (columnSum i L 6=15 → FifteenHeadEighteenIncomingHistory (t-3-1) L i)

theorem refine_first_growing_fifteen_head_eighteen_original
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c) :
    FirstGrowingFifteenHeadEighteenHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hincoming⟩ := history
  have hhead : columnSum i L 6=15 →
      FifteenHeadEighteenIncomingHistory (t-3-1) L i := by
    intro hi15
    exact refine_fifteen_head_eighteen_incoming_history
      (t-3-1) L i (hincoming hi15)
  exact ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,hincoming,hhead⟩

theorem first_growing_fifteen_head_eighteen_preserves
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenHeadEighteenHistory t L N M V v e a p c) :
    FirstGrowingFifteenAttachedHistory t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_fifteen_head_eighteen_original
#print axioms first_growing_fifteen_head_eighteen_preserves

end Actual196FirstGrowingFifteenHeadEighteenOriginal
