import P196.Actual196C2BOneJZeroFirstGrowingEighthReduced
import P196.Actual196FirstGrowingFifteenIncomingHistory

/-!
Attach the I15 incoming restriction to the SAME original four-step earlier
history. The complete reduced input, all four nongrowing maps, the supplied
three subsequent growing maps and every other reduced branch are preserved.
Only the already selected I6=15 branch gains its genuine earlier witnesses.
No extra original width, time, prefix or entrance assumption is added.
-/
namespace Actual196FirstGrowingFifteenOriginalAttachment

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingEighthReduced
open Actual196FirstGrowingFifteenIncomingHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingFifteenAttachedHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingActualEighthReducedHistory t L N M V v e a p c ∧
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
    (columnSum i L 6=15 → FifteenIncomingHistory (t-3-1) L i)

theorem refine_first_growing_fifteen_original
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualEighthReducedHistory t L N M V v e a p c) :
    FirstGrowingFifteenAttachedHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨old,f,g,h,i,hF,hG,hH,hI,restriction,hcases⟩ := history
  have hL : 8≤L := old.1.previous.2.1
  have hprefix : wordPrefix (columnSum i L) 6=[1,3,6,8,13,17] :=
    hI.2.2.2.2.2
  refine ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,?_⟩
  intro h15
  have hbounds : 9≤columnSum i L 7 ∧ columnSum i L 7≤14 := by
    rcases hcases with hcase | hcase | hcase | hcase
    · exact hcase.2.2
    · have hbad : 15=16 := h15.symm.trans hcase.2.1
      cases hbad
    · have hbad : 15=16 := h15.symm.trans hcase.2.1
      cases hbad
    · have hbad : 15=17 := h15.symm.trans hcase.2.1
      cases hbad
  exact actual_first_growing_fifteen_incoming
    (t-3-1) L i hL hI.1 hprefix h15 hbounds.1 hbounds.2

theorem first_growing_fifteen_original_preserves_reduced
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c) :
    FirstGrowingActualEighthReducedHistory t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_fifteen_original
#print axioms first_growing_fifteen_original_preserves_reduced

end Actual196FirstGrowingFifteenOriginalAttachment
