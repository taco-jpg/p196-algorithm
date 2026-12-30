import P196.Actual196C2BOneJZeroFirstGrowingEighthActual
import P196.Actual196C2BOneJZeroFirstGrowingLowEighth

/-!
The thirteen genuinely predecessor-free eighth rows remove only the low
eighth alternatives from the SAME supplied actual first-growing frame.
The complete old actual history, all original witnesses and every full map
are retained. The remaining twenty-three eight-column roots stay open.
-/
namespace Actual196C2BOneJZeroFirstGrowingEighthReduced

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingLowEighth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingActualEighthReducedHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingActualEighthHistory t L N M V v e a p c ∧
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
       (columnSum i L 7=8 ∨ columnSum i L 7=9 ∨ 14≤columnSum i L 7)))

theorem refine_first_growing_actual_eighth_reduced
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualEighthHistory t L N M V v e a p c) :
    FirstGrowingActualEighthReducedHistory t L N M V v e a p c := by
  have saved := history
  obtain ⟨input,f,g,h,i,hF,hG,hH,hI,restriction⟩ := history
  have hL : 8≤L := input.previous.2.1
  have hprefix := hI.2.2.2.2.2
  let q := columnSum i L
  have h0 := congrArg (fun z : List Nat => z.getD 0 0) hprefix
  have h1 := congrArg (fun z : List Nat => z.getD 1 0) hprefix
  have h2 := congrArg (fun z : List Nat => z.getD 2 0) hprefix
  have h3 := congrArg (fun z : List Nat => z.getD 3 0) hprefix
  have h4 := congrArg (fun z : List Nat => z.getD 4 0) hprefix
  have h5 := congrArg (fun z : List Nat => z.getD 5 0) hprefix
  change q 0=1 at h0
  change q 1=3 at h1
  change q 2=6 at h2
  change q 3=8 at h3
  change q 4=13 at h4
  change q 5=17 at h5
  have hp8 : wordPrefix (columnSum i L) 8=
      [1,3,6,8,13,17,columnSum i L 6,columnSum i L 7] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7]=[1,3,6,8,13,17,q 6,q 7]
    rw [h0,h1,h2,h3,h4,h5]
  have hnot : ¬ ((columnSum i L 6=16 ∧ columnSum i L 7≤4) ∨
      (columnSum i L 6=17 ∧ columnSum i L 7≤7)) := by
    intro hbad
    exact actual_one_three_six_eight_thirteen_seventeen_low_eighth_impossible
      (t-3-1) L (columnSum i L 6) (columnSum i L 7) i
      hL hI.1 hp8 hbad
  have hcases := restriction.2
  have hstrong :
      (v=0 ∧ columnSum i L 6=15 ∧
        9≤columnSum i L 7 ∧ columnSum i L 7≤14) ∨
      (v=0 ∧ columnSum i L 6=16 ∧ columnSum i L 7=9) ∨
      (v=1 ∧ columnSum i L 6=16 ∧ 9≤columnSum i L 7) ∨
      (v=1 ∧ columnSum i L 6=17 ∧
        (columnSum i L 7=8 ∨ columnSum i L 7=9 ∨ 14≤columnSum i L 7)) := by
    omega
  exact ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hstrong⟩

theorem first_growing_actual_eighth_reduced_preserves_history
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingActualEighthReducedHistory t L N M V v e a p c) :
    FirstGrowingActualEighthHistory t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_actual_eighth_reduced
#print axioms first_growing_actual_eighth_reduced_preserves_history

end Actual196C2BOneJZeroFirstGrowingEighthReduced
