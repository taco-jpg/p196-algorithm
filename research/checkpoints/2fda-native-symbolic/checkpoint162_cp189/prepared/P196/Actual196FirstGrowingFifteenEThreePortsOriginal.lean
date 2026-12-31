import P196.Actual196FirstGrowingFifteenRemainingOriginal
import P196.Actual196FirstGrowingFifteenEThreePortsActual

/-!
Append the selected E3 ports to the SAME original four-step witness tuple.
The full prior remaining history, every unselected arm and the conditional
original fifth-successor input are retained. No first-hit entrance is added.
-/
namespace Actual196FirstGrowingFifteenEThreePortsOriginal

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstGrowingFifteenEThreePortsHistory
    (t L N M V v : Nat) (e a p c : Nat → Nat) : Prop :=
  FirstGrowingFifteenRemainingHistory t L N M V v e a p c ∧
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
        i h g f e a p c s)

theorem refine_first_growing_fifteen_e_three_ports
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreePortsHistory t L N M V v e a p c := by
  have saved := history
  have excluded : FirstGrowingFifteenETwoExcludedHistory t L N M V v e a p c :=
    saved.1
  have attached : FirstGrowingFifteenAttachedHistory t L N M V v e a p c :=
    excluded.1.1.1.1
  have actual : FirstGrowingActualFrame t L N M V v e a p c :=
    attached.1.1.1
  obtain ⟨_old,f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,hterminal,hactualcases⟩ := history
  refine ⟨saved,f,g,h,i,hF,hG,hH,hI,restriction,hcases,
    hin,he2,hhead,htenth,hnot,hremaining,hterminal,hactualcases,?_⟩
  intro K W s original hi15
  exact refine_fifteen_e_three_actual_incoming t (t-3-1) L N M V K W v
    i h g f e a p c s actual (hterminal hi15) (hin hi15) original

theorem refine_first_growing_fifteen_e_three_ports_from_original
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c) :
    FirstGrowingFifteenEThreePortsHistory t L N M V v e a p c :=
  refine_first_growing_fifteen_e_three_ports t L N M V v e a p c
    (refine_first_growing_fifteen_remaining_from_original t L N M V v e a p c history)

theorem first_growing_fifteen_e_three_ports_preserves
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (history : FirstGrowingFifteenEThreePortsHistory t L N M V v e a p c) :
    FirstGrowingFifteenRemainingHistory t L N M V v e a p c :=
  history.1

#print axioms refine_first_growing_fifteen_e_three_ports
#print axioms refine_first_growing_fifteen_e_three_ports_from_original
#print axioms first_growing_fifteen_e_three_ports_preserves

end Actual196FirstGrowingFifteenEThreePortsOriginal
