import P196.Actual196C2BOneSameCOriginalSuccessor
import P196.Actual196C2BOneLowSeventhTerminalCoupling

/-!
The same original actual R/S history gains a terminal correlation.
The canonical matching comes from the existing SAME-C bridge.
No new R/S existence or first-hit entrance is assumed.
-/
namespace Actual196C2BOneLowSeventhTerminalActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196C2BOneLowSeventhTerminalCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_original_low_seventh_terminal
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) (hc6 : columnSum c V 6=9)
    (hc7 : columnSum c V 7=12 ∨ columnSum c V 7=13) :
    columnSum s W 5=7 ∧ ∃ r : Nat → Nat,
      Canonical (orbit 196 (t+6)) r V ∧
      wordPrefix (columnSum r V) 7=[9,14,18,16,4,3,0] := by
  obtain ⟨_hKV,_hSactual,terminal,b,d,r,_hCactual,_hBactual,_hDactual,
    hRactual,hcolumns,history⟩ :=
      original_fifth_same_c_successor_frame
        t L N M V K W v e a p c s actual original hv
  have hV := history.width
  have hterminal6 : columnSum terminal V 6=9 := by
    rw [hcolumns 6 (by omega)]
    exact hc6
  have hterminal7 : columnSum terminal V 7=12 ∨ columnSum terminal V 7=13 := by
    rw [hcolumns 7 (by omega)]
    exact hc7
  obtain ⟨hR5,hR6,hS5⟩ :=
    original_low_seventh_terminal_fields V W
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W) history hterminal6 hterminal7
  refine ⟨hS5,r,hRactual,?_⟩
  have hr0 : columnSum r V 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) history.prefix_R
  have hr1 : columnSum r V 1=14 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) history.prefix_R
  have hr2 : columnSum r V 2=18 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) history.prefix_R
  have hr3 : columnSum r V 3=16 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) history.prefix_R
  have hr4 : columnSum r V 4=4 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) history.prefix_R
  change [columnSum r V 0,columnSum r V 1,columnSum r V 2,
    columnSum r V 3,columnSum r V 4,columnSum r V 5,columnSum r V 6]=_
  rw [hr0,hr1,hr2,hr3,hr4,hR5,hR6]

#print axioms actual_original_low_seventh_terminal
end Actual196C2BOneLowSeventhTerminalActual
