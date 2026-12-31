import Lean
import P196.Actual196C2BOneJZeroEarlierActualSixth
import P196.Actual196C2BOneJZeroPositiveEarlierActual

/-!
Expose the original successor chain for the SAME actual terminal C.
The accepted canonical-column identification and earlier-five-to-sixth
refinement are reused, without copying the old carry induction.
All original widths, actual times, full maps, modes and terminal guards remain.
This is a generic attachment, not an unconditional first-hit entrance.
-/
namespace Actual196C2BOneSameCOriginalSuccessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneGrowingEarlier
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveBoundaryCoupling
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneJZeroEarlierActualSixth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sameCOriginalAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroPositiveActualBoundary
    (`Actual196C2BOneJZeroPositiveActualBoundary ++ n.getId)))

def SameCOriginalSuccessorFrame
    (t V W : Nat) (c s : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t+7)) s W ∧
  ∃ terminal b d r : Nat → Nat,
    Canonical (orbit 196 (t+3)) terminal V ∧
    Canonical (orbit 196 (t+4)) b V ∧
    Canonical (orbit 196 (t+5)) d V ∧
    Canonical (orbit 196 (t+6)) r V ∧
    (∀ i, i<V → columnSum terminal V i=columnSum c V i) ∧
    OriginalJZeroSuccessorFrame V W
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W)

theorem refine_original_fifth_to_sixth_history
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s) :
    OriginalActualSuccessorHistory t K W s := by
  obtain ⟨r,u,hRactual,hK7,hu,hRp,hKW,hRwidth,hRS,hRmode⟩ := original.earlier
  have old := actual_bone_growing_earlier_history (t+6) K 0 u r
    hK7 (by decide) hu hRactual
    (by simpa only [Nat.add_zero] using hRp)
  have oldCopy := old
  obtain ⟨_hRactual',_hK7',_hj,_hu',_hRp',_ht,
    _d,_b,terminal,_hDRstep,_hBDstep,hCBstep,
    _hDp,_hBp,hCp,_hDlo,_hBlo,_hClo,_hDback,_hBback,_hCback5⟩ := oldCopy
  have htime : t+6-2-1=t+3 := by omega
  have hterminal : Canonical (orbit 196 (t+3)) terminal K := by
    simpa only [htime] using hCBstep.1
  obtain ⟨hKV,hcolumns⟩ :=
    (sameCOriginalAccepted% same_canonical_columns)
      (orbit 196 (t+3)) K V terminal c hterminal actual.c_actual
  subst K
  have hterminal4 : columnSum terminal V 4=5+u :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hCp
  have hc4 : columnSum c V 4=5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) actual.prefix_C
  have hu0 : u=0 := by
    have hsame := hcolumns 4 (by omega)
    omega
  subst u
  have hsix := jzero_uzero_earlier_fifth_to_sixth (t+6) V W r s
    old hKW hRS hRmode original.terminal_sixth
  exact {
    s_actual := original.s_actual
    earlier := ⟨r,0,hsix,hKW,hRwidth,hRS,hRmode⟩
    terminal_sixth := original.terminal_sixth
  }

theorem original_sixth_same_c_successor_frame
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalActualSuccessorHistory t K W s)
    (hv : v=0) :
    K=V ∧ SameCOriginalSuccessorFrame t V W c s := by
  obtain ⟨r,u,old,hKW,_hRwidth,hRS,hRmode⟩ := original.earlier
  obtain ⟨hRactual,_hK7,_hj,_hu,hRp,_ht,d,b,terminal,hDRstep,hBDstep,hCBstep,
    hDp,hBp,hCp,_hDlo,_hBlo,_hClo,_hDback,_hBback,_hCback5,
    hK11,_z,_hz,_hRback5,_hRlo6,_hCsix,hCback6,_hClo6⟩ := old
  have htime : t+6-2-1=t+3 := by omega
  have hterminal : Canonical (orbit 196 (t+3)) terminal K := by
    simpa only [htime] using hCBstep.1
  obtain ⟨hKV,hcolumns⟩ :=
    (sameCOriginalAccepted% same_canonical_columns)
      (orbit 196 (t+3)) K V terminal c hterminal actual.c_actual
  refine ⟨hKV,?_⟩
  subst K
  have hterminal4 : columnSum terminal V 4=5+u :=
    congrArg (fun xs : List Nat => xs.getD 4 0) hCp
  have hc4 : columnSum c V 4=5 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) actual.prefix_C
  have hu0 : u=0 := by
    have hsame := hcolumns 4 (by omega)
    omega
  subst u
  have hcurrent : wordPrefix (columnSum c V) 6=[1,4,7,4,5,7] := by
    simpa only [hv,Nat.add_zero] using actual.prefix_C
  have hterminalPrefix : wordPrefix (columnSum terminal V) 6=[1,4,7,4,5,7] := by
    change [columnSum terminal V 0,columnSum terminal V 1,columnSum terminal V 2,
      columnSum terminal V 3,columnSum terminal V 4,columnSum terminal V 5]=_
    rw [hcolumns 0 (by omega),hcolumns 1 (by omega),hcolumns 2 (by omega),
      hcolumns 3 (by omega),hcolumns 4 (by omega),hcolumns 5 (by omega)]
    exact hcurrent
  rcases hDRstep with ⟨hDactual,_hDsame,_hDwidth,hDR,hDmode,_hRp4,_hDp4,_hDrelation⟩
  rcases hBDstep with ⟨hBactual,_hBsame,_hBwidth,hBD,hBmode,_hDp4',_hBp4,_hBrelation⟩
  rcases hCBstep with ⟨_hCactual,_hCsame,_hCwidth,hCB,hCmode,_hBp4',_hCp4,_hCrelation⟩
  have hsuccessors : OriginalJZeroSuccessorFrame V W
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W) := {
    width := by omega
    width_RS := hKW
    admissible_C := canonical_admissible _ _ _ hterminal
    admissible_B := canonical_admissible _ _ _ hBactual
    admissible_D := canonical_admissible _ _ _ hDactual
    admissible_R := canonical_admissible _ _ _ hRactual
    admissible_S := canonical_admissible _ _ _ original.s_actual
    mode_C := hCmode
    mode_B := hBmode
    mode_D := hDmode
    mode_R := hRmode
    map_CB := hCB
    map_BD := hBD
    map_DR := hDR
    map_RS := hRS
    prefix_C := hterminalPrefix
    prefix_B := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero,Nat.sub_zero]
        using hBp
    prefix_D := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero,Nat.sub_zero]
        using hDp
    prefix_R := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero] using hRp
    back_C_six := by
      simpa only [Nat.zero_add,Nat.add_zero,Nat.zero_mul,Nat.mul_zero] using hCback6
    terminal_sixth := original.terminal_sixth
  }
  have hBtime : t+6-1-1=t+4 := by omega
  have hDtime : t+6-1=t+5 := by omega
  refine ⟨original.s_actual,terminal,b,d,r,hterminal,?_,?_,hRactual,hcolumns,hsuccessors⟩
  · simpa only [hBtime] using hBactual
  · simpa only [hDtime] using hDactual

theorem original_fifth_same_c_successor_frame
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0) :
    K=V ∧ SameCOriginalSuccessorFrame t V W c s := by
  exact original_sixth_same_c_successor_frame t L N M V K W v e a p c s
    actual (refine_original_fifth_to_sixth_history
      t L N M V K W v e a p c s actual original) hv

#print axioms refine_original_fifth_to_sixth_history
#print axioms original_sixth_same_c_successor_frame
#print axioms original_fifth_same_c_successor_frame
end Actual196C2BOneSameCOriginalSuccessor
