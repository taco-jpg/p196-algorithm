import Lean
import P196.Actual196C2BOneGrowingEarlier
import P196.Actual196C2BOneJZeroPositiveActualBoundary

/-!
Join the positive actual frame directly to the five-column actual successor data.
The three SAME predecessors are supplied by the current earlier-five theorem.
The terminal state is identified by its canonical value and actual time; its
reverse carry is transported from the retained actual frame by prefix induction.
No historical sixth-history construction or its extra suffix fields are needed.
The canonical identification helper and positive boundary contradiction are
reused from exact accepted modules, with zero independent credit for their proofs.
-/
namespace Actual196C2BOneJZeroPositiveEarlierActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneGrowingEarlier
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroFirstGrowingPositivePorts
open Actual196C2BOneJZeroPositiveBoundaryCoupling

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "earlierCanonicalAccepted%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196C2BOneJZeroPositiveActualBoundary
    (`Actual196C2BOneJZeroPositiveActualBoundary ++ n.getId)))

structure OriginalFifthActualSuccessorHistory
    (t K W : Nat) (s : Nat → Nat) : Prop where
  s_actual : Canonical (orbit 196 (t+7)) s W
  earlier : ∃ r u,
    Canonical (orbit 196 (t+6)) r K ∧ 7≤K ∧ u<2 ∧
    wordPrefix (columnSum r K) 5=[9,14,18,16,4+9*u] ∧
    K+1=W ∧ nextWidth (columnSum r K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum r K) K i=columnSum s W i) ∧
    DecimalDigits.carry (columnSum r K) K=1
  terminal_sixth : columnSum s W 5=7 ∨ columnSum s W 5=8

theorem terminal_cases_actual_fifth_successor_impossible
    (t L N M V K W v : Nat) (e a p c s : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (original : OriginalFifthActualSuccessorHistory t K W s)
    (hv : v=0)
    (hc : (columnSum c V 6=9 ∧
        (columnSum c V 7=10 ∨ columnSum c V 7=11)) ∨
      columnSum c V 6=10) : False := by
  obtain ⟨r,u,hRactual,hK7,hu,hRp,hKW,_hRwidth,hRS,hRmode⟩ := original.earlier
  have old := actual_bone_growing_earlier_history (t+6) K 0 u r
    hK7 (by decide) hu hRactual
    (by simpa only [Nat.add_zero] using hRp)
  obtain ⟨_hRactual',_hK7',_hj,_hu',_hRp',_ht,
    d,b,terminal,hDRstep,hBDstep,hCBstep,
    hDp,hBp,hCp,_hDlo,_hBlo,_hClo,_hDback,_hBback,_hCback5⟩ := old
  have htime : t+6-2-1=t+3 := by omega
  have hterminal : Canonical (orbit 196 (t+3)) terminal K := by
    simpa only [htime] using hCBstep.1
  obtain ⟨hKV,hcolumns⟩ :=
    (earlierCanonicalAccepted% same_canonical_columns)
      (orbit 196 (t+3)) K V terminal c hterminal actual.c_actual
  subst K
  have hV8 : 8≤V := by
    have hL : 8≤L := actual.previous.2.1
    have hLN := actual.width_EA
    have hNM := actual.width_AP
    have hMV := actual.width_PC
    omega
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
  have hterminalPrefix :
      wordPrefix (columnSum terminal V) 6=[1,4,7,4,5,7] := by
    change [columnSum terminal V 0,columnSum terminal V 1,columnSum terminal V 2,
      columnSum terminal V 3,columnSum terminal V 4,columnSum terminal V 5]=_
    rw [hcolumns 0 (by omega),hcolumns 1 (by omega),hcolumns 2 (by omega),
      hcolumns 3 (by omega),hcolumns 4 (by omega),hcolumns 5 (by omega)]
    exact hcurrent
  have hcarry : ∀ i, i≤V →
      DecimalDigits.carry (columnSum terminal V) i=
        DecimalDigits.carry (columnSum c V) i := by
    intro i
    induction i with
    | zero => intro _hi; rfl
    | succ i ih =>
      intro hi
      change (columnSum terminal V i+
          DecimalDigits.carry (columnSum terminal V) i)/10=
        (columnSum c V i+DecimalDigits.carry (columnSum c V) i)/10
      rw [hcolumns i (by omega),ih (by omega)]
  have hterminalBack : DecimalDigits.carry (columnSum terminal V) (V-6)=1 := by
    rw [hcarry (V-6) (Nat.sub_le V 6)]
    exact actual.back_C_six
  rcases hDRstep with ⟨hDactual,_hDsame,_hDwidth,hDR,hDmode,_hRp4,_hDp4,_hDrelation⟩
  rcases hBDstep with ⟨hBactual,_hBsame,_hBwidth,hBD,hBmode,_hDp4',_hBp4,_hBrelation⟩
  rcases hCBstep with ⟨_hCactual,_hCsame,_hCwidth,hCB,hCmode,_hBp4',_hCp4,_hCrelation⟩
  have hsuccessors : OriginalJZeroSuccessorFrame V W
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W) := {
    width := hV8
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
    prefix_R := by simpa only [Nat.mul_zero,Nat.add_zero] using hRp
    back_C_six := hterminalBack
    terminal_sixth := original.terminal_sixth
  }
  have hsame6 := hcolumns 6 (by omega)
  have hsame7 := hcolumns 7 (by omega)
  have hterminalCases :
      (columnSum terminal V 6=9 ∧
        (columnSum terminal V 7=10 ∨ columnSum terminal V 7=11)) ∨
      columnSum terminal V 6=10 := by
    rw [hsame6,hsame7]
    exact hc
  exact positive_terminal_successor_contradiction V W
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W) hsuccessors hterminalCases

theorem first_growing_positive_actual_fifth_successor_impossible
    (t L N M V K W v : Nat)
    (e a p c s I H G F : Nat → Nat)
    (actual : FirstGrowingActualFrame t L N M V v e a p c)
    (positive : FirstGrowingPositivePortFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (original : OriginalFifthActualSuccessorHistory t K W s) : False := by
  exact terminal_cases_actual_fifth_successor_impossible
    t L N M V K W v e a p c s actual original positive.selected_zero
    (first_growing_positive_terminal_cases L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V) positive)

#print axioms terminal_cases_actual_fifth_successor_impossible
#print axioms first_growing_positive_actual_fifth_successor_impossible

end Actual196C2BOneJZeroPositiveEarlierActual
