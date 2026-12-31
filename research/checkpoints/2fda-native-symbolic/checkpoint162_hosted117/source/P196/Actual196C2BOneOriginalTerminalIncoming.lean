import P196.Actual196C2BOneJZeroPositiveActualBoundary
import P196.Actual196C2BOneTerminalZeroIncoming

/-!
Append the actual terminal incoming refinement to the complete original
sixth-history record. Every old canonical witness, time, width, prefix,
mode and carry is retained literally. Only the j=0/u=0 implication is
added. The first-one terminal arm and the alternate first-zero P row
remain explicit; this is not a whole original-branch exclusion.
-/
namespace Actual196C2BOneOriginalTerminalIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneTerminalZeroIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def OriginalGrowingTerminalIncomingHistory
    (t L j u : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 7≤L ∧ j<2 ∧ u<2 ∧
  wordPrefix (columnSum d L) 5=[9,14,18,16,4+j+9*u] ∧ 3≤t ∧
  ∃ e f a,
    SameNongrowingFourStep t L d e L [9,14,18,16] [4,17,8,18] ∧
    SameNongrowingFourStep (t-1) L e f L [4,17,8,18] [2,8,14,8] ∧
    SameNongrowingFourStep (t-2) L f a L [2,8,14,8] [1,4,7,4] ∧
    wordPrefix (columnSum e L) 5=[4,17,8,18,1+j+5*u-j*u] ∧
    wordPrefix (columnSum f L) 5=[2,8,14,8,10+j+3*u-j*u] ∧
    wordPrefix (columnSum a L) 5=[1,4,7,4,5+u] ∧
    DecimalDigits.carry (columnSum e L) 5=0 ∧
    DecimalDigits.carry (columnSum f L) 5=1 ∧
    DecimalDigits.carry (columnSum a L) 5=0 ∧
    DecimalDigits.carry (columnSum e L) (L-5)+j+u=1+2*j*u ∧
    DecimalDigits.carry (columnSum f L) (L-5)+j+u=1+j*u ∧
    DecimalDigits.carry (columnSum a L) (L-5)+j*u=j+u ∧
    11≤L ∧ ∃ v, v<2 ∧
      DecimalDigits.carry (columnSum d L) (L-5)=v ∧
      DecimalDigits.carry (columnSum d L) 6=v ∧
      columnSum a L 5+j*u=7+3*j+3*u+v ∧
      DecimalDigits.carry (columnSum a L) (L-6)+j+u=1+2*j*u ∧
      DecimalDigits.carry (columnSum a L) 6+j*u=j+u ∧
      (j=0 → u=0 → OneFourSevenFourZeroRefinedHistory (t-3) L v a)

theorem refine_original_growing_terminal_incoming
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingTerminalIncomingHistory t L j u r := by
  obtain ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6⟩ := old
  have hterminal : j=0 → u=0 →
      OneFourSevenFourZeroRefinedHistory (t-3) L v c := by
    intro hj0 hu0
    have htime : t-2-1=t-3 := by omega
    have hCactual : Canonical (orbit 196 (t-3)) c L := by
      simpa only [htime] using hCF.1
    have hC0 : columnSum c L 0=1 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) hCp
    have hC1 : columnSum c L 1=4 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) hCp
    have hC2 : columnSum c L 2=7 :=
      congrArg (fun xs : List Nat => xs.getD 2 0) hCp
    have hC3 : columnSum c L 3=4 :=
      congrArg (fun xs : List Nat => xs.getD 3 0) hCp
    have hC4 : columnSum c L 4=5 := by
      have h := congrArg (fun xs : List Nat => xs.getD 4 0) hCp
      simpa only [hu0,Nat.add_zero] using h
    have hC5 : columnSum c L 5=7+v := by
      simpa only [hj0,hu0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using hCsix
    have hprefix : wordPrefix (columnSum c L) 6=[1,4,7,4,5,7+v] := by
      change [columnSum c L 0,columnSum c L 1,columnSum c L 2,
        columnSum c L 3,columnSum c L 4,columnSum c L 5]=_
      rw [hC0,hC1,hC2,hC3,hC4,hC5]
    exact actual_one_four_seven_four_zero_refined_history
      (t-3) L v c (by omega) hv hCactual hprefix
  exact ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal⟩

theorem original_terminal_incoming_preserves_sixth_history
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingTerminalIncomingHistory t L j u r) :
    OriginalGrowingSixthHistory t L j u r := by
  obtain ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,_hterminal⟩ := h
  exact ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6⟩

#print axioms refine_original_growing_terminal_incoming
#print axioms original_terminal_incoming_preserves_sixth_history

end Actual196C2BOneOriginalTerminalIncoming
