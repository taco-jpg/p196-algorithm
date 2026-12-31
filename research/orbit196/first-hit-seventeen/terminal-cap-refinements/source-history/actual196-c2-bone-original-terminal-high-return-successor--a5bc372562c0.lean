import P196.Actual196C2BOneOriginalTerminalActualHighReturn
import P196.Actual196C2BOneGrowingHighReturnOriginalSuccessor

/-! Preserve each complete old terminal tuple and attach the original SAME S.
Only existing j=0,u=0 and inner a=0,b=0 guards select the joined frame. -/
namespace Actual196C2BOneOriginalTerminalHighReturnSuccessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneTerminalZeroIncoming
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneOriginalTerminalIncoming
open Actual196NineThirteenNineSixthZero
open Actual196C2BOneOriginalTerminalSixthZero
open Actual196NineThirteenNineZeroSixthGrowingAttachment
open Actual196C2BOneOriginalTerminalSixthGrowing
open Actual196NineThirteenNineGrowingSecondBitAttachment
open Actual196C2BOneOriginalTerminalGrowingSecondBit
open Actual196NineThirteenNineGrowingHighReturnAttachment
open Actual196C2BOneOriginalTerminalGrowingHighReturn
open Actual196C2BOneGrowingHighReturnActualFrame
open Actual196C2BOneOriginalTerminalActualHighReturn
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def OneFourSevenFourActualSuccessorHistory
    (t L R W v : Nat) (d s : Nat → Nat) : Prop :=
  ∃ p H a b c n k m,
    Canonical (orbit 196 (t-1)) p H ∧ 6≤H ∧ t-1<t ∧ H+1=L ∧
    nextWidth (columnSum p H) H=L ∧
    (∀ i, i<L → nextColumns (columnSum p H) H i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum p H) H=1 ∧
    a<2 ∧ b<2 ∧ c<2 ∧ n<2 ∧ k<2 ∧ m<2 ∧
    wordPrefix (columnSum p H) 6=
      [10,3+9*a,4+9*b,9*c,5+9*n,2+v+9*k] ∧
    DecimalDigits.carry (columnSum p H) 1=1 ∧
    DecimalDigits.carry (columnSum p H) 2=a ∧
    DecimalDigits.carry (columnSum p H) 3=b ∧
    DecimalDigits.carry (columnSum p H) 4=c ∧
    DecimalDigits.carry (columnSum p H) 5=n ∧
    DecimalDigits.carry (columnSum p H) 6=k ∧
    DecimalDigits.carry (columnSum p H) (H-1)=a ∧
    DecimalDigits.carry (columnSum p H) (H-2)=b ∧
    DecimalDigits.carry (columnSum p H) (H-3)=c ∧
    DecimalDigits.carry (columnSum p H) (H-4)=n ∧
    DecimalDigits.carry (columnSum p H) (H-5)=k ∧
    DecimalDigits.carry (columnSum p H) (H-6)=m ∧
    SevenColumn.carry (columnSum p H 5) m=k ∧
    c≤b ∧ c≤n ∧ (a=0 → b=0 → c=0 → n=0) ∧
    TerminalZeroIncomingCases (t-1) H v p a b c n k ∧
    (a=0 → b=0 → FirstPHighSixthZeroHistory (t-1) H v p)
    ∧ (a=0 → b=0 → FirstPHighSixthZeroGrowingHistory (t-1) H v p)
    ∧ (a=0 → b=0 → FirstPHighSixthGrowingSecondBitHistory (t-1) H v p)
    ∧ (a=0 → b=0 → FirstPHighSixthGrowingHighReturnHistory (t-1) H v p)
    ∧ (a=0 → b=0 → FirstPHighReturnActualHistory (t-1) H L v p d)
    ∧ (a=0 → b=0 →
      FirstPHighReturnOriginalSuccessorHistory (t-1) H L R W v p d s)

theorem refine_one_four_seven_four_actual_successor
    (t L R W v : Nat) (d s : Nat → Nat)
    (old : OneFourSevenFourActualHighReturnHistory t L v d)
    (hsuccessor : ∀ tau, t+4=tau+7 →
      OriginalFifthActualSuccessorHistory tau R W s) :
    OneFourSevenFourActualSuccessorHistory t L R W v d s := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,
    hlow,hgrowing,hsecond,hreturn,hactual⟩ := old
  have hnew : a=0 → b=0 →
      FirstPHighReturnOriginalSuccessorHistory (t-1) H L R W v p d s := by
    intro ha0 hb0
    apply refine_first_p_high_return_original_successor
      (t-1) H L R W v p d s (hactual ha0 hb0)
    intro tau htime
    apply hsuccessor tau
    omega
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,
    hlow,hgrowing,hsecond,hreturn,hactual,hnew⟩

theorem one_four_seven_four_actual_successor_preserves
    (t L R W v : Nat) (d s : Nat → Nat)
    (h : OneFourSevenFourActualSuccessorHistory t L R W v d s) :
    OneFourSevenFourActualHighReturnHistory t L v d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,
    hlow,hgrowing,hsecond,hreturn,hactual,_hnew⟩ := h
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,
    hlow,hgrowing,hsecond,hreturn,hactual⟩

def OriginalGrowingActualSuccessorHistory
    (t L W j u : Nat) (d s : Nat → Nat) : Prop :=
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
      (j=0 → u=0 → OneFourSevenFourZeroRefinedHistory (t-3) L v a) ∧
      (j=0 → u=0 → OneFourSevenFourSixthZeroHistory (t-3) L v a)
      ∧ (j=0 → u=0 → OneFourSevenFourSixthGrowingHistory (t-3) L v a)
      ∧ (j=0 → u=0 → OneFourSevenFourGrowingSecondBitHistory (t-3) L v a)
    ∧ (j=0 → u=0 → OneFourSevenFourGrowingHighReturnHistory (t-3) L v a)
    ∧ (j=0 → u=0 → OneFourSevenFourActualHighReturnHistory (t-3) L v a)
    ∧ (j=0 → u=0 →
      OneFourSevenFourActualSuccessorHistory (t-3) L L W v a s)

theorem refine_original_growing_actual_successor
    (t L W j u : Nat) (r s : Nat → Nat)
    (old : OriginalGrowingActualHighReturnHistory t L j u r)
    (hsuccessor : ∀ tau, t+1=tau+7 →
      OriginalFifthActualSuccessorHistory tau L W s) :
    OriginalGrowingActualSuccessorHistory t L W j u r s := by
  obtain ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow,hgrowing,hsecond,hreturn,hactual⟩ := old
  have hnew : j=0 → u=0 →
      OneFourSevenFourActualSuccessorHistory (t-3) L L W v c s := by
    intro hj0 hu0
    apply refine_one_four_seven_four_actual_successor
      (t-3) L L W v c s (hactual hj0 hu0)
    intro tau htime
    apply hsuccessor tau
    omega
  exact ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow,hgrowing,hsecond,hreturn,hactual,hnew⟩

theorem original_growing_actual_successor_preserves
    (t L W j u : Nat) (r s : Nat → Nat)
    (h : OriginalGrowingActualSuccessorHistory t L W j u r s) :
    OriginalGrowingActualHighReturnHistory t L j u r := by
  obtain ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow,hgrowing,hsecond,hreturn,hactual,_hnew⟩ := h
  exact ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow,hgrowing,hsecond,hreturn,hactual⟩

#print axioms refine_one_four_seven_four_actual_successor
#print axioms one_four_seven_four_actual_successor_preserves
#print axioms refine_original_growing_actual_successor
#print axioms original_growing_actual_successor_preserves

end Actual196C2BOneOriginalTerminalHighReturnSuccessor
