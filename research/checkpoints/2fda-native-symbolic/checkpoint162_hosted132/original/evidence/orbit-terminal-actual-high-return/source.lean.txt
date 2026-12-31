import P196.Actual196C2BOneOriginalTerminalGrowingHighReturn
import P196.Actual196C2BOneGrowingHighReturnActualFrame

/-! Composition only. Preserve both complete old terminal histories, and attach
SAME actual E -> A -> P -> C frames under their existing selected guards. -/
namespace Actual196C2BOneOriginalTerminalActualHighReturn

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def OneFourSevenFourActualHighReturnHistory
    (t L v : Nat) (d : Nat → Nat) : Prop :=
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

theorem refine_one_four_seven_four_actual_high_return
    (t L v : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hpC : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v])
    (hCback : DecimalDigits.carry (columnSum d L) (L-6)=1)
    (old : OneFourSevenFourGrowingHighReturnHistory t L v d) :
    OneFourSevenFourActualHighReturnHistory t L v d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,
    hlow,hgrowing,hsecond,hreturn⟩ := old
  have hnew : a=0 → b=0 → FirstPHighReturnActualHistory (t-1) H L v p d := by
    intro ha0 hb0
    have hpSix : wordPrefix (columnSum p H) 6=[10,3,4,0,5,11+v] := by
      rcases hcases with hOne | hLow | hAlternate
      · omega
      · exact hLow.2.2.2.2.2.1
      · have hbOne := hAlternate.2.1
        omega
    have htime : (t-1)+1=t := by omega
    have hdNext : Canonical (orbit 196 ((t-1)+1)) d L := by
      simpa only [htime] using hd
    exact refine_first_p_high_return_actual_history (t-1) H L v p d
      (hreturn ha0 hb0) hpactual hdNext hHL hwidth hg hcols hpSix hpC hCback
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,
    hlow,hgrowing,hsecond,hreturn,hnew⟩

theorem one_four_seven_four_actual_high_return_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourActualHighReturnHistory t L v d) :
    OneFourSevenFourGrowingHighReturnHistory t L v d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,
    hlow,hgrowing,hsecond,hreturn,_hnew⟩ := h
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,
    hlow,hgrowing,hsecond,hreturn⟩

def OriginalGrowingActualHighReturnHistory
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
      (j=0 → u=0 → OneFourSevenFourZeroRefinedHistory (t-3) L v a) ∧
      (j=0 → u=0 → OneFourSevenFourSixthZeroHistory (t-3) L v a)
      ∧ (j=0 → u=0 → OneFourSevenFourSixthGrowingHistory (t-3) L v a)
      ∧ (j=0 → u=0 → OneFourSevenFourGrowingSecondBitHistory (t-3) L v a)
    ∧ (j=0 → u=0 → OneFourSevenFourGrowingHighReturnHistory (t-3) L v a)
    ∧ (j=0 → u=0 → OneFourSevenFourActualHighReturnHistory (t-3) L v a)

theorem refine_original_growing_actual_high_return
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingHighReturnHistory t L j u r) :
    OriginalGrowingActualHighReturnHistory t L j u r := by
  obtain ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow,hgrowing,hsecond,hreturn⟩ := old
  have hnew : j=0 → u=0 →
      OneFourSevenFourActualHighReturnHistory (t-3) L v c := by
    intro hj0 hu0
    have hCactual : Canonical (orbit 196 (t-3)) c L := by
      have htime : (t-2)-1=t-3 := by omega
      simpa only [htime] using hCF.1
    have hpC5 : wordPrefix (columnSum c L) 5=[1,4,7,4,5] := by
      simpa only [hu0,Nat.add_zero] using hCp
    have hC5 : columnSum c L 5=7+v := by
      simpa only [hj0,hu0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add] using hCsix
    have hpC6 := congrArg
      (fun xs : List Nat => xs ++ [columnSum c L 5]) hpC5
    change wordPrefix (columnSum c L) 6=[1,4,7,4,5,columnSum c L 5] at hpC6
    rw [hC5] at hpC6
    have hBack : DecimalDigits.carry (columnSum c L) (L-6)=1 := by
      simpa only [hj0,hu0,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add] using hCback6
    exact refine_one_four_seven_four_actual_high_return
      (t-3) L v c hCactual hpC6 hBack (hreturn hj0 hu0)
  exact ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow,hgrowing,hsecond,hreturn,hnew⟩

theorem original_growing_actual_high_return_preserves
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingActualHighReturnHistory t L j u r) :
    OriginalGrowingHighReturnHistory t L j u r := by
  obtain ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow,hgrowing,hsecond,hreturn,_hnew⟩ := h
  exact ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow,hgrowing,hsecond,hreturn⟩

theorem original_growing_actual_high_return_from_sixth_history
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingActualHighReturnHistory t L j u r :=
  refine_original_growing_actual_high_return t L j u r
    (original_growing_high_return_from_sixth_history t L j u r old)

#print axioms refine_one_four_seven_four_actual_high_return
#print axioms one_four_seven_four_actual_high_return_preserves
#print axioms refine_original_growing_actual_high_return
#print axioms original_growing_actual_high_return_preserves
#print axioms original_growing_actual_high_return_from_sixth_history

end Actual196C2BOneOriginalTerminalActualHighReturn
