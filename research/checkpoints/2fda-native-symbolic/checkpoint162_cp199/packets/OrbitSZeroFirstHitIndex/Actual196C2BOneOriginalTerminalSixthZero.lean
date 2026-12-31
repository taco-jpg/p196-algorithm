import P196.Actual196C2BOneOriginalTerminalIncoming
import P196.Actual196NineThirteenNineSixthZero

/-!
Refine the SAME actual terminal and original sixth-history witnesses.
The full earlier records remain literally present. Only the first P row
gains its complete same-predecessor record with the retained sixth bit zero.
The first-one arm and the alternate first-zero P row remain explicit.
This is composition only, with no new original hypothesis.
-/
namespace Actual196C2BOneOriginalTerminalSixthZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneTerminalZeroIncoming
open Actual196C2BOneJZeroPositiveActualBoundary
open Actual196C2BOneOriginalTerminalIncoming
open Actual196NineThirteenNineSixthZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def OneFourSevenFourSixthZeroHistory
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

theorem refine_one_four_seven_four_sixth_zero
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : OneFourSevenFourZeroRefinedHistory t L v d) :
    OneFourSevenFourSixthZeroHistory t L v d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases⟩ := old
  have hlow : a=0 → b=0 → FirstPHighSixthZeroHistory (t-1) H v p := by
    intro ha0 hb0
    rcases hcases with ha1 |
      ⟨_ha0,_hb0,_hc0,_hn0,_hk1,hfirst,hfirstGrowing⟩ |
      ⟨_ha0,hb1,_rest⟩
    · omega
    · have hH7 : 7≤H := by
        obtain ⟨_q,M,_hq,hM,_hage,hstep,_rest⟩ := hfirstGrowing
        omega
      exact actual_ten_three_four_zero_sixth_zero
        (t-1) H v p hH7 hv hpactual hfirst
    · omega
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,hlow⟩

theorem one_four_seven_four_sixth_zero_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourSixthZeroHistory t L v d) :
    OneFourSevenFourZeroRefinedHistory t L v d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases,_hlow⟩ := h
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases⟩

theorem actual_one_four_seven_four_sixth_zero
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    OneFourSevenFourSixthZeroHistory t L v d :=
  refine_one_four_seven_four_sixth_zero t L v d hv
    (actual_one_four_seven_four_zero_refined_history t L v d hL hv hd hp)

def OriginalGrowingSixthZeroHistory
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

theorem refine_original_growing_sixth_zero
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingTerminalIncomingHistory t L j u r) :
    OriginalGrowingSixthZeroHistory t L j u r := by
  obtain ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal⟩ := old
  have hlow : j=0 → u=0 →
      OneFourSevenFourSixthZeroHistory (t-3) L v c := by
    intro hj0 hu0
    exact refine_one_four_seven_four_sixth_zero
      (t-3) L v c hv (hterminal hj0 hu0)
  exact ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,hlow⟩

theorem original_growing_sixth_zero_preserves
    (t L j u : Nat) (r : Nat → Nat)
    (h : OriginalGrowingSixthZeroHistory t L j u r) :
    OriginalGrowingTerminalIncomingHistory t L j u r := by
  obtain ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal,_hlow⟩ := h
  exact ⟨hRactual,hL,hj,hu,hRp,ht,e,f,c,hER,hFE,hCF,hEp,hFp,hCp,
    hElo,hFlo,hClo,hEback,hFback,hCback,hL11,v,hv,hRback5,hRlo6,
    hCsix,hCback6,hClo6,hterminal⟩

theorem original_growing_sixth_zero_from_sixth_history
    (t L j u : Nat) (r : Nat → Nat)
    (old : OriginalGrowingSixthHistory t L j u r) :
    OriginalGrowingSixthZeroHistory t L j u r :=
  refine_original_growing_sixth_zero t L j u r
    (refine_original_growing_terminal_incoming t L j u r old)

#print axioms refine_one_four_seven_four_sixth_zero
#print axioms one_four_seven_four_sixth_zero_preserves
#print axioms actual_one_four_seven_four_sixth_zero
#print axioms refine_original_growing_sixth_zero
#print axioms original_growing_sixth_zero_preserves
#print axioms original_growing_sixth_zero_from_sixth_history

end Actual196C2BOneOriginalTerminalSixthZero
