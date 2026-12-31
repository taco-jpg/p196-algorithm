import P196.Actual196C2BOneTerminalIncomingCore
import P196.Actual196C2BOneJZeroFirstZeroRestriction
import P196.Actual196TenThreeFourZeroHighSixthGrowingHistory

/-!
Refine the SAME u=0 terminal predecessor. The complete earlier growing
record is retained, including all lower and reverse carries and the final
independent port. The first-one alternative stays open. At first bit zero,
the accepted restriction leaves exactly the two displayed P rows; only
the first row receives its actual growing-predecessor history here.
-/
namespace Actual196C2BOneTerminalZeroIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourteenSourceEighteenZeroReturn
open Actual196C2BOneTerminalIncomingCore
open Actual196C2BOneJZeroFirstZeroRestriction
open Actual196TenThreeFourZeroHighSixthGrowingHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def TerminalZeroIncomingCases
    (t H v : Nat) (p : Nat → Nat) (a b c n k : Nat) : Prop :=
  a=1 ∨
  (a=0 ∧ b=0 ∧ c=0 ∧ n=0 ∧ k=1 ∧
    wordPrefix (columnSum p H) 6=[10,3,4,0,5,11+v] ∧
    FirstPHighSixthGrowingHistory t H v p) ∨
  (a=0 ∧ b=1 ∧ c=1 ∧ n=1 ∧ k=0 ∧
    wordPrefix (columnSum p H) 6=[10,3,13,9,14,2+v])

def OneFourSevenFourZeroRefinedHistory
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
    TerminalZeroIncomingCases (t-1) H v p a b c n k

theorem refine_one_four_seven_four_zero_history
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (old : OneFourSevenFourGrowingHistory t L 0 (7+v) d) :
    OneFourSevenFourZeroRefinedHistory t L v d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero⟩ := old
  have hsub : 7+v-5=2+v := by omega
  have hp : wordPrefix (columnSum p H) 6=
      [10,3+9*a,4+9*b,9*c,5+9*n,2+v+9*k] := by
    simpa only [Nat.add_zero,hsub] using hprefix
  have hcases : TerminalZeroIncomingCases (t-1) H v p a b c n k := by
    by_cases ha0 : a=0
    · have hp0 : wordPrefix (columnSum p H) 6=
          [10,3,4+9*b,9*c,5+0+9*n,2+2*0+v+9*k] := by
        simpa only [ha0,Nat.mul_zero,Nat.add_zero] using hp
      have hremaining := actual_first_zero_terminal_bits
        (t-1) H 0 v b c n k p hH (by decide) hv hb hc hn hk
        hcb hcn hpactual hp0
      rcases hremaining with ⟨_hu,hb0,hc0,hn0,hk1⟩ |
        ⟨_hu,hb1,hc1,hn1,hk0⟩ | ⟨hbad,_⟩ | ⟨hbad,_⟩
      · have hend : 2+v+9=11+v := by omega
        have hfirst : wordPrefix (columnSum p H) 6=
            [10,3,4,0,5,11+v] := by
          simpa only [ha0,hb0,hc0,hn0,hk1,Nat.mul_zero,Nat.mul_one,
            Nat.add_zero,hend] using hp
        have hearlier := actual_ten_three_four_zero_high_sixth_growing_history
          (t-1) H v p (by omega) hv hpactual hfirst
        exact Or.inr (Or.inl ⟨ha0,hb0,hc0,hn0,hk1,hfirst,hearlier⟩)
      · have hsecond : wordPrefix (columnSum p H) 6=
            [10,3,13,9,14,2+v] := by
          simpa only [ha0,hb1,hc1,hn1,hk0,Nat.mul_zero,Nat.mul_one,
            Nat.add_zero,Nat.reduceAdd] using hp
        exact Or.inr (Or.inr ⟨ha0,hb1,hc1,hn1,hk0,hsecond⟩)
      · omega
      · omega
    · exact Or.inl (by omega)
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,hcases⟩

theorem zero_refined_history_preserves_terminal_history
    (t L v : Nat) (d : Nat → Nat)
    (h : OneFourSevenFourZeroRefinedHistory t L v d) :
    OneFourSevenFourGrowingHistory t L 0 (7+v) d := by
  obtain ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hp,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero,_hcases⟩ := h
  have hsub : 7+v-5=2+v := by omega
  have hprefix : wordPrefix (columnSum p H) 6=
      [10,3+9*a,4+9*b,9*c,5+0+9*n,(7+v)-(5+0)+9*k] := by
    simpa only [Nat.add_zero,hsub] using hp
  exact ⟨p,H,a,b,c,n,k,m,hpactual,hH,ht,hHL,hwidth,hcols,hg,
    ha,hb,hc,hn,hk,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hcb,hcn,hnzero⟩

theorem actual_one_four_seven_four_zero_refined_history
    (t L v : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[1,4,7,4,5,7+v]) :
    OneFourSevenFourZeroRefinedHistory t L v d := by
  have hold := actual_one_four_seven_four_growing_history
    t L 0 (7+v) d (by omega) (by decide) (by omega) hd hp
  exact refine_one_four_seven_four_zero_history t L v d hL hv hold

#print axioms refine_one_four_seven_four_zero_history
#print axioms zero_refined_history_preserves_terminal_history
#print axioms actual_one_four_seven_four_zero_refined_history

end Actual196C2BOneTerminalZeroIncoming
