import P196.Actual196TenThreeFourZeroHighSixthEarlier
import P196.Actual196NineThirteenNineTailHistory

/-!
The complete old first-P/A history is retained literally inside the same
a,K,s,m witnesses. Its incoming A history gains the conditional fourth-nine
tail record. No original entrance, age, width, carry or mode is added.
Both s values and both original incoming modes remain explicit.
This is a composition-only original-history refinement.
-/
namespace Actual196TenThreeFourZeroTailHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196TenThreeFourZeroHighSixthHighBit
open Actual196NineThirteenNineHighSixthEarlier
open Actual196TenThreeFourZeroHighSixthEarlier
open Actual196NineThirteenNineTailHistory

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstPHighSixthTailHistory
    (t L v : Nat) (d : Nat → Nat) : Prop :=
  ∃ a K,
    Canonical (orbit 196 (t-1)) a K ∧ 6≤K ∧ t-1<t ∧ K+1=L ∧
    nextWidth (columnSum a K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum a K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum a K) K=1 ∧
    FirstPHighSixthFrame K v (columnSum a K) ∧
    ∃ s m,
      s<2 ∧ m<2 ∧
      wordPrefix (columnSum a K) 6=[9,13,9,9,14,6+v+9*s] ∧
      DecimalDigits.carry (columnSum a K) 1=0 ∧
      DecimalDigits.carry (columnSum a K) 2=1 ∧
      DecimalDigits.carry (columnSum a K) 3=1 ∧
      DecimalDigits.carry (columnSum a K) 4=1 ∧
      DecimalDigits.carry (columnSum a K) 5=1 ∧
      DecimalDigits.carry (columnSum a K) 6=s ∧
      DecimalDigits.carry (columnSum a K) (K-1)=1 ∧
      DecimalDigits.carry (columnSum a K) (K-2)=1 ∧
      DecimalDigits.carry (columnSum a K) (K-3)=1 ∧
      DecimalDigits.carry (columnSum a K) (K-4)=1 ∧
      DecimalDigits.carry (columnSum a K) (K-5)=s ∧
      DecimalDigits.carry (columnSum a K) (K-6)=m ∧
      SevenColumn.carry (columnSum a K 5) m=s ∧
      NineThirteenNineIncomingHistory (t-1) K v s a ∧
      NineThirteenNineHighBitHistory (t-1) K v s a ∧
      NineThirteenNineHighSixthEarlierHistory (t-1) K v s a ∧
      NineThirteenNineTailHistory (t-1) K v s a

theorem refine_first_p_high_sixth_tail
    (t L v : Nat) (d : Nat → Nat)
    (old : FirstPHighSixthHighBitEarlierHistory t L v d) :
    FirstPHighSixthTailHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier⟩ := old
  have htail := refine_nine_thirteen_nine_tail (t-1) K v s a hearlier
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier,htail⟩

theorem first_p_high_sixth_tail_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthTailHistory t L v d) :
    FirstPHighSixthHighBitEarlierHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier,_tail⟩ := h
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier⟩

theorem actual_ten_three_four_zero_tail
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthTailHistory t L v d :=
  refine_first_p_high_sixth_tail t L v d
    (actual_ten_three_four_zero_high_sixth_earlier t L v d hL hv hd hp)

#print axioms refine_first_p_high_sixth_tail
#print axioms first_p_high_sixth_tail_preserves
#print axioms actual_ten_three_four_zero_tail

end Actual196TenThreeFourZeroTailHistory
