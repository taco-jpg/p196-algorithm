import P196.Actual196NineThirteenNineSixthZero
import P196.Actual196NineThirteenNineZeroSixthGrowing

/-! Same-witness attachment only. The complete earlier first-P tuple is retained;
the new nongrowing obstruction is supplied by the imported current source. -/
namespace Actual196NineThirteenNineZeroSixthGrowingAttachment

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196NineThirteenNineHighSixthEarlier
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196TenThreeFourZeroHighSixthHighBit
open Actual196TenThreeFourZeroHighSixthEarlier
open Actual196NineThirteenNineSixthZero
open Actual196NineThirteenNineZeroSixthEarlier
open Actual196NineThirteenNineZeroSixthGrowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def FirstPHighSixthZeroGrowingHistory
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
      s=0
      ∧ NineThirteenNineZeroSixthGrowingHistory (t-1) K v s a

theorem refine_first_p_high_sixth_growing
    (t L v : Nat) (d : Nat → Nat) (hv : v<2)
    (old : FirstPHighSixthZeroHistory t L v d) :
    FirstPHighSixthZeroGrowingHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier,hs0⟩ := old
  have hzero := actual_nine_thirteen_nine_zero_sixth_earlier
    (t-1) K v s a hK hv hs ha hprefix
  have hgrowing := refine_nine_thirteen_nine_zero_sixth_growing
    (t-1) K v s a hs0 hzero
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier,hs0,hgrowing⟩

theorem first_p_high_sixth_growing_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthZeroGrowingHistory t L v d) :
    FirstPHighSixthZeroHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier,hs0,_hgrowing⟩ := h
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier,hs0⟩

theorem actual_ten_three_four_zero_sixth_growing
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthZeroGrowingHistory t L v d :=
  refine_first_p_high_sixth_growing t L v d hv
    (actual_ten_three_four_zero_sixth_zero t L v d hL hv hd hp)

#print axioms refine_first_p_high_sixth_growing
#print axioms first_p_high_sixth_growing_preserves
#print axioms actual_ten_three_four_zero_sixth_growing

end Actual196NineThirteenNineZeroSixthGrowingAttachment
