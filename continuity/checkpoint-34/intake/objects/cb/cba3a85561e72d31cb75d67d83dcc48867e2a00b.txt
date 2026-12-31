import P196.Actual196TenThreeFourZeroHighSixthEarlier
import P196.Actual196ElevenSixOneHighSixthObstruction

/-!
The existing fourth-nine actual history reaches the same excluded
D witness. This forces the retained sixth bit s to zero.
The complete old first-P record is retained inside the identical
a,K,s,m witnesses, with only s=0 appended. Both incoming modes remain.
This module composes existing interfaces and has no independent
arithmetic or inverse-certificate credit.
-/
namespace Actual196NineThirteenNineSixthZero

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FourSixteenFourteenNineHighSixthEarlier
open Actual196NineThirteenNineIncoming
open Actual196NineThirteenNineHighBit
open Actual196NineThirteenNineHighSixthEarlier
open Actual196TenThreeFourZeroHighSixthGrowingHistory
open Actual196TenThreeFourZeroHighSixthHighBit
open Actual196TenThreeFourZeroHighSixthEarlier

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem four_sixteen_nine_high_history_impossible
    (t L v : Nat) (d : Nat → Nat)
    (old : FourSixteenNineHighSixthEarlierHistory t L v d) : False := by
  obtain ⟨_hL,_c,_K,e,H,_hc,_hK,_hKL,_hageC,_hwidthC,_hcolsC,
    _hmodeC,_hprefixC,_hl6,_hb5,_hb6,he,hH,_hHK,_hageE,
    _hwidthE,_hcolsE,_hmodeE,hframe⟩ := old
  obtain ⟨a,b,_m,ha,hb,_hm,hprefix,_ports⟩ := hframe.ports
  exact Actual196ElevenSixOneHighSixthObstruction.actual_eleven_six_one_high_sixth_impossible
    (t-2) H a b e (by omega) ha hb he hprefix

theorem nine_thirteen_nine_history_sixth_zero
    (t L v s : Nat) (d : Nat → Nat) (hs : s<2)
    (old : NineThirteenNineHighSixthEarlierHistory t L v s d) : s=0 := by
  by_cases hs1 : s=1
  · obtain ⟨e,K,_he,_hK,_ht,_hwidth,_hcols,_hmodes,_hhigh,hports⟩ := old
    exact False.elim (four_sixteen_nine_high_history_impossible
      (t-1) K v e (hports hs1).2.2.2.2)
  · omega

theorem actual_nine_thirteen_nine_sixth_zero
    (t L v s : Nat) (d : Nat → Nat)
    (hL : 6≤L) (hv : v<2) (hs : s<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[9,13,9,9,14,6+v+9*s]) : s=0 :=
  nine_thirteen_nine_history_sixth_zero t L v s d hs
    (actual_nine_thirteen_nine_high_sixth_earlier t L v s d hL hv hs hd hp)

def FirstPHighSixthZeroHistory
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

theorem refine_first_p_high_sixth_zero
    (t L v : Nat) (d : Nat → Nat)
    (old : FirstPHighSixthHighBitEarlierHistory t L v d) :
    FirstPHighSixthZeroHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier⟩ := old
  have hs0 := nine_thirteen_nine_history_sixth_zero (t-1) K v s a hs hearlier
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier,hs0⟩

theorem first_p_high_sixth_zero_preserves
    (t L v : Nat) (d : Nat → Nat)
    (h : FirstPHighSixthZeroHistory t L v d) :
    FirstPHighSixthHighBitEarlierHistory t L v d := by
  obtain ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier,_hs0⟩ := h
  exact ⟨a,K,ha,hK,ht,hstep,hnext,hcols,hmode,hframe,
    s,m,hs,hm,hprefix,hl1,hl2,hl3,hl4,hl5,hl6,
    hr1,hr2,hr3,hr4,hr5,hr6,hlast,hincoming,hhigh,hearlier⟩

theorem actual_ten_three_four_zero_sixth_zero
    (t L v : Nat) (d : Nat → Nat)
    (hL : 7≤L) (hv : v<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,3,4,0,5,11+v]) :
    FirstPHighSixthZeroHistory t L v d :=
  refine_first_p_high_sixth_zero t L v d
    (actual_ten_three_four_zero_high_sixth_earlier t L v d hL hv hd hp)

#print axioms four_sixteen_nine_high_history_impossible
#print axioms nine_thirteen_nine_history_sixth_zero
#print axioms actual_nine_thirteen_nine_sixth_zero
#print axioms refine_first_p_high_sixth_zero
#print axioms first_p_high_sixth_zero_preserves
#print axioms actual_ten_three_four_zero_sixth_zero

end Actual196NineThirteenNineSixthZero
