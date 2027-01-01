import Lean
import P196.Actual196FifteenZeroSevenMixedSixthBounds
import P196.Actual196HeadEighteenTenQOneMiddleBitsHistory

/-! Append the two mixed sixth-column restrictions to the exact old q1 history.
All original actual words, maps, ages, reverse ports and unselected cases remain. -/
namespace Actual196HeadEighteenTenQOneMixedSixthHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn (OverflowTail NoOverflow)
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroTenEarlierHistory
open Actual196SixThirteenSevenFifteenTwoStep
open Actual196HeadEighteenTenTwoStepHistory
open Actual196TwelveTwelveSixSixteenFifteenOneIncoming
open Actual196HeadEighteenTenFirstPHistory
open Actual196TwelveTwelveFifteenSevenSixIncoming
open Actual196HeadEighteenTenQOnePHistory
open Actual196HeadEighteenTenQOneOrderedHistory
open Actual196HeadEighteenTenQOneZeroThirdHistory
open Actual196HeadEighteenTenQOneMiddleBitsHistory
open Actual196FifteenZeroSevenMixedSixthBounds

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure QOnePMixedSixthIncomingHistory
    (t L b : Nat) (d : Nat → Nat) : Prop where
  previous : QOnePMiddleBitsIncomingHistory t L b d
  earlier : ∃ e K r J c x y z n,
    Canonical (orbit 196 (t-1)) e K ∧ K=L ∧
    Canonical (orbit 196 ((t-1)-1)) r J ∧ 7≤J ∧ J+1=K ∧
    nextWidth (columnSum e K) K=L ∧
    nextWidth (columnSum r J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum r J) J i=columnSum e K i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    DecimalDigits.carry (columnSum r J) J=1 ∧
    c<2 ∧ x<2 ∧ y<2 ∧ z<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 6=[6,6,7,13,12,10+4*b] ∧
    wordPrefix (columnSum r J) 6=[15,0,7+9*c,6+9*x,6+9*y,4+4*b+9*z] ∧
    NoOverflow [12,12,15,7,6,1+9*b] (wordPrefix (columnSum e K) 6) 0 0 ∧
    OverflowTail [6,7,13,12,10+4*b] (segment (columnSum r J) 1 5) 15 1 1 ∧
    SevenColumn.carry (columnSum r J 5) n=z ∧
    t-1<t ∧ (t-1)-1<t-1 ∧ c≤x ∧ c=0 ∧
    x+y≤1 ∧
    x≤z ∧ y+z≤1

theorem refine_qone_p_mixed_sixth_incoming
    (t L b : Nat) (d : Nat → Nat)
    (old : QOnePMiddleBitsIncomingHistory t L b d) :
    QOnePMixedSixthIncomingHistory t L b d := by
  have hb : b<2 := old.previous.previous.previous.2.2.1
  obtain ⟨e,K,r,J,c,x,y,z,n,he,hKL,hr,hJ,hJK,hnextE,hnextR,
    hmapE,hmapR,hng,hgrow,hc,hx,hy,hz,hn,hpE,hpR,hno,htail,
    hterminal,hageE,hageR,hcx,hc0,hxy⟩ := old.earlier
  have hxz : x≤z := by
    by_cases hx0 : x=0
    · omega
    · have hx1 : x=1 := by omega
      have hy0 : y=0 := by omega
      have hp6 : wordPrefix (columnSum r J) 6=[15,0,7,15,6,4+4*b+9*z] := by
        simpa only [hc0,hx1,hy0,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using hpR
      have hbound := actual_fifteen_zero_seven_fifteen_six_sixth_bound
        ((t-1)-1) J (4+4*b+9*z) r hJ hr hp6
      omega
  have hyz : y+z≤1 := by
    by_cases hy0 : y=0
    · omega
    · have hy1 : y=1 := by omega
      have hx0 : x=0 := by omega
      have hp6 : wordPrefix (columnSum r J) 6=[15,0,7,6,15,4+4*b+9*z] := by
        simpa only [hc0,hx0,hy1,Nat.mul_zero,Nat.add_zero,Nat.mul_one] using hpR
      have hbound := actual_fifteen_zero_seven_six_fifteen_sixth_bound
        ((t-1)-1) J (4+4*b+9*z) r hJ hr hp6
      omega
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨e,K,r,J,c,x,y,z,n,he,hKL,hr,hJ,hJK,hnextE,hnextR,
    hmapE,hmapR,hng,hgrow,hc,hx,hy,hz,hn,hpE,hpR,hno,htail,
    hterminal,hageE,hageR,hcx,hc0,hxy,hxz,hyz⟩

structure SevenFifteenQOneMixedSixthHistory
    (t L : Nat) (d : Nat → Nat) : Prop where
  previous : SevenFifteenQOneMiddleBitsHistory t L d
  earlier : ∃ u K v J q r a b,
    Canonical (orbit 196 (t-1)) u K ∧ K=L ∧
    Canonical (orbit 196 ((t-1)-1)) v J ∧ 8≤J ∧ J+1=K ∧
    nextWidth (columnSum u K) K=L ∧
    nextWidth (columnSum v J) J=K ∧
    (∀ i, i<L → nextColumns (columnSum u K) K i=columnSum d L i) ∧
    (∀ i, i<K → nextColumns (columnSum v J) J i=columnSum u K i) ∧
    DecimalDigits.carry (columnSum u K) K=0 ∧
    DecimalDigits.carry (columnSum v J) J=1 ∧
    q<2 ∧ r<2 ∧ a<2 ∧ b<2 ∧
    wordPrefix (columnSum u K) 6=[3,6,9,13,13,7] ∧
    wordPrefix (columnSum v J) 6=[12,12,6+9*q,7+9*r,6+9*a,1+9*b] ∧
    NoOverflow [6,13,9,7,7,15,columnSum d L 6]
      (wordPrefix (columnSum u K) 7) 0 0 ∧
    OverflowTail [6,9,13,13,7,columnSum u K 6]
      (segment (columnSum v J) 1 6) 12 1 1 ∧
    ((q=0 ∧ r=1 ∧ a=1 ∧ b=0) ∨ (q=1 ∧ r=0 ∧ a=0)) ∧
    t-1<t ∧ (t-1)-1<t-1 ∧
    (q=0 → FirstPIncomingHistory ((t-1)-1) J v) ∧
    (q=1 → QOnePIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePOrderedIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePZeroThirdIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePMiddleBitsIncomingHistory ((t-1)-1) J b v) ∧
    (q=1 → QOnePMixedSixthIncomingHistory ((t-1)-1) J b v)

theorem refine_seven_fifteen_qone_mixed_sixth
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenQOneMiddleBitsHistory t L d) :
    SevenFifteenQOneMixedSixthHistory t L d := by
  obtain ⟨u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,hnextU,hnextV,
    hmapU,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,hno,htail,
    hcases,hageU,hageV,hfirst,hqone,hordered,hzero,hmiddle⟩ := old.earlier
  have hmixed : q=1 → QOnePMixedSixthIncomingHistory ((t-1)-1) J b v := by
    intro hq1
    exact refine_qone_p_mixed_sixth_incoming ((t-1)-1) J b v (hmiddle hq1)
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,hnextU,hnextV,
    hmapU,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,hno,htail,
    hcases,hageU,hageV,hfirst,hqone,hordered,hzero,hmiddle,hmixed⟩

structure HeadEighteenTenQOneMixedSixthHistory
    (t L : Nat) (r : Nat → Nat) : Prop where
  previous : HeadEighteenTenQOneMiddleBitsHistory t L r
  earlier : ∃ u v w x K,
    Canonical (orbit 196 (t-1)) u L ∧
    Canonical (orbit 196 (t-2)) v L ∧
    Canonical (orbit 196 (t-3)) w K ∧
    Canonical (orbit 196 (t-4)) x K ∧
    9≤K ∧ K+1=L ∧
    nextWidth (columnSum u L) L=L ∧
    nextWidth (columnSum v L) L=L ∧
    nextWidth (columnSum w K) K=L ∧
    nextWidth (columnSum x K) K=K ∧
    (∀ i, i<L → nextColumns (columnSum u L) L i=columnSum r L i) ∧
    (∀ i, i<L → nextColumns (columnSum v L) L i=columnSum u L i) ∧
    (∀ i, i<L → nextColumns (columnSum w K) K i=columnSum v L i) ∧
    (∀ i, i<K → nextColumns (columnSum x K) K i=columnSum w K i) ∧
    DecimalDigits.carry (columnSum u L) L=0 ∧
    DecimalDigits.carry (columnSum v L) L=0 ∧
    DecimalDigits.carry (columnSum w K) K=1 ∧
    DecimalDigits.carry (columnSum x K) K=0 ∧
    wordPrefix (columnSum u L) 6=[9,1,13,12,4,15] ∧
    wordPrefix (columnSum v L) 6=[4,10,16,5,12,7] ∧
    wordPrefix (columnSum w K) 6=[13,6,9,15,15,10] ∧
    wordPrefix (columnSum x K) 6=[6,13,9,7,7,15] ∧
    NoOverflow [18,3,7,5,10,10] (wordPrefix (columnSum u L) 6) 0 0 ∧
    NoOverflow [9,1,13,12,4,15] (wordPrefix (columnSum v L) 6) 0 0 ∧
    OverflowTail [10,16,5,12,7,columnSum v L 6]
      (segment (columnSum w K) 1 6) 13 1 1 ∧
    NoOverflow [13,6,9,15,15,10] (wordPrefix (columnSum x K) 6) 0 0 ∧
    t-1<t ∧ t-2<t-1 ∧ t-3<t-2 ∧ t-4<t-3 ∧
    SevenFifteenTwoStepActualHistory (t-4) K x ∧
    SevenFifteenFirstPHistory (t-4) K x ∧
    SevenFifteenQOnePHistory (t-4) K x ∧
    SevenFifteenQOneOrderedHistory (t-4) K x ∧
    SevenFifteenQOneZeroThirdHistory (t-4) K x ∧
    SevenFifteenQOneMiddleBitsHistory (t-4) K x ∧
    SevenFifteenQOneMixedSixthHistory (t-4) K x

theorem refine_head_eighteen_ten_qone_mixed_sixth
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenQOneMiddleBitsHistory t L r) :
    HeadEighteenTenQOneMixedSixthHistory t L r := by
  obtain ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,
    hnext,hfirst,hqone,hordered,hzero,hmiddle⟩ := old.earlier
  have hmixed := refine_seven_fifteen_qone_mixed_sixth (t-4) K x hmiddle
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,
    hnext,hfirst,hqone,hordered,hzero,hmiddle,hmixed⟩

theorem refine_actual_head_eighteen_zero_zero_ten_qone_mixed_sixth
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOneMixedSixthHistory t R r) := by
  refine ⟨old,?_⟩
  intro hc hd hx hy
  obtain ⟨hz,hv,hw,history⟩ :=
    (refine_actual_head_eighteen_zero_zero_ten_qone_middle_bits
      t R K c d x y z v w n r q hr old).2 hc hd hx hy
  exact ⟨hz,hv,hw,refine_head_eighteen_ten_qone_mixed_sixth t R r history⟩

end Actual196HeadEighteenTenQOneMixedSixthHistory

#print axioms Actual196HeadEighteenTenQOneMixedSixthHistory.refine_qone_p_mixed_sixth_incoming
#print axioms Actual196HeadEighteenTenQOneMixedSixthHistory.refine_seven_fifteen_qone_mixed_sixth
#print axioms Actual196HeadEighteenTenQOneMixedSixthHistory.refine_head_eighteen_ten_qone_mixed_sixth
#print axioms Actual196HeadEighteenTenQOneMixedSixthHistory.refine_actual_head_eighteen_zero_zero_ten_qone_mixed_sixth
