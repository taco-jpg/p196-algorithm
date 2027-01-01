import Lean
import P196.Actual196TwelveTwelveFifteenSevenSixIncoming
import P196.Actual196HeadEighteenTenFirstPHistory

/-! The complete First-P records are preserved. The two q=1 P alternatives receive a SAME incoming history with zero first bit. Every old word, map, age and alternative remains explicit. -/
namespace Actual196HeadEighteenTenQOnePHistory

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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure SevenFifteenQOnePHistory
    (t L : Nat) (d : Nat → Nat) : Prop where
  previous : SevenFifteenFirstPHistory t L d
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
    (q=1 → QOnePIncomingHistory ((t-1)-1) J b v)

theorem refine_seven_fifteen_qone_p
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenFirstPHistory t L d) :
    SevenFifteenQOnePHistory t L d := by
  obtain ⟨u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,hnextU,hnextV,
    hmapU,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,hno,htail,
    hcases,hageU,hageV,hfirst⟩ := old.earlier
  have hqone : q=1 → QOnePIncomingHistory ((t-1)-1) J b v := by
    intro hq1
    have hbits : r=0 ∧ a=0 := by
      rcases hcases with ⟨hq0,_hr1,_ha1,_hb0⟩ | ⟨_hq1,hr0,ha0⟩
      · omega
      · exact ⟨hr0,ha0⟩
    have hprefix : wordPrefix (columnSum v J) 6=[12,12,15,7,6,1+9*b] := by
      simpa only [hq1,hbits.1,hbits.2,
        Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hpV
    exact actual_qone_p_incoming_history ((t-1)-1) J b v hJ hb hv hprefix
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,hnextU,hnextV,
    hmapU,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,hno,htail,
    hcases,hageU,hageV,hfirst,hqone⟩

structure HeadEighteenTenQOnePHistory
    (t L : Nat) (r : Nat → Nat) : Prop where
  previous : HeadEighteenTenFirstPHistory t L r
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
    SevenFifteenQOnePHistory (t-4) K x

theorem refine_head_eighteen_ten_qone_p
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenFirstPHistory t L r) :
    HeadEighteenTenQOnePHistory t L r := by
  obtain ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,hnext,hfirst⟩ := old.earlier
  have hqone := refine_seven_fifteen_qone_p (t-4) K x hfirst
  refine
    { previous := old
      earlier := ?_ }
  exact ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,hnext,hfirst,hqone⟩

theorem refine_actual_head_eighteen_zero_zero_ten_qone_p
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenQOnePHistory t R r) := by
  refine ⟨old,?_⟩
  intro hc hd hx hy
  obtain ⟨hz,hv,hw,history⟩ :=
    (refine_actual_head_eighteen_zero_zero_ten_first_p
      t R K c d x y z v w n r q hr old).2 hc hd hx hy
  exact ⟨hz,hv,hw,refine_head_eighteen_ten_qone_p t R r history⟩

end Actual196HeadEighteenTenQOnePHistory

#print axioms Actual196HeadEighteenTenQOnePHistory.refine_seven_fifteen_qone_p
#print axioms Actual196HeadEighteenTenQOnePHistory.refine_head_eighteen_ten_qone_p
#print axioms Actual196HeadEighteenTenQOnePHistory.refine_actual_head_eighteen_zero_zero_ten_qone_p
