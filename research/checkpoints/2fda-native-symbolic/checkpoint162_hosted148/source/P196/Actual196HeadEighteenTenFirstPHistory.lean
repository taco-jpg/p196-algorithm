import Lean
import P196.Actual196TwelveTwelveSixSixteenFifteenOneIncoming
import P196.Actual196HeadEighteenTenTwoStepHistory

/-!
The complete old head18 and two-step records are retained literally.
Only the first selected P family receives the new SAME incoming history.
The two q=1 families and every unselected original head18 case remain open.
-/
namespace Actual196HeadEighteenTenFirstPHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn (OverflowTail NoOverflow)
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroTenEarlierHistory
open Actual196SixThirteenSevenFifteenTwoStep
open Actual196HeadEighteenTenTwoStepHistory
open Actual196TwelveTwelveSixSixteenFifteenOneIncoming

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure SevenFifteenFirstPHistory
    (t L : Nat) (d : Nat → Nat) : Prop where
  previous : SevenFifteenTwoStepActualHistory t L d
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
    (q=0 → FirstPIncomingHistory ((t-1)-1) J v)

theorem refine_seven_fifteen_first_p
    (t L : Nat) (d : Nat → Nat)
    (old : SevenFifteenTwoStepActualHistory t L d) :
    SevenFifteenFirstPHistory t L d := by
  obtain ⟨u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,hnextU,hnextV,
    hmapU,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,hno,htail,
    hcases,hageU,hageV⟩ := old.2.2.2
  have hfirst : q=0 → FirstPIncomingHistory ((t-1)-1) J v := by
    intro hq0
    have hbits : r=1 ∧ a=1 ∧ b=0 := by
      rcases hcases with ⟨_hq0,hr1,ha1,hb0⟩ | ⟨hq1,_hr0,_ha0⟩
      · exact ⟨hr1,ha1,hb0⟩
      · omega
    have hprefix : wordPrefix (columnSum v J) 6=[12,12,6,16,15,1] := by
      simpa only [hq0,hbits.1,hbits.2.1,hbits.2.2,
        Nat.mul_zero,Nat.mul_one,Nat.add_zero] using hpV
    exact actual_first_p_incoming_history ((t-1)-1) J v hJ hv hprefix
  refine { previous := old, earlier := ?_ }
  exact ⟨u,K,v,J,q,r,a,b,hu,hKL,hv,hJ,hJK,hnextU,hnextV,
    hmapU,hmapV,hng,hgrow,hq,hr,ha,hb,hpU,hpV,hno,htail,
    hcases,hageU,hageV,hfirst⟩

structure HeadEighteenTenFirstPHistory
    (t L : Nat) (r : Nat → Nat) : Prop where
  previous : HeadEighteenTenTwoStepHistory t L r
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
    SevenFifteenFirstPHistory (t-4) K x

theorem refine_head_eighteen_ten_first_p
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenTwoStepHistory t L r) :
    HeadEighteenTenFirstPHistory t L r := by
  obtain ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,hnext⟩ := old.earlier
  have hfirst := refine_seven_fifteen_first_p (t-4) K x hnext
  refine { previous := old, earlier := ?_ }
  exact ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,hnext,hfirst⟩

theorem refine_actual_head_eighteen_zero_zero_ten_first_p
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenFirstPHistory t R r) := by
  refine ⟨old,?_⟩
  intro hc hd hx hy
  obtain ⟨hz,hv,hw,history⟩ :=
    (refine_actual_head_eighteen_zero_zero_ten_two_step
      t R K c d x y z v w n r q hr old).2 hc hd hx hy
  exact ⟨hz,hv,hw,refine_head_eighteen_ten_first_p t R r history⟩

end Actual196HeadEighteenTenFirstPHistory

#print axioms Actual196HeadEighteenTenFirstPHistory.refine_seven_fifteen_first_p
#print axioms Actual196HeadEighteenTenFirstPHistory.refine_head_eighteen_ten_first_p
#print axioms Actual196HeadEighteenTenFirstPHistory.refine_actual_head_eighteen_zero_zero_ten_first_p
