import Lean
import P196.Actual196HeadEighteenZeroZeroTenEarlierHistory
import P196.Actual196SixThirteenSevenFifteenTwoStep

/-!
The complete earlier head18 record and its SAME chosen witnesses are retained.
The two new actual predecessors attach to its original x at time t-4.
The three surviving incoming six-prefix alternatives remain open.
-/
namespace Actual196HeadEighteenTenTwoStepHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn (OverflowTail NoOverflow)
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196HeadEighteenZeroZeroTenEarlierHistory
open Actual196SixThirteenSevenFifteenTwoStep

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure HeadEighteenTenTwoStepHistory
    (t L : Nat) (r : Nat → Nat) : Prop where
  previous : HeadEighteenTenEarlierHistory t L r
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
    SevenFifteenTwoStepActualHistory (t-4) K x

theorem refine_head_eighteen_ten_two_step
    (t L : Nat) (r : Nat → Nat)
    (old : HeadEighteenTenEarlierHistory t L r) :
    HeadEighteenTenTwoStepHistory t L r := by
  obtain ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX⟩ := old.earlier
  have hnext := actual_six_thirteen_seven_fifteen_two_step (t-4) K x hK hx hpx
  refine { previous := old, earlier := ?_ }
  exact ⟨u,v,w,x,K,hu,hv,hw,hx,hK,hKL,
    hwu,hwv,hww,hwx,hmapUR,hmapVU,hmapWV,hmapXW,
    hu0,hv0,hw1,hx0,hpu,hpv,hpw,hpx,
    hrelUR,hrelVU,hrelWV,hrelXW,hageU,hageV,hageW,hageX,hnext⟩

theorem refine_actual_head_eighteen_zero_zero_ten_two_step
    (t R K c d x y z v w n : Nat)
    (r : Nat → Nat) (q : Nat → Nat)
    (hr : Canonical (orbit 196 t) r R)
    (old : HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n) :
    HeadEighteenGrowingFrame R K c d (columnSum r R) q x y z v w n ∧
      (c=0 → d=0 → x=0 → y=0 →
        z=0 ∧ v=1 ∧ w=1 ∧ HeadEighteenTenTwoStepHistory t R r) := by
  refine ⟨old,?_⟩
  intro hc hd hx hy
  obtain ⟨hz,hv,hw,history⟩ :=
    (refine_actual_head_eighteen_zero_zero_ten_history
      t R K c d x y z v w n r q hr old).2 hc hd hx hy
  exact ⟨hz,hv,hw,refine_head_eighteen_ten_two_step t R r history⟩

end Actual196HeadEighteenTenTwoStepHistory

#print axioms Actual196HeadEighteenTenTwoStepHistory.refine_head_eighteen_ten_two_step
#print axioms Actual196HeadEighteenTenTwoStepHistory.refine_actual_head_eighteen_zero_zero_ten_two_step
