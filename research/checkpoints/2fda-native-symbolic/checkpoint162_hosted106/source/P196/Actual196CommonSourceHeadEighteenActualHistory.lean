import P196.Actual196NineTwelveCommonSourceObstruction
import P196.Actual196CommonSourceHeadEighteenGrowingFrame
import P196.Actual196CommonHeadEighteenObstruction

/-!
SOURCE_ONLY_NATIVE_PENDING.
Attach the complete head18 frame and the correlated ancestry guard to the
SAME actual canonical predecessor supplied by the accepted common-source
obstruction. The actual source prefix, all four original bit assumptions,
all three surviving c/d cases, exact maps, widths and strict earlier time
are retained. No new actual entrance, age or mode premise is introduced.
-/
namespace Actual196CommonSourceHeadEighteenActualHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196NineTwelveCommonSourceObstruction
open Actual196CommonSourceHeadEighteenGrowingFrame
open Actual196CommonHeadEighteenObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_common_source_head_eighteen_history
    (t L a b c d : Nat) (digits : Nat → Nat)
    (ha : a<2) (hb : b<2) (hc : c<2) (hd : d<2)
    (hL : 6≤L) (hcan : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 6=
      [9,12,1+9*a,3+9*b,6+9*c,2+9*d]) :
    a=1 ∧ b=1 ∧ c+d≤1 ∧
    ∃ e K x y z v w n,
      Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
      K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum digits L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      HeadEighteenGrowingFrame K L c d (columnSum e K) (columnSum digits L)
        x y z v w n ∧
      (c=0 → d=0 → w=0 → y+v=1) := by
  have hbits := actual_common_source_bits
    t L a b c d digits ha hb hc hd hL hcan hp
  obtain ⟨e,K,he,hK,hearlier,hKL,hw,hmap,hgrow⟩ :=
    actual_common_source_growing_predecessor
      t L a b c d digits ha hb hc hd hL hcan hp
  have hp' : wordPrefix (columnSum digits L) 6=
      [9,12,10,12,6+9*c,2+9*d] := by
    simpa only [hbits.1,hbits.2.1,Nat.mul_one,Nat.reduceAdd] using hp
  obtain ⟨x,y,z,v,w,n,hframe⟩ :=
    common_source_head_eighteen_growing_frame
      (columnSum e K) (columnSum digits L) K L c d
      (canonical_admissible _ _ _ he) hK hKL hgrow hmap hc hd hbits.2.2 hp'
  have hguard : c=0 → d=0 → w=0 → y+v=1 := by
    intro hc0 hd0 hw0
    rcases hframe.alternatives with h00 | h01 | h10
    · exact actual_first_branch_ports
        (t-1) K x y z v w e hframe.a_bit hframe.b_bit hframe.z_bit
        hframe.v_bit hframe.w_bit hK he h00.2.2.1 hw0
    · have hd1 : d=1 := h01.2.1
      omega
    · have hc1 : c=1 := h10.1
      omega
  exact ⟨hbits.1,hbits.2.1,hbits.2.2,e,K,x,y,z,v,w,n,
    he,hK,hearlier,hKL,hw,hmap,hgrow,hframe,hguard⟩

#print axioms actual_common_source_head_eighteen_history

end Actual196CommonSourceHeadEighteenActualHistory
