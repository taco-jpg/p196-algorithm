import P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction
import P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory

/-! SOURCE_ONLY_UNCOMPILED.
Preserve the complete growing-seven bit history and the SAME root tuple.
The added history consumes the earlier nongrowing row already present in
the supplied history; no predecessor is reselected at the attachment point.
-/
namespace P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenVoneHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
open P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction
open P196.Actual196NongrowthAdjacency.ElevenEightFifteenSevenBitHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def GrowingSevenVoneHistory
    (t L : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  GrowingSevenBitHistory t L d e K ∧
  ∃ w u f H, VoneIncomingHistory (t-1) K w u e f H

theorem refine_same_growing_seven_vone_history
    (t L : Nat) (d e : Nat → Nat) (K : Nat)
    (complete : GrowingSevenBitHistory t L d e K) :
    GrowingSevenVoneHistory t L d e K := by
  have retained := complete
  obtain ⟨_can,_room,_word,previous,_width,wide,_tail,
    v,w,u,vBit,wBit,uBit,order,selected,f,H,previousF,_sameF⟩ := complete.1
  have vOne := complete.2 v w u vBit wBit uBit order selected
  have selectedVone : wordPrefix (columnSum e K) 5=[11,8,15,7+9*w,9*u] := by
    simpa only [vOne] using selected
  exact ⟨retained,w,u,f,H,refine_supplied_vone_history
    (t-1) K w u e f H wBit uBit order (by omega) previous.1 selectedVone previousF⟩

def GrowingSevenVoneRootHistory
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) : Prop :=
  GrowingSevenBitRootHistory t W b c d e K f ∧
  ∃ r z h g J mode,
    FourThirteenTwoStepHistory (t-1) K e f h b r z ∧
    ThirdModeHistory (((t-1)-1)-1) K b r z h g J mode ∧
    (b=0 → mode=1 →
      GrowingSevenVoneHistory (((t-1)-1)-1) K h g J)

theorem extend_same_bzero_growing_seven_vone_root_history
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat)
    (complete : GrowingSevenBitRootHistory t W b c d e K f) :
    GrowingSevenVoneRootHistory t W b c d e K f := by
  have retained := complete
  obtain ⟨r,z,h,g,J,mode,historyH,historyG,growing⟩ := complete.2
  refine ⟨retained,r,z,h,g,J,mode,historyH,historyG,?_⟩
  intro bZero one
  exact refine_same_growing_seven_vone_history
    (((t-1)-1)-1) K h g J (growing bZero one)

#print axioms refine_same_growing_seven_vone_history
#print axioms extend_same_bzero_growing_seven_vone_root_history
end P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenVoneHistory
