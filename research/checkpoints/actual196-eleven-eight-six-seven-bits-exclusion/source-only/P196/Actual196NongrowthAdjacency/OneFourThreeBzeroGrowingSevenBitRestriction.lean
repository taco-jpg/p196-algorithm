import P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory
import P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion

/-! SOURCE_ONLY_NATIVE_PENDING.
Keep the complete supplied growing-seven history and the SAME root tuple.
The added universal bit condition concerns that SAME actual predecessor;
no row, mode, clock, width or bit witness is reselected.
-/
namespace P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
open P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
open P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
set_option autoImplicit false
set_option Elab.async false

def GrowingSevenBitHistory
    (t L : Nat) (d e : Nat → Nat) (K : Nat) : Prop :=
  GrowingSevenHistory t L d e K ∧
  ∀ v w u, v<2 → w<2 → u<2 → u≤w →
    wordPrefix (columnSum e K) 5=[11,8,6+9*v,7+9*w,9*u] → v=1

theorem refine_same_growing_seven_bit_history
    (t L : Nat) (d e : Nat → Nat) (K : Nat)
    (complete : GrowingSevenHistory t L d e K) :
    GrowingSevenBitHistory t L d e K := by
  have retained := complete
  obtain ⟨_can,_room,_word,previous,_width,wide,_tail,_bits⟩ := complete
  refine ⟨retained,?_⟩
  intro v w u vBit wBit uBit order word
  by_cases vZero : v=0
  · have forbidden : wordPrefix (columnSum e K) 5=[11,8,6,7+9*w,9*u] := by
      simpa only [vZero,Nat.mul_zero,Nat.add_zero] using word
    exact False.elim (actual_eleven_eight_six_seven_bits_impossible
      (t-1) K w u e wBit uBit order (by omega) previous.1 forbidden)
  · omega

def GrowingSevenBitRootHistory
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) : Prop :=
  GrowingSevenRootHistory t W b c d e K f ∧
  ∃ r z h g J mode,
    FourThirteenTwoStepHistory (t-1) K e f h b r z ∧
    ThirdModeHistory (((t-1)-1)-1) K b r z h g J mode ∧
    (b=0 → mode=1 →
      GrowingSevenBitHistory (((t-1)-1)-1) K h g J)

theorem extend_same_bzero_growing_seven_bit_root_history
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat)
    (complete : GrowingSevenRootHistory t W b c d e K f) :
    GrowingSevenBitRootHistory t W b c d e K f := by
  have retained := complete
  obtain ⟨r,z,h,g,J,mode,historyH,historyG,growing⟩ := complete.2
  refine ⟨retained,r,z,h,g,J,mode,historyH,historyG,?_⟩
  intro bZero one
  exact refine_same_growing_seven_bit_history
    (((t-1)-1)-1) K h g J (growing bZero one)

#print axioms refine_same_growing_seven_bit_history
#print axioms extend_same_bzero_growing_seven_bit_root_history
end P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenBitRestriction
