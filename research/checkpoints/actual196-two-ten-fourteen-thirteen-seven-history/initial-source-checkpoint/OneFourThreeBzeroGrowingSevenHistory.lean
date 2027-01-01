import P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenThirdModeHistory
import P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory

/-! SOURCE_ONLY_NATIVE_PENDING.
The complete supplied ThirdModeRootHistory stays first. Its selected h/g/J
and r/z are retained; only its b0/growing arm receives the fifth7 extension.
The other modes remain represented by their original complete history.
-/
namespace P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenThirdModeHistory
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
open P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
set_option autoImplicit false
set_option Elab.async false

def GrowingSevenRootHistory
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) : Prop :=
  ThirdModeRootHistory t W b c d e K f ∧
  ∃ r z h g J mode,
    FourThirteenTwoStepHistory (t-1) K e f h b r z ∧
    ThirdModeHistory (((t-1)-1)-1) K b r z h g J mode ∧
    (b=0 → mode=1 →
      GrowingSevenHistory (((t-1)-1)-1) K h g J)

theorem extend_same_bzero_growing_seven_root_history
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat)
    (room : 8≤W) (complete : ThirdModeRootHistory t W b c d e K f) :
    GrowingSevenRootHistory t W b c d e K f := by
  have retained := complete
  have width : K+1=W := complete.1.1.2.1
  obtain ⟨r,z,h,g,J,mode,historyH,historyG⟩ := complete.2
  have keptG := historyG
  refine ⟨retained,r,z,h,g,J,mode,historyH,keptG,?_⟩
  intro bZero one
  obtain ⟨_bBit,_rBit,_zBit,can,word,previous,_modeBit,_ng,growing⟩ := historyG
  obtain ⟨rOne,zOne⟩ := (growing one).2 bZero
  have selectedWord : wordPrefix (columnSum h K) 5=[2,10,14,13,7] := by
    simpa only [bZero,rOne,zOne] using word
  have selectedPrevious : PreviousColumnRow (((t-1)-1)-1) K h g J 1 := by
    simpa only [one] using previous
  exact refine_supplied_growing_seven_history
    (((t-1)-1)-1) K h g J (by omega) can selectedWord selectedPrevious

#print axioms extend_same_bzero_growing_seven_root_history
end P196.Actual196NongrowthAdjacency.OneFourThreeBzeroGrowingSevenHistory
