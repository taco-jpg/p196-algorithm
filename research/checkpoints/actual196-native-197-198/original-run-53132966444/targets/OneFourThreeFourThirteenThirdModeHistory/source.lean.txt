import P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory
import P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction

/-! SOURCE_ONLY_NATIVE_PENDING.
Preserve the supplied complete low-zero fourth/thirteenth history first.
Continue from its SAME h/r/z at the exact earlier clock, selecting only the
next actual g/J/mode. Both conditional bit restrictions remain attached to
that full selected predecessor relation. -/
namespace P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenThirdModeHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenHistory
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.FourThirteenThirdModeRestriction
set_option autoImplicit false
set_option Elab.async false

def ThirdModeRootHistory
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat) : Prop :=
  FourThirteenRootHistory t W b c d e K f ∧
  ∃ r z h g J mode,
    FourThirteenTwoStepHistory (t-1) K e f h b r z ∧
    ThirdModeHistory (((t-1)-1)-1) K b r z h g J mode

theorem extend_same_third_mode_root_history
    (t W b c : Nat) (d e : Nat → Nat) (K : Nat) (f : Nat → Nat)
    (room : 8≤W) (complete : FourThirteenRootHistory t W b c d e K f) :
    ThirdModeRootHistory t W b c d e K f := by
  have retained := complete
  have width : K+1=W := complete.1.2.1
  obtain ⟨r,z,h,historyH⟩ := complete.2
  have keptH := historyH
  rcases historyH with
    ⟨bBit,rBit,zBit,_canE,_wordE,_previousF,_wordF,previousH,wordH⟩
  obtain ⟨g,J,mode,historyG⟩ :=
    actual_four_thirteen_third_mode_history
      (((t-1)-1)-1) K b r z h bBit rBit zBit (by omega) previousH.1 wordH
  exact ⟨retained,r,z,h,g,J,mode,keptH,historyG⟩

theorem actual_one_four_three_four_thirteen_third_mode_history
    (t W b c : Nat) (d : Nat → Nat)
    (bBit : b<2) (cBit : c<2) (newFifth : b+c=1)
    (room : 8≤W) (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,3,7+b,10+2*b+c]) :
    ∃ e K f, ThirdModeRootHistory t W b c d e K f := by
  obtain ⟨e,K,f,history⟩ := actual_one_four_three_four_thirteen_history
    t W b c d bBit cBit newFifth room can word
  exact ⟨e,K,f,extend_same_third_mode_root_history t W b c d e K f room history⟩

#print axioms extend_same_third_mode_root_history
#print axioms actual_one_four_three_four_thirteen_third_mode_history
end P196.Actual196NongrowthAdjacency.OneFourThreeFourThirteenThirdModeHistory
