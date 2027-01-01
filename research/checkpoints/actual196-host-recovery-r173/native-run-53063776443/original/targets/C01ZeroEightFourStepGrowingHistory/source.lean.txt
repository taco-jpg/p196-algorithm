import P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory
import P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory

/-! Source-only attachment of the SAME Native119 terminal actual row to
the generic growing-history theorem. Its source base is exactly5+r.
All three original nongrowing witnesses and the complete generic growing
history, including physical ports and width corners, are retained. -/
namespace P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory
open SevenColumn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory

set_option autoImplicit false
set_option Elab.async false

def ZeroEightFourStepGrowingHistory (t W r : Nat) (d : Nat → Nat) : Prop :=
  ZeroEightThreeStepHistory t W r d ∧ 10≤W ∧
  ∃ a A b B c C,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,3,4,0,3+4*r] ∧
    NoOverflow [10,4,6,8,0,6+9*r] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,1,2,0,1+2*r] ∧
    NoOverflow [5,2,3,4,0,3+4*r] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,10,10,9,10+r] ∧
    NoOverflow [2,11,1,2,0,1+2*r] (wordPrefix (columnSum c C) 6) 0 0 ∧
    GrowingSixthHistory (((t-1)-1)-1) C (5+r) c

theorem refine_zero_eight_four_step_growing_history
    (t W r : Nat) (d : Nat → Nat)
    (history : ZeroEightThreeStepHistory t W r d) :
    ZeroEightFourStepGrowingHistory t W r d := by
  have retained := history
  obtain ⟨_can,hr,_word,room,_time,a,A,b,B,c,C,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC⟩ := history
  have shiftedWord : wordPrefix (columnSum c C) 6=[1,5,10,10,9,5+(5+r)] := by
    simpa only [show 5+(5+r)=10+r by omega] using wordC
  have growing := actual_one_five_ten_ten_nine_growing_history
    (((t-1)-1)-1) C (5+r) c (by omega) (by omega) (by omega) stepC.1 shiftedWord
  have wideC : 10≤C := by
    obtain ⟨_current,_room,_lower,_upper,_prefix,_positive,wide,_witness⟩ := growing
    exact wide
  exact ⟨retained,by omega,a,A,b,B,c,C,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,growing⟩

theorem actual_zero_eight_four_step_growing_history
    (t W r : Nat) (d : Nat → Nat) (room : 6≤W) (hr : r<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,8,0,6+9*r]) :
    ZeroEightFourStepGrowingHistory t W r d := by
  exact refine_zero_eight_four_step_growing_history t W r d
    (actual_zero_eight_three_step_history t W r d room hr can word)

end P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory

#print axioms P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory.refine_zero_eight_four_step_growing_history
#print axioms P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory.actual_zero_eight_four_step_growing_history
