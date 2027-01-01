import P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralTwoStepHistory
import P196.Actual196NongrowthAdjacency.OneTenSixteenSevenSeventeenExclusion

/-! SOURCE_ONLY_UNCOMPILED_WITH_PENDING_PARENT.
Keep the whole two-step actual history first. The terminal cut is applied
to its SAME f/J, so the surviving r=0 branch retains both original rows
and all their physical carry ports.
-/
namespace P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralBitRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Actual196TwoFourteenOuterDescent
open SixThreeSevenNeutralTwoStepHistory OneTenSixteenSevenSeventeenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def SelectedNeutralHistory (t W r : Nat) (d : Nat → Nat) : Prop :=
  TwoStepNongrowingHistory t W r d ∧ r=0 ∧
  ∃ e K f J, PreviousColumnRow t W d e K 0 ∧ K=W ∧
    wordPrefix (columnSum e K) 5=[3,1,13,14,6] ∧
    wordPrefix (DecimalDigits.carry (columnSum e K)) 6=[0,0,0,1,1,0] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 6=[0,0,1,1,0,0] ∧
    PreviousColumnRow (t-1) K e f J 0 ∧ J=K ∧
    wordPrefix (columnSum f J) 5=[1,10,16,6,13] ∧
    wordPrefix (DecimalDigits.carry (columnSum f J)) 6=[0,0,1,1,0,1] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum f J) (J-i)) 6=[0,1,1,0,1,0]

theorem refine_supplied_neutral_bit
    (t W r : Nat) (d : Nat → Nat)
    (history : TwoStepNongrowingHistory t W r d) :
    SelectedNeutralHistory t W r d := by
  have retained := history
  obtain ⟨_can,_word,room,rbit,e,K,f,J,previousE,sameK,sourceE,lowerE,upperE,
    previousF,sameJ,sourceF,lowerF,upperF⟩ := history
  have zero : r=0 := by
    by_cases isZero : r=0
    · exact isZero
    · have one : r=1 := by omega
      have rejected : wordPrefix (columnSum f J) 5=[1,10,16,7,17] := by
        simpa only [one] using sourceF
      exact False.elim (actual_one_ten_sixteen_seven_seventeen_impossible
        ((t-1)-1) J f (by omega) previousF.1 rejected)
  refine ⟨retained,zero,e,K,f,J,previousE,sameK,?_,?_,?_,
    previousF,sameJ,?_,lowerF,?_⟩
  · simpa only [zero] using sourceE
  · simpa only [zero] using lowerE
  · simpa only [zero] using upperE
  · simpa only [zero] using sourceF
  · simpa only [zero] using upperF

#print axioms refine_supplied_neutral_bit
end P196.Actual196NongrowthAdjacency.SixThreeSevenNeutralBitRestriction
