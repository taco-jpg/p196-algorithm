import P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction
import P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion
import P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion
import P196.Actual196NongrowthAdjacency.TenFourSixSeventeenNineFifteenExclusion
import P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory

/-! Source-only composition of the three complete ninth-family exclusions.
The original EightOrNine histories remain first, with their SAME actual
witnesses, clocks, full maps, NoOverflow relations and growing tails.
Only the existing complete leaf contracts are applied; their proofs
are not reproduced. The surviving C0 row receives its complete four-step
growing history with generic source base exactly 5+r. -/
namespace P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction
open P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenNineTailExclusion
open P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenNineExclusion
open P196.Actual196NongrowthAdjacency.TenFourSixSeventeenNineFifteenExclusion
open P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory
set_option autoImplicit false
set_option Elab.async false

def ZeroEightOnlyFinalGrowingSources (q : Nat → Nat) : Prop :=
  EightOrNineFinalGrowingSources q ∧
  ∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]

theorem actual_final_zero_eight_restriction
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (families : EightOrNineFinalGrowingSources (columnSum d W)) :
    ZeroEightOnlyFinalGrowingSources (columnSum d W) := by
  have retained := families
  refine ⟨retained,?_⟩
  rcases families.2 with eight | nine
  · exact eight
  · obtain ⟨a,b,ha,hb,ordered,word⟩ := nine
    rcases (show b=0 ∨ b=1 by omega) with bZero | bOne
    · have aZero : a=0 := by omega
      rw [aZero,bZero] at word
      exact False.elim
        (actual_ten_four_six_seventeen_nine_fifteen_impossible t W d room can word)
    · rcases (show a=0 ∨ a=1 by omega) with aZero | aOne
      · have head := congrArg (fun xs : List Nat => xs.take 5) word
        change wordPrefix (columnSum d W) 5=[10,4+9*a,6+9*b,17,9] at head
        rw [aZero,bOne] at head
        exact False.elim
          (actual_ten_four_fifteen_seventeen_nine_impossible t W d (by omega) can head)
      · rw [aOne,bOne] at word
        exact False.elim
          (actual_ten_thirteen_fifteen_seventeen_nine_fifteen_impossible t W d can word)

def ZeroEightFinalEightStepHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  EightOrNineFinalFourStepHistory t W d ∧
  ∃ a A b B c C f F,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,4,9,15,8] ∧
    NoOverflow [10,4,9,9,10,18] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,1,9,17,13] ∧
    NoOverflow [5,2,4,9,15,8] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,10,14,8,6] ∧
    NoOverflow [2,11,1,9,17,13] (wordPrefix (columnSum c C) 6) 0 0 ∧
    PreviousColumnRow (((t-1)-1)-1) C c f F 1 ∧ F+1=C ∧
    ZeroEightOnlyFinalGrowingSources (columnSum f F) ∧
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1 ∧
    ∃ r, r<2 ∧ wordPrefix (columnSum f F) 6=[10,4,6,8,0,6+9*r] ∧
      ZeroEightFourStepGrowingHistory ((((t-1)-1)-1)-1) F r f

theorem refine_final_zero_eight_eight_step_history
    (t W : Nat) (d : Nat → Nat)
    (history : EightOrNineFinalFourStepHistory t W d) :
    ZeroEightFinalEightStepHistory t W d := by
  have retained := history
  have currentRoom : 7≤W := history.1.1.1.2.2.1
  obtain ⟨_parent,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,families,tail⟩ := history
  have restricted := actual_final_zero_eight_restriction
    ((((t-1)-1)-1)-1) F f (by omega) stepF.1 families
  obtain ⟨r,hr,wordF⟩ := restricted.2
  have growing := actual_zero_eight_four_step_growing_history
    ((((t-1)-1)-1)-1) F r f (by omega) hr stepF.1 wordF
  exact ⟨retained,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,restricted,tail,r,hr,wordF,growing⟩

def ZeroEightC01TwelveStepHistory (t W : Nat) (d : Nat → Nat) (n : Nat) : Prop :=
  EightOrNineC01EightStepHistory t W d n ∧
  ∃ a A b B c C f F,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,17,18,4,3] ∧
    NoOverflow [10,5,15,17,9,7] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,8,9,2,1] ∧
    NoOverflow [5,2,17,18,4,3] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,14,9,0,10] ∧
    NoOverflow [2,11,8,9,2,1] (wordPrefix (columnSum c C) 6) 0 0 ∧
    PreviousColumnRow (((t-1)-1)-1) C c f F 1 ∧ F+1=C ∧
    wordPrefix (columnSum f F) 6=[10,4,9,9,10,18] ∧
    OverflowTail [5,14,9,0,10] (segment (columnSum f F) 1 5) 10 1 1 ∧
    ZeroEightFinalEightStepHistory ((((t-1)-1)-1)-1) F f

theorem refine_c01_zero_eight_twelve_step_history
    (t W : Nat) (d : Nat → Nat) (n : Nat)
    (history : EightOrNineC01EightStepHistory t W d n) :
    ZeroEightC01TwelveStepHistory t W d n := by
  have retained := history
  obtain ⟨_parent,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,wordF,tail,final⟩ := history
  have extended := refine_final_zero_eight_eight_step_history
    ((((t-1)-1)-1)-1) F f final
  exact ⟨retained,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,wordF,tail,extended⟩

theorem actual_c01_zero_eight_twelve_step_history
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    ZeroEightC01TwelveStepHistory t W d n := by
  exact refine_c01_zero_eight_twelve_step_history t W d n
    (actual_c01_eight_or_nine_restricted_history t W n d room hn can word)

end P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory

#print axioms P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.actual_final_zero_eight_restriction
#print axioms P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.refine_final_zero_eight_eight_step_history
#print axioms P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.refine_c01_zero_eight_twelve_step_history
#print axioms P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.actual_c01_zero_eight_twelve_step_history
