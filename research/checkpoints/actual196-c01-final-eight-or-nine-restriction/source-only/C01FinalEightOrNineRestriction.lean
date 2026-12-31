import P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction
import P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenZeroExclusion
import P196.Actual196NongrowthAdjacency.TenFourSixSeventeenZeroTailExclusion

/-! Source-only composition on the SAME actual C01 final witnesses.
The two zero-fifth/fourth17 cases are passed to their exact exclusions.
Every prior history and actual row is retained; no predecessor is selected again. -/
namespace P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction
open P196.Actual196NongrowthAdjacency.TenFourFifteenSeventeenZeroExclusion
open P196.Actual196NongrowthAdjacency.TenFourSixSeventeenZeroTailExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def EightOrNineFinalGrowingSources (q : Nat → Nat) : Prop :=
  ZeroRestrictedFinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))

theorem actual_final_eight_or_nine_restriction
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (families : ZeroRestrictedFinalGrowingSources (columnSum d W)) :
    EightOrNineFinalGrowingSources (columnSum d W) := by
  have retained := families
  refine ⟨retained,?_⟩
  rcases families.2 with eight | zero | nine
  · exact Or.inl eight
  · obtain ⟨b,r,hb,hr,word⟩ := zero
    rcases (show b=0 ∨ b=1 by omega) with bZero | bOne
    · have head : wordPrefix (columnSum d W) 6=[10,4,6,17,0,6+9*r] := by
        simpa only [bZero,Nat.mul_zero,Nat.add_zero] using word
      exact False.elim
        (actual_ten_four_six_seventeen_zero_tail_impossible t W r d room hr can head)
    · have head := congrArg (fun xs : List Nat => xs.take 5) word
      change wordPrefix (columnSum d W) 5=[10,4,6+9*b,17,0] at head
      rw [bOne] at head
      exact False.elim
        (actual_ten_four_fifteen_seventeen_zero_impossible t W d (by omega) can head)
  · exact Or.inr nine

def EightOrNineFinalFourStepHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  ZeroRestrictedFinalFourStepHistory t W d ∧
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
    EightOrNineFinalGrowingSources (columnSum f F) ∧
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1

theorem refine_final_eight_or_nine_four_step_history
    (t W : Nat) (d : Nat → Nat) (history : ZeroRestrictedFinalFourStepHistory t W d) :
    EightOrNineFinalFourStepHistory t W d := by
  have retained := history
  have currentRoom : 7≤W := history.1.1.2.2.1
  obtain ⟨_parent,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,families,tail⟩ := history
  have restricted := actual_final_eight_or_nine_restriction
    ((((t-1)-1)-1)-1) F f (by omega) stepF.1 families
  exact ⟨retained,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,restricted,tail⟩

def EightOrNineC01EightStepHistory (t W : Nat) (d : Nat → Nat) (n : Nat) : Prop :=
  ZeroRestrictedC01EightStepHistory t W d n ∧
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
    EightOrNineFinalFourStepHistory ((((t-1)-1)-1)-1) F f

theorem refine_c01_eight_or_nine_eight_step_history
    (t W : Nat) (d : Nat → Nat) (n : Nat)
    (history : ZeroRestrictedC01EightStepHistory t W d n) :
    EightOrNineC01EightStepHistory t W d n := by
  have retained := history
  obtain ⟨_parent,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,wordF,tail,final⟩ := history
  have restricted := refine_final_eight_or_nine_four_step_history
    ((((t-1)-1)-1)-1) F f final
  exact ⟨retained,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,wordF,tail,restricted⟩

theorem actual_c01_eight_or_nine_restricted_history
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    EightOrNineC01EightStepHistory t W d n := by
  exact refine_c01_eight_or_nine_eight_step_history t W d n
    (actual_c01_zero_restricted_eight_step_history t W n d room hn can word)

#print axioms actual_final_eight_or_nine_restriction
#print axioms refine_final_eight_or_nine_four_step_history
#print axioms refine_c01_eight_or_nine_eight_step_history
#print axioms actual_c01_eight_or_nine_restricted_history
end P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction
