import P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction
import P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion

/-! Source-only tightening on the SAME actual C01 final witnesses.
The entire prior restricted history remains the first conjunct at every level.
The zero-fifth family has second4; the fifth-nine alternatives are retained.
-/
namespace P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.C01FinalRowHistory
open P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction
open P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def ZeroRestrictedFinalGrowingSources (q : Nat → Nat) : Prop :=
  RestrictedFinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ b r, b<2 ∧ r<2 ∧ wordPrefix q 6=[10,4,6+9*b,17,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))

theorem actual_final_zero_family_restriction
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (families : RestrictedFinalGrowingSources (columnSum d W)) :
    ZeroRestrictedFinalGrowingSources (columnSum d W) := by
  have retained := families
  refine ⟨retained,?_⟩
  rcases families.2 with eight | zero | nine
  · exact Or.inl eight
  · obtain ⟨a,b,r,ha,hb,hr,order,word⟩ := zero
    have aZero : a=0 := by
      apply Decidable.byContradiction
      intro notZero
      have aOne : a=1 := by omega
      have bOne : b=1 := by omega
      have five := congrArg (fun xs : List Nat => xs.take 5) word
      change wordPrefix (columnSum d W) 5=[10,4+9*a,6+9*b,17,0] at five
      rw [aOne,bOne] at five
      exact actual_ten_thirteen_fifteen_seventeen_zero_impossible t W d can five
    apply Or.inr
    apply Or.inl
    refine ⟨b,r,hb,hr,?_⟩
    rw [aZero] at word
    exact word
  · exact Or.inr (Or.inr nine)

def ZeroRestrictedFinalFourStepHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  RestrictedFinalFourStepHistory t W d ∧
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
    ZeroRestrictedFinalGrowingSources (columnSum f F) ∧
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1

theorem refine_final_zero_four_step_history
    (t W : Nat) (d : Nat → Nat) (history : RestrictedFinalFourStepHistory t W d) :
    ZeroRestrictedFinalFourStepHistory t W d := by
  have retained := history
  obtain ⟨_parent,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,families,tail⟩ := history
  have restricted := actual_final_zero_family_restriction
    ((((t-1)-1)-1)-1) F f stepF.1 families
  exact ⟨retained,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,restricted,tail⟩

def ZeroRestrictedC01EightStepHistory (t W : Nat) (d : Nat → Nat) (n : Nat) : Prop :=
  RestrictedC01EightStepHistory t W d n ∧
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
    ZeroRestrictedFinalFourStepHistory ((((t-1)-1)-1)-1) F f

theorem refine_c01_zero_eight_step_history
    (t W : Nat) (d : Nat → Nat) (n : Nat)
    (history : RestrictedC01EightStepHistory t W d n) :
    ZeroRestrictedC01EightStepHistory t W d n := by
  have retained := history
  obtain ⟨_parent,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,wordF,tail,final⟩ := history
  have restricted := refine_final_zero_four_step_history
    ((((t-1)-1)-1)-1) F f final
  exact ⟨retained,a,A,b,B,c,C,f,F,
    stepA,widthA,wordA,noA,stepB,widthB,wordB,noB,
    stepC,widthC,wordC,noC,stepF,widthF,wordF,tail,restricted⟩

theorem actual_c01_zero_restricted_eight_step_history
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    ZeroRestrictedC01EightStepHistory t W d n := by
  exact refine_c01_zero_eight_step_history t W d n
    (actual_c01_restricted_eight_step_history t W n d room hn can word)

#print axioms actual_final_zero_family_restriction
#print axioms refine_final_zero_four_step_history
#print axioms refine_c01_zero_eight_step_history
#print axioms actual_c01_zero_restricted_eight_step_history

end P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction
