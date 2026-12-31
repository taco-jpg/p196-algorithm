import P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction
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
open P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction
open P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory

open P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction

#check @P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.actual_final_eight_or_nine_restriction
example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (families : ZeroRestrictedFinalGrowingSources (columnSum d W)) :
    EightOrNineFinalGrowingSources (columnSum d W) := by
  exact P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.actual_final_eight_or_nine_restriction t W d room can families
#print axioms P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.actual_final_eight_or_nine_restriction

#check @P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.refine_final_eight_or_nine_four_step_history
example
    (t W : Nat) (d : Nat → Nat) (history : ZeroRestrictedFinalFourStepHistory t W d) :
    EightOrNineFinalFourStepHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.refine_final_eight_or_nine_four_step_history t W d history
#print axioms P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.refine_final_eight_or_nine_four_step_history

#check @P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.refine_c01_eight_or_nine_eight_step_history
example
    (t W : Nat) (d : Nat → Nat) (n : Nat)
    (history : ZeroRestrictedC01EightStepHistory t W d n) :
    EightOrNineC01EightStepHistory t W d n := by
  exact P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.refine_c01_eight_or_nine_eight_step_history t W d n history
#print axioms P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.refine_c01_eight_or_nine_eight_step_history

#check @P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.actual_c01_eight_or_nine_restricted_history
example
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    EightOrNineC01EightStepHistory t W d n := by
  exact P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.actual_c01_eight_or_nine_restricted_history t W n d room hn can word
#print axioms P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.actual_c01_eight_or_nine_restricted_history

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.EightOrNineFinalGrowingSources q ↔ (
  ZeroRestrictedFinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))) := by rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.EightOrNineFinalFourStepHistory t W d ↔ (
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
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1) := by rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.EightOrNineC01EightStepHistory t W d n ↔ (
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
    EightOrNineFinalFourStepHistory ((((t-1)-1)-1)-1) F f) := by rfl

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction.ZeroRestrictedFinalGrowingSources q ↔ (
  RestrictedFinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ b r, b<2 ∧ r<2 ∧ wordPrefix q 6=[10,4,6+9*b,17,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))) := by rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction.ZeroRestrictedFinalFourStepHistory t W d ↔ (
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
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1) := by rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction.ZeroRestrictedC01EightStepHistory t W d n ↔ (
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
    ZeroRestrictedFinalFourStepHistory ((((t-1)-1)-1)-1) F f) := by rfl

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.RestrictedFinalGrowingSources q ↔ (
  FinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ a b r, a<2 ∧ b<2 ∧ r<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))) := by rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.RestrictedFinalFourStepHistory t W d ↔ (
  FinalFourStepHistory t W d ∧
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
    RestrictedFinalGrowingSources (columnSum f F) ∧
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1) := by rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.RestrictedC01EightStepHistory t W d n ↔ (
  C01EightStepHistory t W d n ∧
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
    RestrictedFinalFourStepHistory ((((t-1)-1)-1)-1) F f) := by rfl

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalRowHistory.FinalGrowingSources q ↔ (
    (∃ a b c r, a<2 ∧ b<2 ∧ c<2 ∧ r<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,8+9*c,0,6+9*r]) ∨
  (∃ a b, a<2 ∧ b<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15])) := by rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalRowHistory.FinalFourStepHistory t W d ↔ (
    Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 6=[10,4,9,9,10,18] ∧
  7≤W ∧ 4≤t ∧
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
    FinalGrowingSources (columnSum f F) ∧
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1) := by rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalRowHistory.C01EightStepHistory t W d n ↔ (
    P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.C01FourStepHistory t W d n ∧
  8≤t ∧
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
    FinalFourStepHistory ((((t-1)-1)-1)-1) F f) := by rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.C01FourStepHistory t W d n ↔ (
    Canonical (orbit 196 t) d W ∧ n<2 ∧
  wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n] ∧
  12≤W ∧ 4≤t ∧ n=0 ∧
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
    OverflowTail [5,14,9,0,10] (segment (columnSum f F) 1 5) 10 1 1) := by rfl

example (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔ (
  Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl
