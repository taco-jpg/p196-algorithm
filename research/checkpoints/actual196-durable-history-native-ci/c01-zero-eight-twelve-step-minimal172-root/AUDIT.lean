import P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.C01FinalRowHistory
open P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction
open P196.Actual196NongrowthAdjacency.TenThirteenFifteenSeventeenZeroExclusion
open P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction
open P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
open P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory
open P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
open P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory
open P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (families : EightOrNineFinalGrowingSources (columnSum d W)) :
    ZeroEightOnlyFinalGrowingSources (columnSum d W) := by
  exact P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.actual_final_zero_eight_restriction t W d room can families

example
    (t W : Nat) (d : Nat → Nat)
    (history : EightOrNineFinalFourStepHistory t W d) :
    ZeroEightFinalEightStepHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.refine_final_zero_eight_eight_step_history t W d history

example
    (t W : Nat) (d : Nat → Nat) (n : Nat)
    (history : EightOrNineC01EightStepHistory t W d n) :
    ZeroEightC01TwelveStepHistory t W d n := by
  exact P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.refine_c01_zero_eight_twelve_step_history t W d n history

example
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    ZeroEightC01TwelveStepHistory t W d n := by
  exact P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.actual_c01_zero_eight_twelve_step_history t W n d room hn can word

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.ZeroEightOnlyFinalGrowingSources q = (
  EightOrNineFinalGrowingSources q ∧
  ∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]
    ) := rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.ZeroEightFinalEightStepHistory t W d = (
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
    ) := rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.ZeroEightC01TwelveStepHistory t W d n = (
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
    ) := rfl

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.EightOrNineFinalGrowingSources q = (
ZeroRestrictedFinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))
    ) := rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.EightOrNineFinalFourStepHistory t W d = (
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
    ) := rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalEightOrNineRestriction.EightOrNineC01EightStepHistory t W d n = (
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
    ) := rfl

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction.ZeroRestrictedFinalGrowingSources q = (
RestrictedFinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ b r, b<2 ∧ r<2 ∧ wordPrefix q 6=[10,4,6+9*b,17,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))
    ) := rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction.ZeroRestrictedFinalFourStepHistory t W d = (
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
    ) := rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalZeroFamilyRestriction.ZeroRestrictedC01EightStepHistory t W d n = (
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
    ) := rfl

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.RestrictedFinalGrowingSources q = (
FinalGrowingSources q ∧ (
    (∃ r, r<2 ∧ wordPrefix q 6=[10,4,6,8,0,6+9*r]) ∨
    (∃ a b r, a<2 ∧ b<2 ∧ r<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,0,6+9*r]) ∨
    (∃ a b, a<2 ∧ b<2 ∧ a≤b ∧
      wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15]))
    ) := rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.RestrictedFinalFourStepHistory t W d = (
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
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1
    ) := rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalFamilyRestriction.RestrictedC01EightStepHistory t W d n = (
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
    RestrictedFinalFourStepHistory ((((t-1)-1)-1)-1) F f
    ) := rfl

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalRowHistory.FinalGrowingSources q = (
  (∃ a b c r, a<2 ∧ b<2 ∧ c<2 ∧ r<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,8+9*c,0,6+9*r]) ∨
  (∃ a b, a<2 ∧ b<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,17,9,15])
    ) := rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalRowHistory.FinalFourStepHistory t W d = (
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
    OverflowTail [5,10,14,8,6] (segment (columnSum f F) 1 5) 10 1 1
    ) := rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.C01FinalRowHistory.C01EightStepHistory t W d n = (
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
    FinalFourStepHistory ((((t-1)-1)-1)-1) F f
    ) := rfl

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.C01FourStepHistory t W d n = (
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
    OverflowTail [5,14,9,0,10] (segment (columnSum f F) 1 5) 10 1 1
    ) := rfl

example (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode = (
Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode
    ) := rfl

example (t W r : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01ZeroEightFourStepGrowingHistory.ZeroEightFourStepGrowingHistory t W r d = (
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
    ) := rfl

example (t W r : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory.ZeroEightThreeStepHistory t W r d = (
Canonical (orbit 196 t) d W ∧ r<2 ∧
  wordPrefix (columnSum d W) 6=[10,4,6,8,0,6+9*r] ∧
  7≤W ∧ 4≤t ∧
  ∃ a A b B c C,
    PreviousColumnRow t W d a A 0 ∧ A=W ∧
    wordPrefix (columnSum a A) 6=[5,2,3,4,0,3+4*r] ∧
    NoOverflow [10,4,6,8,0,6+9*r] (wordPrefix (columnSum a A) 6) 0 0 ∧
    PreviousColumnRow (t-1) A a b B 0 ∧ B=A ∧
    wordPrefix (columnSum b B) 6=[2,11,1,2,0,1+2*r] ∧
    NoOverflow [5,2,3,4,0,3+4*r] (wordPrefix (columnSum b B) 6) 0 0 ∧
    PreviousColumnRow ((t-1)-1) B b c C 0 ∧ C=B ∧
    wordPrefix (columnSum c C) 6=[1,5,10,10,9,10+r] ∧
    NoOverflow [2,11,1,2,0,1+2*r] (wordPrefix (columnSum c C) 6) 0 0
    ) := rfl

example (q : Nat → Nat) (K a b c u : Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.FirstFivePorts q K a b c u = (
a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧
    wordPrefix q 5=[10,4+9*a,6+9*b,4+9*c,5+9*u] ∧
    wordPrefix (DecimalDigits.carry q) 6=[0,1,a,b,c,u] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5=[1,a,b,c,u]
    ) := rfl

example (q : Nat → Nat) (K B a b c u v n : Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.SixthPorts q K B a b c u v n = (
FirstFivePorts q K a b c u ∧ v<2 ∧ n<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,5+9*u,B+9*v] ∧
    wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,v] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,u,v,n] ∧
    (K=9 → B=4 ∧ u=1 ∧ c=v) ∧
    (K=10 → B=5 ∧ u=v) ∧
    (K=11 → (B+9*v)%2=0 ∧ n=u)
    ) := rfl

example (t W B : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory.GrowingSixthHistory t W B d = (
Canonical (orbit 196 t) d W ∧ 6≤W ∧ 1≤B ∧ B≤8 ∧
    wordPrefix (columnSum d W) 6=[1,5,10,10,9,5+B] ∧ 0<t ∧ 10≤W ∧
    ∃ e K a b c u v n, 9≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      SixthPorts (columnSum e K) K B a b c u v n
    ) := rfl

#print axioms P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.actual_final_zero_eight_restriction
#print axioms P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.refine_final_zero_eight_eight_step_history
#print axioms P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.refine_c01_zero_eight_twelve_step_history
#print axioms P196.Actual196NongrowthAdjacency.C01FinalZeroEightHistory.actual_c01_zero_eight_twelve_step_history
