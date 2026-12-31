import P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory
set_option autoImplicit false
set_option Elab.async false

example (t W r : Nat) (d : Nat → Nat) :
    ZeroEightThreeStepHistory t W r d = (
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
    NoOverflow [2,11,1,2,0,1+2*r] (wordPrefix (columnSum c C) 6) 0 0) := rfl

example (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    PreviousColumnRow t L d e K mode = (
  Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := rfl

example
    (t W r : Nat) (d : Nat → Nat) (room : 6≤W) (hr : r<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,8,0,6+9*r]) :
    ZeroEightThreeStepHistory t W r d := by
  exact P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory.actual_zero_eight_three_step_history t W r d room hr can word

#print axioms P196.Actual196NongrowthAdjacency.C01ZeroEightThreeStepHistory.actual_zero_eight_three_step_history
