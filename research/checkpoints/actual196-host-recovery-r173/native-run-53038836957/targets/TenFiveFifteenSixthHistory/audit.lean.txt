import P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent124.FastPred Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open P196.Actual196NongrowthAdjacency.TenFiveFifteenNongrowingMode
open P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthLocal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory

example (t W : Nat) (d : Nat → Nat) (n : Nat) :
    C01FourStepHistory t W d n ↔ (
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
    PreviousColumnRow t L d e K mode ↔ (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

example
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    C01FourStepHistory t W d n := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.actual_c01_four_step_history t W n d room hn can word

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.actual_c01_four_step_history

example
    (t W n : Nat) (d : Nat → Nat) (room : 6≤W) (hn : n<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,5,15,17,9,7+n]) :
    n=0 ∧ 12≤W := by
  exact P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.actual_c01_sixth_zero_and_width_twelve t W n d room hn can word

#print axioms P196.Actual196NongrowthAdjacency.TenFiveFifteenSixthHistory.actual_c01_sixth_zero_and_width_twelve
