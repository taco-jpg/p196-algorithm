import P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory
set_option autoImplicit false
set_option Elab.async false

#check P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory.refine_supplied_five_eight_small_third_history
#print axioms P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory.refine_supplied_five_eight_small_third_history
example
    (t W b mode : Nat) (d e : Nat → Nat) (K : Nat)
    (bbit : b<2) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[5,8,2+4*b])
    (previous : PreviousColumnRow t W d e K mode) :
    SelectedGrowingHistory t W b mode d e K := by
  exact P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory.refine_supplied_five_eight_small_third_history t W b mode d e K bbit room can word previous

#check P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory.actual_five_eight_small_third_growing_history
#print axioms P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory.actual_five_eight_small_third_growing_history
example
    (t W b : Nat) (d : Nat → Nat) (bbit : b<2) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 3=[5,8,2+4*b]) :
    ∃ e K, SelectedGrowingHistory t W b 1 d e K := by
  exact P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory.actual_five_eight_small_third_growing_history t W b d bbit room can word

example
    (t W b mode : Nat) (d e : Nat → Nat) (K : Nat) :
    P196.Actual196NongrowthAdjacency.FiveEightSmallThirdGrowingHistory.SelectedGrowingHistory t W b mode d e K ↔
      (PreviousColumnRow t W d e K mode ∧ mode=1 ∧ b=1 ∧
    K+1=W ∧ 4≤W ∧ 3≤K ∧
    ∃ p q, p<2 ∧ q<2 ∧
      wordPrefix (columnSum e K) 3=[14,3+9*p,3+9*q] ∧
      OverflowTail [8,6] (segment (columnSum e K) 1 2) 14 1 1) := Iff.rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
      (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := Iff.rfl

