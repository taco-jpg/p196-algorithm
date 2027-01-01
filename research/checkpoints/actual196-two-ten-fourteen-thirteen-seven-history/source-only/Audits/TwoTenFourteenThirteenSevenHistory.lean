import P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory
set_option autoImplicit false
set_option Elab.async false

example
    (s : List Nat) (history : OverflowTail [10,14,13,7] s 11 1 1) :
    ∃ p v w u, p<2 ∧ v<2 ∧ w<2 ∧ u<2 ∧ u≤w ∧
      s=[8+9*p,6+9*v,7+9*w,9*u] := by
  exact P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory.growing_seven_source s history
#print axioms P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory.growing_seven_source

example
    (t L : Nat) (d e : Nat → Nat) (K : Nat)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[2,10,14,13,7])
    (previous : PreviousColumnRow t L d e K 1) :
    GrowingSevenHistory t L d e K := by
  exact P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory.refine_supplied_growing_seven_history t L d e K room can word previous
#print axioms P196.Actual196NongrowthAdjacency.TwoTenFourteenThirteenSevenHistory.refine_supplied_growing_seven_history

example (t L : Nat) (d e : Nat → Nat) (K : Nat) :
  GrowingSevenHistory t L d e K ↔
    (Canonical (orbit 196 t) d L ∧ 6≤L ∧
  wordPrefix (columnSum d L) 5=[2,10,14,13,7] ∧
  PreviousColumnRow t L d e K 1 ∧ K+1=L ∧ 6≤K ∧
  OverflowTail [10,14,13,7] (segment (columnSum e K) 1 4) 11 1 1 ∧
  ∃ v w u, v<2 ∧ w<2 ∧ u<2 ∧ u≤w ∧
    wordPrefix (columnSum e K) 5=[11,8,6+9*v,7+9*w,9*u] ∧
    ∃ f H, PreviousColumnRow (t-1) K e f H 0 ∧ H=K) := by rfl

example (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
  PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=mode) := by rfl
