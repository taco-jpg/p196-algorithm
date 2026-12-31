import P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000

example
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 2=[14,4]) :
    columnSum d W 2=18 ∧
      ∃ (e : Nat → Nat) (K : Nat),
        Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
        K=W ∧ 5≤K ∧ nextWidth (columnSum e K) K=W ∧
        (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
        carry (columnSum e K) K=0 ∧
        wordPrefix (columnSum e K) 3=[7,2,9] ∧
        SevenColumn.NoOverflow [14,4,18,columnSum d W 3]
          (wordPrefix (columnSum e K) 4) 0 0 :=
  P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_third_history k W d hW hcanon hprefix

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,4,0]) : False :=
  P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_zero_impossible k W d hcanon hprefix

example
    (k W a b : Nat) (d : Nat → Nat)
    (ha : a<2) (hba : b≤a)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[14,4+9*a,9*b]) : a=1 :=
  P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_plus_zero_nine_select_high k W a b d ha hba hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_third_history
#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_zero_impossible
#print axioms P196.Actual196NongrowthAdjacency.FourteenFourThirdEighteen.actual196_fourteen_four_plus_zero_nine_select_high
