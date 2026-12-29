import P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming

namespace P196.Root95OneEightEightNineAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[10,7,10,17]) : False := by
  exact P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming.actual196_ten_seven_ten_seventeen_impossible k W d hW hcanon hprefix

example
    (k W : Nat) (d : Nat → Nat) (hW : 8≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,8,8,9]) :
    ∃ (e : Nat → Nat) (K p r : Nat),
      Canonical (orbit 196 (k-1)) e K ∧ Admissible K (columnSum e K) ∧
      K+1=W ∧ 7≤K ∧ p<2 ∧ r<2 ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[10,7+9*p,10,8+9*r] ∧
      DecimalDigits.carry (columnSum e K) 1=1 ∧
      DecimalDigits.carry (columnSum e K) 2=p ∧
      DecimalDigits.carry (columnSum e K) 3=1 ∧
      DecimalDigits.carry (columnSum e K) 4=r ∧
      DecimalDigits.carry (columnSum e K) (K-1)=p ∧
      DecimalDigits.carry (columnSum e K) (K-2)=1 ∧
      DecimalDigits.carry (columnSum e K) (K-3)=r ∧
      OverflowTail [8,8,9] (segment (columnSum e K) 1 3) 10 1 1 ∧
      (p=0 → r=0) ∧ (K=7 → r=0) := by
  exact P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming.actual196_one_eight_eight_nine_growing_selection k W d hW hcanon hprefix

end P196.Root95OneEightEightNineAudit

#print axioms P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming.actual196_ten_seven_ten_seventeen_impossible
#print axioms P196.Actual196NongrowthAdjacency.OneEightEightNineIncoming.actual196_one_eight_eight_nine_growing_selection
