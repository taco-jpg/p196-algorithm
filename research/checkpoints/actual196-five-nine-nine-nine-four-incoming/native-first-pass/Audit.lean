import P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming
set_option autoImplicit false
set_option Elab.async false

example : NongrowingSources =
    [[2,9,9,9,12],[2,14,14,4,2],[2,14,14,9,1]] := by rfl

example (t W : Nat) (d : Nat → Nat) :
    IncomingHistory t W d ↔
    ∃ (e : Nat → Nat) (K : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
    7≤K ∧ 1≤t ∧ nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    ((DecimalDigits.carry (columnSum e K) K=0 ∧ K=W ∧
        wordPrefix (columnSum e K) 5∈NongrowingSources ∧
        NoOverflow [5,9,9,9,4] (wordPrefix (columnSum e K) 5) 0 0) ∨
     (DecimalDigits.carry (columnSum e K) K=1 ∧ K+1=W ∧
        wordPrefix (columnSum e K) 5=[14,13,5,4,0] ∧
        OverflowTail [9,9,9,4] (segment (columnSum e K) 1 4) 14 1 1)) := by rfl

example
    (t W : Nat) (d : Nat → Nat) (hW : 8≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[5,9,9,9,4]) :
    IncomingHistory t W d := by
  exact actual_five_nine_nine_nine_four_incoming t W d hW can word

#print axioms actual_five_nine_nine_nine_four_incoming
