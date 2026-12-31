import P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth

namespace P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth.ImportedAudit

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming
open P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth

set_option autoImplicit false

#check @actual_fourteen_thirteen_five_four_zero_sixth_le_two
#check @refine_supplied_high_fifth_incoming

example (t W : Nat) (d : Nat → Nat) (hW : 7≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[14,13,5,4,0]) :
    columnSum d W 5≤2 :=
  actual_fourteen_thirteen_five_four_zero_sixth_le_two t W d hW can word

example (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (history : IncomingHistory t W d)
    (high5 : DecimalDigits.carry (columnSum d W) (W-5)=1) :
    IncomingHistory t W d ∧ NongrowingIncomingHistory t W d :=
  refine_supplied_high_fifth_incoming t W d can history high5

example (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (history : IncomingHistory t W d)
    (high5 : DecimalDigits.carry (columnSum d W) (W-5)=1) :
    IncomingHistory t W d :=
  (refine_supplied_high_fifth_incoming t W d can history high5).1

example (t W : Nat) (d : Nat → Nat) :
    NongrowingIncomingHistory t W d ↔
    ∃ (e : Nat → Nat) (K : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ Admissible K (columnSum e K) ∧
      7≤K ∧ 1≤t ∧ nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧ K=W ∧
      wordPrefix (columnSum e K) 5∈NongrowingSources ∧
      NoOverflow [5,9,9,9,4] (wordPrefix (columnSum e K) 5) 0 0 := Iff.rfl

#print axioms actual_fourteen_thirteen_five_four_zero_sixth_le_two
#print axioms refine_supplied_high_fifth_incoming

end P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth.ImportedAudit
