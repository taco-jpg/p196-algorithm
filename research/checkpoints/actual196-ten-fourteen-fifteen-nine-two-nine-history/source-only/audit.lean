import P196.Actual196NongrowthAdjacency.TenFourteenFifteenNineTwoNineHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenFourteenFifteenNineTwoNineHistory
set_option autoImplicit false
set_option Elab.async false

example (t W : Nat) (d : Nat → Nat) :
    NongrowingHistory t W d ↔ (Canonical (orbit 196 t) d W ∧ 6≤W ∧ 0<t ∧ 7≤W ∧
  wordPrefix (columnSum d W) 6=[10,14,15,9,2,9] ∧
  ∃ e : Nat → Nat,
    Canonical (orbit 196 (t-1)) e W ∧
    Admissible W (columnSum e W) ∧
    DecimalDigits.carry (columnSum e W) W=0 ∧
    nextWidth (columnSum e W) W=W ∧
    (∀ i, i<W → nextColumns (columnSum e W) W i=columnSum d W i) ∧
    NoOverflow [10,14,15,9,2,9] (wordPrefix (columnSum e W) 6) 0 0 ∧
    wordPrefix (columnSum e W) 6=[5,7,7,9,11,9]) := Iff.rfl

example
    (s : List Nat) (history : NoOverflow [10,14,15,9,2,9] s 0 0) :
    s=[5,7,7,9,11,4] ∨ s=[5,7,7,9,11,9] ∨ s=[5,7,7,14,10,14] :=
  nongrowing_ten_fourteen_fifteen_nine_two_nine_sources s history

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,7,9,11,4]) : False :=
  actual_five_seven_seven_nine_eleven_four_impossible t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,7,14,10,14]) : False :=
  actual_five_seven_seven_fourteen_ten_fourteen_impossible t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,15,9,2,9]) :
    NongrowingHistory t W d :=
  actual_ten_fourteen_fifteen_nine_two_nine_history t W d room can word

#print axioms nongrowing_ten_fourteen_fifteen_nine_two_nine_sources
#print axioms actual_five_seven_seven_nine_eleven_four_impossible
#print axioms actual_five_seven_seven_fourteen_ten_fourteen_impossible
#print axioms actual_ten_fourteen_fifteen_nine_two_nine_history
