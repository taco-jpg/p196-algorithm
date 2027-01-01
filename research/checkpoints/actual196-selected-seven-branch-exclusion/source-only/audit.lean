import P196.Actual196NongrowthAdjacency.SelectedSevenBranchExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSelectedSevenHistory
open P196.Actual196NongrowthAdjacency.SelectedSevenBranchExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,7,9,11,9]) : False :=
  actual_five_seven_seven_nine_eleven_nine_impossible t W d room can word

#print axioms actual_five_seven_seven_nine_eleven_nine_impossible

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,15,9,2,9]) : False :=
  actual_ten_fourteen_fifteen_nine_two_nine_impossible t W d room can word

#print axioms actual_ten_fourteen_fifteen_nine_two_nine_impossible

example
    (t W : Nat) (d : Nat → Nat)
    (history : SelectedSevenEarlierHistory t W d) : False :=
  selected_seven_earlier_history_impossible t W d history

#print axioms selected_seven_earlier_history_impossible

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,12,12,9,3,7]) : False :=
  actual_ten_twelve_twelve_nine_three_seven_impossible t W d room can word

#print axioms actual_ten_twelve_twelve_nine_three_seven_impossible
