import P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection
open P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming
set_option autoImplicit false
set_option Elab.async false

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[10,18,9])
    (hfourth : columnSum d W 3=11 ∨ columnSum d W 3=12) :
    ElevenTwelveHistory k W d := by
  exact P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming.actual196_ten_eighteen_nine_eleven_twelve_incoming_history k W d hcanon hprefix hfourth

#check P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming.actual196_ten_eighteen_nine_eleven_twelve_incoming_history
#print P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming.FifteenEarlierHistory
#print P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming.HighEarlierHistory
#print P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming.SelectedEarlierHistory
#print P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming.ElevenTwelveHistory
#print axioms P196.Actual196NongrowthAdjacency.TenEighteenNineElevenTwelveIncoming.actual196_ten_eighteen_nine_eleven_twelve_incoming_history
