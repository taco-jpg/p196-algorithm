import P196.Actual196NongrowthAdjacency.ZeroGapOneFiveTenTwelveElevenSixthBound

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapOneFiveTenTwelveElevenSixthBound

set_option autoImplicit false
set_option Elab.async false

example
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 6 ≤ V)
    (h0 : nextColumns v V 0 = 1)
    (h1 : nextColumns v V 1 = 5)
    (h2 : nextColumns v V 2 = 10)
    (h3 : nextColumns v V 3 = 12)
    (h4 : nextColumns v V 4 = 11) :
    nextColumns v V 5 ≤ 15 := by
  exact one_five_ten_twelve_eleven_sixth_le_fifteen v V hv hV h0 h1 h2 h3 h4

example
    (v : Nat → Nat) (V : Nat)
    (hv : Admissible V v) (hV : 6 ≤ V)
    (h0 : nextColumns v V 0 = 1)
    (h1 : nextColumns v V 1 = 5)
    (h2 : nextColumns v V 2 = 10)
    (h3 : nextColumns v V 3 = 12)
    (h4 : nextColumns v V 4 = 11)
    (h5 : nextColumns v V 5 = 16) :
    False := by
  exact one_five_ten_twelve_eleven_sixteen_false v V hv hV h0 h1 h2 h3 h4 h5

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOneFiveTenTwelveElevenSixthBound.one_five_ten_twelve_eleven_sixth_le_fifteen
#print axioms P196.Actual196NongrowthAdjacency.ZeroGapOneFiveTenTwelveElevenSixthBound.one_five_ten_twelve_eleven_sixteen_false
