import P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.FiveSevenSevenSixthGrowingBounds
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (K V : Nat)
    (ad : Admissible K q) (room : 6≤K) (mode : carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[5,7,7,9,11,V]) :
    6≤V :=
  growing_five_seven_seven_nine_eleven_sixth_lower q K V ad room mode word

example
    (q : Nat → Nat) (K V : Nat)
    (ad : Admissible K q) (room : 6≤K) (mode : carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[5,7,7,14,10,V]) :
    V≤11 :=
  growing_five_seven_seven_fourteen_ten_sixth_upper q K V ad room mode word

#print axioms growing_five_seven_seven_nine_eleven_sixth_lower
#print axioms growing_five_seven_seven_fourteen_ten_sixth_upper
