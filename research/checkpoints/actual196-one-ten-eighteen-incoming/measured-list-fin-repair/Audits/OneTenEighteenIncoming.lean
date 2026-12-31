import P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

example (t W U : Nat) (d : Nat → Nat) :
    IncomingHistory t W U d ↔ (∃ (e : Nat → Nat) (K x a n : Nat) (f : Nat → Nat) (J y v : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=W ∧ 6≤K ∧
    nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[10,18,18,x] ∧
    OverflowTail [10,18,U] (segment (columnSum e K) 1 3) 10 1 1 ∧
    AZeroTenPrevious (t-1) K 1 1 x e ∧
    SameNongrowingFourStep (t-1) K e f J [10,18,18,x] [5,9,9,y] ∧
    2≤t ∧ J=K ∧ a<2 ∧ n<2 ∧ y<10 ∧ v<2 ∧
    x+9=U+9*a ∧ x=2*y+v ∧ IncomingFourthCases U a y v ∧
    DecimalDigits.carry (columnSum e K) 1=1 ∧
    DecimalDigits.carry (columnSum e K) 2=1 ∧
    DecimalDigits.carry (columnSum e K) 3=1 ∧
    DecimalDigits.carry (columnSum e K) 4=a ∧
    DecimalDigits.carry (columnSum e K) (K-1)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-2)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-3)=a ∧
    DecimalDigits.carry (columnSum e K) (K-4)=n ∧
    DecimalDigits.carry (columnSum f J) 1=0 ∧
    DecimalDigits.carry (columnSum f J) 2=0 ∧
    DecimalDigits.carry (columnSum f J) 3=0 ∧
    DecimalDigits.carry (columnSum f J) 4=0 ∧
    DecimalDigits.carry (columnSum f J) (J-1)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-2)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-3)=0 ∧
    DecimalDigits.carry (columnSum f J) (J-4)=v ∧
    columnSum d W 4+9+a=U+n+(columnSum e K 4+a)%10) := Iff.rfl

example
    (t W U : Nat) (d : Nat → Nat) (hU : SelectedFourth U)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,U])
    (history : OneTenHighGrowingPrevious t W 1 U d) :
    (OneTenHighGrowingPrevious t W 1 U d ∧ IncomingHistory t W U d) ∧
      U≤columnSum d W 4+10 ∧ columnSum d W 4≤U+1 :=
  refine_supplied_one_ten_eighteen_incoming t W U d hU word history

example
    (t W U : Nat) (d : Nat → Nat) (hW : 5≤W) (hU : SelectedFourth U)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,U]) :
    (OneTenHighGrowingPrevious t W 1 U d ∧ IncomingHistory t W U d) ∧
      U≤columnSum d W 4+10 ∧ columnSum d W 4≤U+1 :=
  actual_one_ten_eighteen_incoming t W U d hW hU can word

example (t W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,11]) :
    (OneTenHighGrowingPrevious t W 1 11 d ∧ IncomingHistory t W 11 d) ∧
      11≤columnSum d W 4+10 ∧ columnSum d W 4≤11+1 :=
  actual_one_ten_eighteen_incoming t W 11 d hW
    (by unfold SelectedFourth; omega) can word

example (t W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,12]) :
    (OneTenHighGrowingPrevious t W 1 12 d ∧ IncomingHistory t W 12 d) ∧
      12≤columnSum d W 4+10 ∧ columnSum d W 4≤12+1 :=
  actual_one_ten_eighteen_incoming t W 12 d hW
    (by unfold SelectedFourth; omega) can word

example (t W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,13]) :
    (OneTenHighGrowingPrevious t W 1 13 d ∧ IncomingHistory t W 13 d) ∧
      13≤columnSum d W 4+10 ∧ columnSum d W 4≤13+1 :=
  actual_one_ten_eighteen_incoming t W 13 d hW
    (by unfold SelectedFourth; omega) can word

example (t W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,17]) :
    (OneTenHighGrowingPrevious t W 1 17 d ∧ IncomingHistory t W 17 d) ∧
      17≤columnSum d W 4+10 ∧ columnSum d W 4≤17+1 :=
  actual_one_ten_eighteen_incoming t W 17 d hW
    (by unfold SelectedFourth; omega) can word

example (t W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,10,18,18]) :
    (OneTenHighGrowingPrevious t W 1 18 d ∧ IncomingHistory t W 18 d) ∧
      18≤columnSum d W 4+10 ∧ columnSum d W 4≤18+1 :=
  actual_one_ten_eighteen_incoming t W 18 d hW
    (by unfold SelectedFourth; omega) can word

example
    (t W c : Nat) (d : Nat → Nat) (hW : 5≤W) (hc : c<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[12,7,13,2+9*c]) : False :=
  actual_twelve_seven_thirteen_two_eleven_impossible t W c d hW hc can word

example (t W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[12,7,13,2]) : False :=
  actual_twelve_seven_thirteen_two_eleven_impossible t W 0 d hW (by decide) can word

example (t W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[12,7,13,11]) : False :=
  actual_twelve_seven_thirteen_two_eleven_impossible t W 1 d hW (by decide) can word

#print axioms refine_supplied_one_ten_eighteen_incoming
#print axioms actual_one_ten_eighteen_incoming
#print axioms actual_twelve_seven_thirteen_two_eleven_impossible
