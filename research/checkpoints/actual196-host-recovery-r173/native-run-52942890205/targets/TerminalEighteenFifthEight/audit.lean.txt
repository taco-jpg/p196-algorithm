import P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroPrehistory Actual196TwoFourteenPZeroAZero
open Actual196TwoFourteenPZeroAZeroGrowing
open Actual196TwoFourteenPZeroEndpointNext
open Actual196TwoFourteenPZeroWidthBoundary
open P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
open P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight

example
    (t W : Nat) (d : Nat → Nat)
    (history : TerminalEighteenHistory t W d) :
    IncomingHistory t W 18 d :=
  P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight.terminal_eighteen_preserves_incoming t W d history

example
    (t W : Nat) (d : Nat → Nat)
    (history : IncomingHistory t W 18 d)
    (fifth : columnSum d W 4=8) :
    IncomingHistory t W 18 d ∧ 12≤W ∧ TerminalEighteenHistory t W d :=
  P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight.refine_supplied_terminal_eighteen t W d history fifth

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,10,18,18,8]) :
    IncomingHistory t W 18 d ∧ 12≤W ∧ TerminalEighteenHistory t W d :=
  P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight.actual_terminal_eighteen_fifth_eight t W d room can word

example (t W : Nat) (d : Nat → Nat) :
  TerminalEighteenHistory t W d ↔
  (∃ (e : Nat → Nat) (K x a n : Nat) (f : Nat → Nat) (J y v : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=W ∧ 6≤K ∧
    nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 4=[10,18,18,x] ∧
    OverflowTail [10,18,18] (segment (columnSum e K) 1 3) 10 1 1 ∧
    AZeroTenPrevious (t-1) K 1 1 x e ∧
    SameNongrowingFourStep (t-1) K e f J [10,18,18,x] [5,9,9,y] ∧
    2≤t ∧ J=K ∧ a<2 ∧ n<2 ∧ y<10 ∧ v<2 ∧
    x+9=18+9*a ∧ x=2*y+v ∧ IncomingFourthCases 18 a y v ∧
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
    columnSum d W 4+9+a=18+n+(columnSum e K 4+a)%10 ∧
    a=1 ∧ n=0 ∧ x=18 ∧ y=9 ∧ v=0 ∧ 11≤K ∧
    wordPrefix (columnSum e K) 5=[10,18,18,18,9] ∧
    wordPrefix (columnSum f J) 5=[5,9,9,9,4] ∧
    DecimalDigits.carry (columnSum e K) 5=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=0 ∧
    DecimalDigits.carry (columnSum f J) 5=0 ∧
    DecimalDigits.carry (columnSum f J) (J-5)=1 ∧
    (P196.Actual196NongrowthAdjacency.FiveNineNineNineFourIncoming.IncomingHistory
       ((t-1)-1) J f ∧
     P196.Actual196NongrowthAdjacency.FiveNineNineNineFourHighFifth.NongrowingIncomingHistory
       ((t-1)-1) J f)) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight.terminal_eighteen_preserves_incoming
#print axioms P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight.refine_supplied_terminal_eighteen
#print axioms P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight.actual_terminal_eighteen_fifth_eight
