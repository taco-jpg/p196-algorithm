import P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroAZero Actual196TwoFourteenPZeroAZeroGrowing
open Actual196FourteenSourceEighteenNongrowingReturn (EarlierFourteen)
open Actual196FourteenSourceNineReturnSlice (FiveTwelveGrowingPorts)
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.OneTenEighteenIncoming
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenEarlierFifths
open P196.Actual196NongrowthAdjacency.FiveSevenNineFourteenThirteenGrowingFifths

open P196.Actual196NongrowthAdjacency.FiveSevenGrowingOneHighZeroFifths
open P196.Actual196NongrowthAdjacency.TerminalEighteenFifthEight
open P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen
set_option autoImplicit false
set_option Elab.async false

example
    (t K H N c m u : Nat) (e f g : Nat → Nat)
    (ports : OneHighZeroFifthPorts t K H N c m u e f g)
    (one : c=1) :
    OneHighZeroFifthPorts t K H N c m u e f g ∧
      12≤N ∧ TerminalEighteenHistory ((((t-7)-1)-1)-1) N g :=
  P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.refine_supplied_terminal_ports t K H N c m u e f g ports one

#print axioms P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.refine_supplied_terminal_ports

example
    (t L J7 c m u : Nat) (e7 : Nat → Nat)
    (history : TerminalFifthHistory t L J7 c m u e7) :
    OneHighZeroFifthHistory t L J7 c m u e7 :=
  P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.terminal_history_preserves_fifth_history t L J7 c m u e7 history

#print axioms P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.terminal_history_preserves_fifth_history

example
    (t L J7 c m u : Nat) (e7 : Nat → Nat)
    (history : OneHighZeroFifthHistory t L J7 c m u e7) :
    OneHighZeroFifthHistory t L J7 c m u e7 ∧
      TerminalFifthHistory t L J7 c m u e7 :=
  P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.refine_supplied_terminal_history t L J7 c m u e7 history

#print axioms P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.refine_supplied_terminal_history

example
    (t L J7 c m u : Nat) (e7 : Nat → Nat)
    (history : TerminalFifthHistory t L J7 c m u e7)
    (one : c=1) : 12≤J7 ∧ 15≤L :=
  P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.terminal_history_original_width t L J7 c m u e7 history one

#print axioms P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.terminal_history_original_width

example
    (t L p z r m : Nat) (d : Nat → Nat)
    (history : TerminalGrowingHistory t L p z r m d) :
    OneHighZeroGrowingHistory t L p z r m d :=
  P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.terminal_growing_preserves_history t L p z r m d history

#print axioms P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.terminal_growing_preserves_history

example
    (t L p z r m : Nat) (d : Nat → Nat)
    (history : OneHighZeroGrowingHistory t L p z r m d) :
    OneHighZeroGrowingHistory t L p z r m d ∧
      TerminalGrowingHistory t L p z r m d :=
  P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.refine_supplied_terminal_growing t L p z r m d history

#print axioms P196.Actual196NongrowthAdjacency.OneHighZeroTerminalEighteen.refine_supplied_terminal_growing
