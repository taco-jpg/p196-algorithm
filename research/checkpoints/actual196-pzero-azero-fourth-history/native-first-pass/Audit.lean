import P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenOuterDescent Actual196TwoFourteenPZeroAZero
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthScalar
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
set_option autoImplicit false

example
    (t L J7 z r b c n7 K H N w v : Nat) (e7 e f g : Nat → Nat)
    (parent : SuppliedAZeroHistory t L J7 z r b c n7 K H N w v e7 e f g) :
    SuppliedAZeroHistory t L J7 z r b c n7 K H N w v e7 e f g ∧
      AZeroFourthPorts z r b c K H N v e f g :=
  refine_supplied_azero_fourth t L J7 z r b c n7 K H N w v e7 e f g parent

#print axioms refine_supplied_azero_fourth

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (source : PZeroActualSource t L J7 z r 0 b c n7 e7) :
    PZeroActualSource t L J7 z r 0 b c n7 e7 ∧
      AZeroFourthHistory t L J7 z r b c n7 e7 :=
  pzero_azero_fourth_history t L J7 z r b c n7 e7 source

#print axioms pzero_azero_fourth_history

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : AZeroFourthHistory t L J7 z r b c n7 e7) :
    PZeroActualSource t L J7 z r 0 b c n7 e7 ∧
    ∃ e K,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,7,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] ∧
      AZeroTwoPrevious ((t-7)-1) K z b (10*b+(1+3*z+2*r+9*c)/2) e :=
  azero_fourth_history_preserves_accepted t L J7 z r b c n7 e7 history

#print axioms azero_fourth_history_preserves_accepted

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : AZeroFourthHistory t L J7 z r b c n7 e7) :
    ∃ g N, Canonical (orbit 196 (t-10)) g N ∧
      N=J7 ∧ N+3=L ∧ 5≤N ∧ 0<z+r+b+c ∧
      wordPrefix (columnSum g N) 4=[1,10,17+b,terminalFourth z r b c] ∧
      DecimalDigits.carry (columnSum g N) (N-4)=terminalCut z r b c :=
  azero_fourth_history_terminal t L J7 z r b c n7 e7 history

#print axioms azero_fourth_history_terminal

example
    (t L J7 z r b c n7 K H N w v : Nat) (e7 e f g : Nat → Nat)
    (parent : SuppliedAZeroHistory t L J7 z r b c n7 K H N w v e7 e f g) :
    6≤J7 :=
  supplied_azero_width_six t L J7 z r b c n7 K H N w v e7 e f g parent

#print axioms supplied_azero_width_six

example
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (source : PZeroActualSource t L J7 z r 0 b c n7 e7) :
    6≤J7 :=
  pzero_azero_width_six t L J7 z r b c n7 e7 source

#print axioms pzero_azero_width_six
