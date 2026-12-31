import P196.Actual196NongrowthAdjacency.ZeroFourElevenTerminalIncoming
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroAZeroGrowing
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthHistory
open P196.Actual196NongrowthAdjacency.ZeroFourElevenFifths
open P196.Actual196NongrowthAdjacency.OneTenSeventeenTenFifths
open P196.Actual196NongrowthAdjacency.ZeroFourElevenTerminalIncoming
set_option autoImplicit false
set_option Elab.async false

example (s W m u : Nat) (d : Nat → Nat) :
    TerminalFifthHistory s W m u d =
  (∃ e K f H w g N v,
    SuppliedAZeroHistory (s+7) (W+3) W 0 0 0 1 u K H N w v d e f g ∧
    AZeroFourthPorts 0 0 0 1 K H N v e f g ∧
    columnSum e K 4=2+m+4*u ∧
    DecimalDigits.carry (columnSum e K) 5=0 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=u ∧
    columnSum f H 4=1+2*u ∧
    DecimalDigits.carry (columnSum f H) 5=0 ∧
    DecimalDigits.carry (columnSum f H) (H-5)=m ∧
    columnSum g N 4=10+u ∧
    DecimalDigits.carry (columnSum g N) 5=1 ∧
    DecimalDigits.carry (columnSum g N) (N-5)=0 ∧
    w=2 ∧ v=10 ∧ 10≤W ∧
    (OneTenHighGrowingPrevious ((s-1)-1-1) N 0 10 g ∧
      IncomingHistory ((s-1)-1-1) N u g)) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourElevenTerminalIncoming.terminal_fifths_preserve_fifth_history
example
    (s W m u : Nat) (d : Nat → Nat)
    (history : TerminalFifthHistory s W m u d) :
    FifthHistory s W m u d := by
  exact P196.Actual196NongrowthAdjacency.ZeroFourElevenTerminalIncoming.terminal_fifths_preserve_fifth_history s W m u d history

#print axioms P196.Actual196NongrowthAdjacency.ZeroFourElevenTerminalIncoming.refine_supplied_zero_four_eleven_terminal
example
    (s W m u : Nat) (d : Nat → Nat)
    (history : FifthHistory s W m u d) :
    FifthHistory s W m u d ∧ TerminalFifthHistory s W m u d := by
  exact P196.Actual196NongrowthAdjacency.ZeroFourElevenTerminalIncoming.refine_supplied_zero_four_eleven_terminal s W m u d history

