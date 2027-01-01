import P196.Actual196NongrowthAdjacency.VonePzeroActualTerminalHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory
open P196.Actual196NongrowthAdjacency.VonePzeroTerminalPorts
open P196.Actual196NongrowthAdjacency.NineSeventeenFiveSmallFourthExclusion
open P196.Actual196NongrowthAdjacency.OneFourThirteenFifthBound
open P196.Actual196NongrowthAdjacency.TwoNineSixNongrowingPredecessor
open P196.Actual196NongrowthAdjacency.VonePzeroActualTerminalHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat)
    (history : FiveColumnGrowingHistory t L a b c w u z d e K)
    (third : columnSum e K 2=5) :
    PzeroTerminalHistory t L a b c w u z d e K := by
  exact P196.Actual196NongrowthAdjacency.VonePzeroActualTerminalHistory.refine_supplied_vone_pzero_actual_terminal_history t L a b c w u z d e K history third
#print axioms P196.Actual196NongrowthAdjacency.VonePzeroActualTerminalHistory.refine_supplied_vone_pzero_actual_terminal_history

example
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat) :
    P196.Actual196NongrowthAdjacency.VonePzeroActualTerminalHistory.PzeroTerminalHistory t L a b c w u z d e K ↔
    (FiveColumnGrowingHistory t L a b c w u z d e K ∧
  w=1 ∧ u=0 ∧ z=1 ∧
  wordPrefix (columnSum e K) 5=[9,17,5,11,18] ∧
  ∃ f J g N h Q,
    PreviousColumnRow (t-1) K e f J 0 ∧ J=K ∧
    PreviousColumnRow ((t-1)-1) J f g N 0 ∧ N=J ∧
    PreviousColumnRow (((t-1)-1)-1) N g h Q 0 ∧ Q=N ∧
    wordPrefix (columnSum f J) 5=[4,18,12,5,9] ∧
    wordPrefix (columnSum g N) 5=[2,9,6,2,9] ∧
    wordPrefix (columnSum h Q) 5=[1,4,13,0,9] ∧
    NoOverflow [11,18] [5,9] 1 0 ∧
    NoOverflow [5,9] [2,9] 0 0 ∧
    NoOverflow [2,9] [0,9] 1 0) := by rfl
