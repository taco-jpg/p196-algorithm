import P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.LowFive q = (
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
   DecimalDigits.carry q 2,DecimalDigits.carry q 3,
   DecimalDigits.carry q 4,DecimalDigits.carry q 5]) := by rfl

example (q : Nat → Nat) (K : Nat) :
    P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.HighFive q K = (
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
   DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
   DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]) := by rfl

example
    (t W : Nat) (d e : Nat → Nat) (K mode z : Nat) :
    P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.IncomingHistory t W d e K mode z = (
  PreviousColumnRow t W d e K mode ∧
  wordPrefix (columnSum d W) 5=[1,4,11,7,17+z] ∧
  mode=1 ∧ K+1=W ∧ 9≤K ∧ 10≤W ∧ 2≤t ∧
  ∃ p n, p<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*p,17,9,7+z] ∧
    LowFive (columnSum e K)=[0,1,p,1,1,0] ∧
    HighFive (columnSum e K) K=[1,p,1,0,0,n] ∧
    (K=9 → z=1 ∧ n=1) ∧ (K=10 → n=0)) := by rfl

example (t W : Nat) (d : Nat → Nat) (z : Nat) :
    P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.ActualHistory t W d z = (
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[1,4,11,7,17+z] ∧
  0<t ∧ ∃ e K, IncomingHistory t W d e K 1 z) := by rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode = (
  Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

example
    (z : Nat) (hz : z<2) :
    prefixPredecessors [1,4,11,7,17+z]=
      [[10,3,17,9,7+z],[10,12,17,9,7+z]] := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.one_four_eleven_seven_predecessors z hz

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.one_four_eleven_seven_predecessors

example
    (t W : Nat) (d e : Nat → Nat) (K mode z : Nat)
    (history : IncomingHistory t W d e K mode z) :
    PreviousColumnRow t W d e K mode ∧
      wordPrefix (columnSum d W) 5=[1,4,11,7,17+z] := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.incoming_history_forget t W d e K mode z history

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.incoming_history_forget

example
    (t W : Nat) (d e : Nat → Nat) (K mode z : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 5≤K) (hz : z<2)
    (word : wordPrefix (columnSum d W) 5=[1,4,11,7,17+z]) :
    IncomingHistory t W d e K mode z := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.supplied_one_four_eleven_seven_history t W d e K mode z history sourceRoom hz word

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.supplied_one_four_eleven_seven_history

example
    (t W : Nat) (d : Nat → Nat) (z : Nat)
    (room : 5≤W) (hz : z<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,11,7,17+z]) :
    ActualHistory t W d z := by
  exact P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.actual_one_four_eleven_seven_history t W d z room hz can word

#print axioms P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory.actual_one_four_eleven_seven_history

