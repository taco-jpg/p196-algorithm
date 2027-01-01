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
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open P196.Actual196NongrowthAdjacency.TenSevenFourBitGrowingRestriction
open P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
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

example (w u z q last r : Nat) :
    P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory.LastCases w u z q last r ↔
    ((u=0 ∧ z=0 ∧ last=9*r ∧ r≤q) ∨
  (u=1 ∧ z=0 ∧ w=1 ∧ last=1+9*r) ∨
  (u=0 ∧ z=1 ∧ last=9+9*r ∧ q≤r) ∨
  (u=1 ∧ z=1 ∧ w=1 ∧ q=0 ∧ r=1 ∧ last=9)) := by rfl

example
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat) :
    P196.Actual196NongrowthAdjacency.VoneNextGrowingFiveColumnHistory.FiveColumnGrowingHistory t L a b c w u z d e K ↔
    (VoneNextGrowingHistory t L a b c w u z d e K ∧
  9≤K ∧ 10≤L ∧
  ∃ p q last r n, p<2 ∧ q<2 ∧ last<19 ∧ r<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[9,17,5+9*p,1+w+9*q,last] ∧
    SevenColumn.carry (1+w+9*q) r=q ∧
    1+w+u+9*z=lowDigit last q+lowDigit (1+w+9*q) r ∧
    SevenColumn.carry last n=r ∧ LastCases w u z q last r ∧
    OverflowTail [6+w,1+w+u+9*z] [1+w+9*q,last] (5+9*p) p p) := by rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

example
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat) :
    P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction.VoneNextGrowingHistory t L a b c w u z d e K ↔
    (NextGrowingHistory t L a b c w (1+w+u+9*z) d e K ∧
  u<2 ∧ z<2 ∧ u≤w ∧ c=0) := by rfl

example
    (t L a b c w V : Nat) (d e : Nat → Nat) (K : Nat) :
    P196.Actual196NongrowthAdjacency.TenSevenFourBitGrowingRestriction.NextGrowingHistory t L a b c w V d e K ↔
    (Canonical (orbit 196 t) d L ∧ 6≤L ∧
  a<2 ∧ b<2 ∧ c<2 ∧ w<2 ∧
  wordPrefix (columnSum d L) 5=[10,7+9*a,4+9*b,6+w+9*c,V] ∧
  PreviousColumnRow t L d e K 1 ∧ K+1=L ∧
  a=0 ∧ b=1 ∧ (c=1 → w=0) ∧ columnSum e K 0=9 ∧
  OverflowTail [7+9*a,4+9*b,6+w+9*c,V]
    (segment (columnSum e K) 1 4) 9 0 1 ∧
  ∃ p rest, p<2 ∧ wordPrefix (columnSum e K) 3=[9,17,5+9*p] ∧
    segment (columnSum e K) 1 4=17::(5+9*p)::rest ∧
    OverflowTail [6+w+9*c,V] rest (5+9*p) p p) := by rfl

