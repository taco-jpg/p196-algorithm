import P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196FourteenSourceNineReturnSlice
open Actual196TwoFourteenOuterAncestry
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory

example
    (t L u v : Nat) (d : Nat → Nat) (room : 5≤L) (hu : u<2) (hv : v<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[5,7,9,13,CurrentFifth u v]) :
    GrowingHistory t L u v d := by
  exact P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory.actual_five_seven_nine_thirteen_growing_history t L u v d room hu hv can word

example (u v : Nat) :
    CurrentFifth u v =
  10+(3+u+9*v)/2 := by
  rfl

#print P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory.CurrentFifth

example (u v m : Nat) :
    SourceFifth u v m =
  if v=0 then 5+u+9*m else 9 := by
  rfl

#print P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory.SourceFifth

example (q : Nat → Nat) (K p z r m n v : Nat) :
    GrowingPorts q K p z r m n v ↔
  p<2 ∧ z<2 ∧ r<2 ∧ m<2 ∧ n<2 ∧
  m=DecimalDigits.carry q (K-4) ∧ n=DecimalDigits.carry q (K-5) ∧
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
    DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5]=
    [0,1,p,z,r,if v=0 then m else 0] ∧
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
    DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
    DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]=
    [1,p,z,r,m,n] := by
  rfl

#print P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory.GrowingPorts

example (t L u v : Nat) (d : Nat → Nat) :
    GrowingHistory t L u v d ↔
  Canonical (orbit 196 t) d L ∧
  wordPrefix (columnSum d L) 5=[5,7,9,13,CurrentFifth u v] ∧
  u<2 ∧ v<2 ∧ 9≤L ∧ 0<t ∧
  ∃ (e : Nat → Nat) (K p z r m n : Nat),
    Canonical (orbit 196 (t-1)) e K ∧ K+1=L ∧ 8≤K ∧
    nextWidth (columnSum e K) K=L ∧
    (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    wordPrefix (columnSum e K) 5=[14,2+9*p,7+9*z,6+9*r,SourceFifth u v m] ∧
    GrowingPorts (columnSum e K) K p z r m n v ∧
    (v=1 → r=0 ∧ m=1 ∧ n=1 ∧ 10≤K ∧ 11≤L) := by
  rfl

#print P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory.GrowingHistory

#check P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory.actual_five_seven_nine_thirteen_growing_history
#print axioms P196.Actual196NongrowthAdjacency.FiveSevenNineThirteenGrowingHistory.actual_five_seven_nine_thirteen_growing_history
