import P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TwoTenSeventeenElevenTenGrowingHistory
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (word : wordPrefix (columnSum d W) 6=[2,10,17,11,10,8])
    (history : GrowingFifthHistory t W d) :
    GrowingEightBoundaryHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory.refine_supplied_growing_eight_boundary t W d room word history

example
    (t W K : Nat) (d e : Nat → Nat) (room : 6≤W)
    (word : wordPrefix (columnSum d W) 6=[10,3,12,9,3,16])
    (canE : Canonical (orbit 196 (t-1)) e K)
    (widthE : nextWidth (columnSum e K) K=W)
    (columnsE : ∀ i, i<W →
      nextColumns (columnSum e K) K i=columnSum d W i)
    (modeE : DecimalDigits.carry (columnSum e K) K=0) :
    K=W ∧ ∃ f, SameNongrowingSixteenHistory t W d e f := by
  exact P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory.refine_same_actual_nongrowing_sixteen_source t W K d e room word canE widthE columnsE modeE

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory.GrowingEightBoundaryHistory t W d ↔
      (GrowingFifthHistory t W d ∧
  ∃ g K h N a b c r z n,
    PreviousColumnRow t W d g K 1 ∧
    PreviousColumnRow (t-1) K g h N 0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧ r≤1 ∧ z≤1 ∧ n≤1 ∧
    (b=0 → a=0 ∧ c=0) ∧ a=0 ∧
    wordPrefix (columnSum g K) 5=[11,8+9*a,9+9*b,2+9*c,8+9*r] ∧
    wordPrefix (DecimalDigits.carry (columnSum g K)) 6=[0,1,a,b,c,r] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 5=[1,a,b,c,r] ∧
    OverflowTail [10,17,11,10] (segment (columnSum g K) 1 4) 11 1 1 ∧
    K+1=W ∧ 5≤K ∧
    wordPrefix (columnSum g K) 6=[11,8,9+9*b,2+9*c,8+9*r,9*z] ∧
    wordPrefix (DecimalDigits.carry (columnSum g K)) 7=[0,1,0,b,c,r,z] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 7=[1,0,b,c,r,z,n] ∧
    z≤r ∧ z≤n ∧ 6≤K) := by rfl

example
    (t W : Nat) (d e f : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory.SameNongrowingSixteenHistory t W d e f ↔
      (PreviousColumnRow t W d e W 0 ∧
  PreviousColumnRow (t-1) W e f W 0 ∧
  wordPrefix (columnSum e W) 5=[5,1,16,4,1] ∧
  wordPrefix (columnSum f W) 5=[2,10,17,11,10] ∧
  GrowingFifthHistory (t-2) W f ∧
  wordPrefix (columnSum e W) 6=[5,1,16,4,1,18] ∧
  wordPrefix (columnSum f W) 6=[2,10,17,11,10,8] ∧
  DecimalDigits.carry (columnSum e W) 5=0 ∧
  DecimalDigits.carry (columnSum e W) (W-5)=1 ∧
  DecimalDigits.carry (columnSum e W) 6=1 ∧
  DecimalDigits.carry (columnSum e W) (W-6)=0 ∧
  DecimalDigits.carry (columnSum f W) 5=1 ∧
  DecimalDigits.carry (columnSum f W) (W-5)=0 ∧
  DecimalDigits.carry (columnSum f W) 6=0 ∧
  DecimalDigits.carry (columnSum f W) (W-6)=1 ∧
  GrowingEightBoundaryHistory (t-2) W f) := by rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.TwoTenSeventeenElevenTenGrowingHistory.GrowingFifthHistory t W d ↔
      (∃ g K h N a b c r,
    PreviousColumnRow t W d g K 1 ∧
    PreviousColumnRow (t-1) K g h N 0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧ r≤1 ∧
    (b=0 → a=0 ∧ c=0) ∧ a=0 ∧
    wordPrefix (columnSum g K) 5=[11,8+9*a,9+9*b,2+9*c,8+9*r] ∧
    wordPrefix (DecimalDigits.carry (columnSum g K)) 6=[0,1,a,b,c,r] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 5=[1,a,b,c,r] ∧
    OverflowTail [10,17,11,10] (segment (columnSum g K) 1 4) 11 1 1 ∧
    K+1=W ∧ 5≤K) := by rfl

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
    Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
      (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

#print axioms P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory.refine_supplied_growing_eight_boundary
#print axioms P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory.refine_same_actual_nongrowing_sixteen_source
