import P196.Actual196NongrowthAdjacency.TwoTenSeventeenElevenTenGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneLowFifthContinuation
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.FiveEighteenElevenSeventeenExclusion
open P196.Actual196NongrowthAdjacency.TwoTenSeventeenElevenTenGrowingHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[2,10,17,11,10]) :
    GrowingFifthHistory t W d :=
  actual_two_ten_seventeen_eleven_ten_history t W d room can word

example (t W : Nat) (d : Nat → Nat) :
    GrowingFifthHistory t W d ↔
      (∃ g K h N a b c r,
    PreviousColumnRow t W d g K 1 ∧
    PreviousColumnRow (t-1) K g h N 0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧ r≤1 ∧
    (b=0 → a=0 ∧ c=0) ∧ a=0 ∧
    wordPrefix (columnSum g K) 5=[11,8+9*a,9+9*b,2+9*c,8+9*r] ∧
    wordPrefix (DecimalDigits.carry (columnSum g K)) 6=[0,1,a,b,c,r] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 5=[1,a,b,c,r] ∧
    OverflowTail [10,17,11,10] (segment (columnSum g K) 1 4) 11 1 1 ∧
    K+1=W ∧ 5≤K) := Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.TwoTenSeventeenElevenTenGrowingHistory.actual_two_ten_seventeen_eleven_ten_history
