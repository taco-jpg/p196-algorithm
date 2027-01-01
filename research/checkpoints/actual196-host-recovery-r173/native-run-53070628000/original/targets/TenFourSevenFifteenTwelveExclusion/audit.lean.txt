import P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory
open P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,7,15,12]) : False :=
  actual_ten_four_seven_fifteen_twelve_impossible t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (history : SelectedGrowingHistory t W d) :
    RestrictedGrowingHistory t W d :=
  refine_supplied_growing_history t W d history

example
    (t W : Nat) (d : Nat → Nat) (history : RestrictedGrowingHistory t W d) :
    SelectedGrowingHistory t W d :=
  restricted_growing_history_forget t W d history

example  (t W : Nat) (d : Nat → Nat) :
    SelectedGrowingHistory t W d =
      (Canonical (orbit 196 t) d W ∧ 6≤W ∧ 11≤W ∧
    wordPrefix (columnSum d W) 6=[1,5,11,13,9,6] ∧ 0<t ∧
    ∃ e K c u v n,
      10≤K ∧ K+1=W ∧ c<2 ∧ u<2 ∧ v<2 ∧ n<2 ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 6=[10,4,7,6+9*c,3+9*u,3+9*v] ∧
      wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,1,0,0,c,u,v] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 6=
        [1,0,0,c,u,v] ∧
      n=DecimalDigits.carry (columnSum e K) (K-6)) := rfl

example  (t W : Nat) (d : Nat → Nat) :
    RestrictedGrowingHistory t W d =
      (SelectedGrowingHistory t W d ∧
    ∃ e K c u v n,
      10≤K ∧ K+1=W ∧ c<2 ∧ u<2 ∧ v<2 ∧ n<2 ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 6=[10,4,7,6+9*c,3+9*u,3+9*v] ∧
      wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,1,0,0,c,u,v] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 6=
        [1,0,0,c,u,v] ∧
      n=DecimalDigits.carry (columnSum e K) (K-6) ∧
      (c=0 ∨ u=0)) := rfl

#print axioms P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion.actual_ten_four_seven_fifteen_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion.refine_supplied_growing_history
#print axioms P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion.restricted_growing_history_forget
#check P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion.RestrictedGrowingHistory
#check P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory.SelectedGrowingHistory
