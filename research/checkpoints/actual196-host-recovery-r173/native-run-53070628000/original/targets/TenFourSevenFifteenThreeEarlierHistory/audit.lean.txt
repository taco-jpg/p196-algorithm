import P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory
open P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion
open P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[10,4,15,7,9]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.actual_ten_four_fifteen_seven_nine_impossible t W d room can word

example
    (t W v : Nat) (d : Nat → Nat) (room : 6≤W) (hv : v<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,13,17,4+v]) :
    SaturatedEarlierHistory t W v d := by
  exact P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.actual_one_five_ten_thirteen_seventeen_earlier t W v d room hv can word

example
    (t W v : Nat) (d : Nat → Nat) (room : 6≤W) (hv : v<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,7,15,3,3+9*v]) :
    COneThreeEarlierHistory t W v d := by
  exact P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.actual_ten_four_seven_fifteen_three_earlier t W v d room hv can word

example
    (t W : Nat) (d : Nat → Nat) (history : RestrictedGrowingHistory t W d) :
    COneRefinedGrowingHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.refine_supplied_c_one_growing_history t W d history

example
    (t W : Nat) (d : Nat → Nat) (history : COneRefinedGrowingHistory t W d) :
    RestrictedGrowingHistory t W d := by
  exact P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.c_one_refined_growing_history_forget t W d history

example
    (t W : Nat) (d e : Nat → Nat) (K : Nat)
    (current source : List Nat) :
    P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.NongrowingSixStep t W d e K current source ↔
    (Canonical (orbit 196 (t-1)) e K ∧ K=W ∧
    nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=0 ∧
    wordPrefix (columnSum d W) 6=current ∧
    wordPrefix (columnSum e K) 6=source ∧
    NoOverflow current (wordPrefix (columnSum e K) 6) 0 0) := Iff.rfl

example (t W v : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.SaturatedEarlierHistory t W v d ↔
    (Canonical (orbit 196 t) d W ∧ 6≤W ∧ v<2 ∧
    wordPrefix (columnSum d W) 6=[1,5,10,13,17,4+v] ∧
    0<t ∧ ∃ h M n, 6≤M ∧ M+1=W ∧ n<2 ∧
      Canonical (orbit 196 (t-1)) h M ∧
      nextWidth (columnSum h M) M=W ∧
      (∀ i, i<W → nextColumns (columnSum h M) M i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum h M) M=1 ∧
      wordPrefix (columnSum h M) 6=[10,4,6,7,9,14+v] ∧
      wordPrefix (DecimalDigits.carry (columnSum h M)) 7=[0,1,0,0,0,0,1] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum h M) (M-i)) 6=
        [1,0,0,0,1,1] ∧
      n=DecimalDigits.carry (columnSum h M) (M-6)) := Iff.rfl

example (t W v : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.COneThreeEarlierHistory t W v d ↔
    (Canonical (orbit 196 t) d W ∧ 6≤W ∧ v<2 ∧
    wordPrefix (columnSum d W) 6=[10,4,7,15,3,3+9*v] ∧
    4≤t ∧ ∃ e K f J g N,
      NongrowingSixStep t W d e K
        [10,4,7,15,3,3+9*v] [5,2,3,17,11,1+4*v] ∧
      NongrowingSixStep (t-1) K e f J
        [5,2,3,17,11,1+4*v] [2,11,1,8,15,10+2*v] ∧
      NongrowingSixStep ((t-1)-1) J f g N
        [2,11,1,8,15,10+2*v] [1,5,10,13,17,4+v] ∧
      SaturatedEarlierHistory (((t-1)-1)-1) N v g) := Iff.rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.COneRefinedGrowingHistory t W d ↔
    (RestrictedGrowingHistory t W d ∧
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
      (c=0 ∨ u=0) ∧
      (c=1 → COneThreeEarlierHistory (t-1) K v e)) := Iff.rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion.RestrictedGrowingHistory t W d ↔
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
      (c=0 ∨ u=0)) := Iff.rfl

example (t W : Nat) (d : Nat → Nat) :
    P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory.SelectedGrowingHistory t W d ↔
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
      n=DecimalDigits.carry (columnSum e K) (K-6)) := Iff.rfl

#print axioms P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.actual_ten_four_fifteen_seven_nine_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.actual_one_five_ten_thirteen_seventeen_earlier
#print axioms P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.actual_ten_four_seven_fifteen_three_earlier
#print axioms P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.refine_supplied_c_one_growing_history
#print axioms P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.c_one_refined_growing_history_forget
#check P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.NongrowingSixStep
#check P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.SaturatedEarlierHistory
#check P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.COneThreeEarlierHistory
#check P196.Actual196NongrowthAdjacency.TenFourSevenFifteenThreeEarlierHistory.COneRefinedGrowingHistory
#check P196.Actual196NongrowthAdjacency.TenFourSevenFifteenTwelveExclusion.RestrictedGrowingHistory
#check P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory.SelectedGrowingHistory
