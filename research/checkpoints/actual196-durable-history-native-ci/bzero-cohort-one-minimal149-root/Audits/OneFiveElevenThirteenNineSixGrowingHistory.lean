import P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory

namespace P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory.ImportedAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W b : Nat) (d : Nat → Nat) (room : 5≤W) (hb : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[10,13,7+9*b,6]) : False :=
  actual_ten_thirteen_seven_or_sixteen_six_impossible t W b d room hb can word

example
    (t W b c : Nat) (d : Nat → Nat) (room : 5≤W) (hb : b<2) (hc : c<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[10,13,7+9*b,6+9*c]) : False :=
  actual_ten_thirteen_seven_or_sixteen_selected_fourth_impossible t W b c d room hb hc can word

example
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,11,13,9,6]) :
    SelectedGrowingHistory t W d :=
  actual_one_five_eleven_thirteen_nine_six_growing_history t W d room can word

example (t W : Nat) (d : Nat → Nat) :
    SelectedGrowingHistory t W d=(Canonical (orbit 196 t) d W ∧ 6≤W ∧ 11≤W ∧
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

#check SelectedGrowingHistory
#print axioms actual_ten_thirteen_seven_or_sixteen_six_impossible
#print axioms actual_ten_thirteen_seven_or_sixteen_selected_fourth_impossible
#print axioms actual_one_five_eleven_thirteen_nine_six_growing_history
end P196.Actual196NongrowthAdjacency.OneFiveElevenThirteenNineSixGrowingHistory.ImportedAudit
