import P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion

namespace P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.ImportedAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open Actual196TwoFourteenOuterOneZero
open P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (t W V : Nat) (d : Nat → Nat)
    (large : 12≤V) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[5,7,3,V]) : False :=
  P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_five_seven_three_large_fourth_impossible t W V d large room can word

example
    (t W V : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,3,9,17,V]) : 8≤V :=
  P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_five_seven_three_nine_seventeen_sixth_lower_bound t W V d room can word

example
    (t W V : Nat) (d : Nat → Nat)
    (room : 6≤W) (positive : 1≤V) (small : V≤12) (notNine : V≠9)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,7,9,14,V]) : False :=
  P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_ten_fourteen_seven_nine_fourteen_small_sixth_impossible t W V d room positive small notNine can word

example
    (q : Nat → Nat) (K l1 l2 l3 l4 r1 r2 r3 r4 : Nat) :
    NineSixteenContinuationPorts q K l1 l2 l3 l4 r1 r2 r3 r4 = (DecimalDigits.carry q 1 = l1 ∧
    DecimalDigits.carry q 2 = l2 ∧
    DecimalDigits.carry q 3 = l3 ∧
    DecimalDigits.carry q 4 = l4 ∧
    DecimalDigits.carry q (K-1) = r1 ∧
    DecimalDigits.carry q (K-2) = r2 ∧
    DecimalDigits.carry q (K-3) = r3 ∧
    DecimalDigits.carry q (K-4) = r4 ∧
    SevenColumn.carry (q 3) r4 = r3) := by rfl

#check NineSixteenContinuationPorts

#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_five_seven_three_large_fourth_impossible
#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_five_seven_three_nine_seventeen_sixth_lower_bound
#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.actual_ten_fourteen_seven_nine_fourteen_small_sixth_impossible
end P196.Actual196NongrowthAdjacency.TenFourteenSevenNineFourteenSmallSixthExclusion.ImportedAudit
