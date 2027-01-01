import P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory

namespace P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false

example
    (w c u z : Nat) (wBit : w<2) (cBit : c<2)
    (uBit : u<2) (zBit : z<2) (s : List Nat)
    (history : NoOverflow
      [10,16,13,6+w+9*c,1+w+u+9*z] s 0 0) :
    s=[5,8,6,10+(6+w+9*c)/2,
      10*((6+w+9*c)%2)+(w+u+9*z)/2] :=
  ten_sixteen_thirteen_nongrowing_source w c u z wBit cBit uBit zBit s history

example
    (w c u z : Nat) (wBit : w<2) (cBit : c<2)
    (uBit : u<2) (zBit : z<2) (order : u≤w)
    (s : List Nat)
    (history : OverflowTail
      [8,6,10+(6+w+9*c)/2,
        10*((6+w+9*c)%2)+(w+u+9*z)/2] s 14 1 1) :
    c=0 ∧ w=0 ∧ u=0 ∧
      ∃ p, p<2 ∧ s=[3+9*p,3,9,10+4*z] :=
  five_eight_six_growing_fifth_restriction w c u z wBit cBit uBit zBit order s history

example
    (t L w c u z : Nat) (d e f : Nat → Nat) (K J : Nat)
    (wBit : w<2) (cBit : c<2) (uBit : u<2) (zBit : z<2)
    (order : u≤w) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,16,13,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K 0)
    (earlier : PreviousColumnRow (t-1) K e f J 1) :
    NongrowingGrowingHistory t L w c u z d e f K J :=
  refine_supplied_ten_sixteen_thirteen_nongrowing_growing_history t L w c u z d e f K J wBit cBit uBit zBit order room can word previous earlier

example
    (t L w c u z : Nat) (d e f : Nat → Nat) (K J : Nat) : NongrowingGrowingHistory t L w c u z d e f K J ↔
  PreviousColumnRow t L d e K 0 ∧
  PreviousColumnRow (t-1) K e f J 1 ∧
  Canonical (orbit 196 t) d L ∧ 6≤L ∧
  w<2 ∧ c<2 ∧ u<2 ∧ z<2 ∧ u≤w ∧
  wordPrefix (columnSum d L) 5=
    [10,16,13,6+w+9*c,1+w+u+9*z] ∧
  K=L ∧ J+1=K ∧ c=0 ∧ w=0 ∧ u=0 ∧
  wordPrefix (columnSum e K) 5=[5,8,6,13,4*z] ∧
  NoOverflow [10,16,13,6+w+9*c,1+w+u+9*z]
    (wordPrefix (columnSum e K) 5) 0 0 ∧
  ∃ p, p<2 ∧
    wordPrefix (columnSum f J) 5=[14,3+9*p,3,9,10+4*z] ∧
    OverflowTail [8,6,13,4*z]
      (segment (columnSum f J) 1 4) 14 1 1 := Iff.rfl

#print axioms ten_sixteen_thirteen_nongrowing_source
#print axioms five_eight_six_growing_fifth_restriction
#print axioms refine_supplied_ten_sixteen_thirteen_nongrowing_growing_history
end P196.Actual196NongrowthAdjacency.TenSixteenThirteenNongrowingGrowingHistory
