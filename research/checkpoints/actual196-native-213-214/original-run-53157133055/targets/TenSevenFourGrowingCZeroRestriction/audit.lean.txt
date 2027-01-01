import P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Actual196TwoFourteenOuterDescent
open Actual196BSecondNongrowingRootOneGrowingRestriction
open P196.Actual196NongrowthAdjacency.TenThreeZeroFourThirteenHistory
open P196.Actual196NongrowthAdjacency.ElevenEightSixSevenBitsExclusion
open P196.Actual196NongrowthAdjacency.TenSevenFourBitGrowingRestriction
open P196.Actual196NongrowthAdjacency.NineSeventeenFiveNineElevenExclusion
set_option autoImplicit false
set_option Elab.async false

open P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction

example
    (z : Nat) (s : List Nat)
    (history : OverflowTail [7,13,15,1+9*z] s 9 0 1) :
    z=0 ∧ s=[17,5,9,11] := by
  exact P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction.ten_seven_thirteen_fifteen_growing_source z s history
#print axioms P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction.ten_seven_thirteen_fifteen_growing_source

example
    (t L z : Nat) (d e : Nat → Nat) (K : Nat)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=[10,7,13,15,1+9*z])
    (previous : PreviousColumnRow t L d e K 1) : False := by
  exact P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction.actual_ten_seven_thirteen_fifteen_growing_impossible t L z d e K room can word previous
#print axioms P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction.actual_ten_seven_thirteen_fifteen_growing_impossible

example
    (t L a b c w u z : Nat) (d e : Nat → Nat) (K : Nat)
    (aBit : a<2) (bBit : b<2) (cBit : c<2)
    (wBit : w<2) (uBit : u<2) (zBit : z<2) (order : u≤w)
    (room : 6≤L) (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 5=
      [10,7+9*a,4+9*b,6+w+9*c,1+w+u+9*z])
    (previous : PreviousColumnRow t L d e K 1) :
    VoneNextGrowingHistory t L a b c w u z d e K := by
  exact P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction.refine_supplied_vone_next_growing_history t L a b c w u z d e K aBit bBit cBit wBit uBit zBit order room can word previous
#print axioms P196.Actual196NongrowthAdjacency.TenSevenFourGrowingCZeroRestriction.refine_supplied_vone_next_growing_history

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

example
    (t L : Nat) (d e : Nat → Nat) (K mode : Nat) :
  Actual196TwoFourteenOuterDescent.PreviousColumnRow t L d e K mode ↔
    (Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = mode) := by rfl

