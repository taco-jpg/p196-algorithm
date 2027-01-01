import P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction

namespace P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstructionAudit

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open SevenColumn SevenColumn.Certificate

example :
    BackPath (LongEdge 3) 4 [1,5,10] [1,5,10] := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.one_five_ten_cycle

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.one_five_ten_cycle

example :
    BackPath (LongEdge 3) 18 [14,3,2] [1,5,10] := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_two_reaches_cycle

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_two_reaches_cycle

example :
    BackPath (LongEdge 3) 18 [14,3,11] [1,5,10] := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_eleven_reaches_cycle

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_eleven_reaches_cycle

example (tree : RankTree)
    (checked : CheckedRows tree (longPred 3)) :
    lookup tree [14,3,2] = none ∧ lookup tree [14,3,11] = none := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_i2_no_checked_rank tree checked

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_i2_no_checked_rank

example (tree : RankTree)
    (checked : CheckedRows tree (fastLongPred 3)) :
    lookup tree [14,3,2] = none ∧ lookup tree [14,3,11] = none := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_i2_no_fast_checked_rank tree checked

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.fourteen_three_i2_no_fast_checked_rank

example
    (t K r : Nat) (d : Nat → Nat)
    (room : 5≤K) (bit : r<2)
    (can : Canonical (orbit 196 t) d K)
    (word : wordPrefix (columnSum d K) 3=[14,3,2+9*r])
    (tree : RankTree) (checked : CheckedRows tree (fastLongPred 3)) :
    Canonical (orbit 196 t) d K ∧ 5≤K ∧ r<2 ∧
      wordPrefix (columnSum d K) 3=[14,3,2+9*r] ∧
      lookup tree (wordPrefix (columnSum d K) 3) = none := by
  exact P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.same_actual_i2_prefix_three_unrankable t K r d room bit can word tree checked

#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstruction.same_actual_i2_prefix_three_unrankable

example (p q : List Nat) :
    LongEdge 3 p q ↔ p.length=3 ∧ LongCompatible p q := Iff.rfl

example (tree : RankTree) (pred : List Nat → List (List Nat)) :
    CheckedRows tree pred ↔
      tree.All (fun p r => checkRow tree pred p r = true) := Iff.rfl

example (x y : Nat) : NoOverflow [] [] x y := by
  exact NoOverflow.nil x y

example {p s : List Nat} {v a x y z : Nat}
    (ha : a<19) (hz : z<2) (hy : SevenColumn.carry a z=y)
    (hv : v=lowDigit a x+lowDigit a z)
    (tail : NoOverflow p s (SevenColumn.carry a x) z) :
    NoOverflow (v::p) (a::s) x y := by
  exact NoOverflow.cons ha hz hy hv tail

example {a x y : Nat} (terminal : ∃ z, z<2 ∧ SevenColumn.carry a z=y) :
    OverflowTail [] [] a x y := by
  exact OverflowTail.nil terminal

example {p s : List Nat} {v a prev x y z : Nat}
    (ha : a<19) (hz : z<2) (hy : SevenColumn.carry prev z=y)
    (hv : v=lowDigit a x+lowDigit prev z)
    (tail : OverflowTail p s a (SevenColumn.carry a x) z) :
    OverflowTail (v::p) (a::s) prev x y := by
  exact OverflowTail.cons ha hz hy hv tail

example {p s : List Nat} {a : Nat}
    (positive : 0<a) (equations : NoOverflow p (a::s) 0 0) :
    LongCompatible p (a::s) := by
  exact LongCompatible.noOverflow positive equations

example {p s : List Nat} {v a : Nat}
    (positive : 0<a) (ha : a<19) (outer : v=1+lowDigit a 0)
    (equations : OverflowTail p s a (SevenColumn.carry a 0) 1) :
    LongCompatible (v::p) (a::s) := by
  exact LongCompatible.overflow positive ha outer equations

example (R : List Nat → List Nat → Prop) (p : List Nat) :
    BackPath R 0 p p := by
  exact BackPath.refl p

example {R : List Nat → List Nat → Prop} {p q z : List Nat} {n : Nat}
    (edge : R p q) (tail : BackPath R n q z) :
    BackPath R (n+1) p z := by
  exact BackPath.step edge tail

end P196.Actual196NongrowthAdjacency.FreshFourteenI2ThreeColumnRankObstructionAudit
