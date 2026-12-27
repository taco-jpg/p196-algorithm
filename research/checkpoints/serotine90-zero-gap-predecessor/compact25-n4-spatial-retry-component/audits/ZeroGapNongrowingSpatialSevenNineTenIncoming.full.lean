import P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming

open DecimalDigits FoldedDecimal

example
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hi : i+2 < L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L i = 7)
    (h1 : nextColumns q L (i+1) = 9)
    (h2 : nextColumns q L (i+2) = 10) :
    ([q i,q (i+1),q (i+2)] = [3,9,15] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,0,0,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,1,1,0]) ∨
    ([q i,q (i+1),q (i+2)] = [3,14,14] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,0,1,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,1,1,1]) ∨
    ([q i,q (i+1),q (i+2)] = [13,14,4] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [0,1,1,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,1,0,1]) ∨
    ([q i,q (i+1),q (i+2)] = [3,4,15] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,0,0,1] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [0,0,1,0]) ∨
    ([q i,q (i+1),q (i+2)] = [13,4,5] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,1,0,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,0,0,0]) ∨
    ([q i,q (i+1),q (i+2)] = [13,9,4] ∧
      [carry q i,carry q (i+1),carry q (i+2),carry q (i+3)] = [1,1,1,0] ∧
      [carry q (L-i),carry q (L-(i+1)),carry q (L-(i+2)),carry q (L-(i+3))] =
        [1,0,0,1]) := by
  exact @P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming.nongrowing_spatial_seven_nine_ten_predecessors
    q L i hq hi hNG h0 h1 h2

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapNongrowingSpatialSevenNineTenIncoming.nongrowing_spatial_seven_nine_ten_predecessors
