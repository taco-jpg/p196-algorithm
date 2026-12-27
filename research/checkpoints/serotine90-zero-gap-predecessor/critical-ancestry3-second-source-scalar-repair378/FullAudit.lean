import P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction
open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 9 ≤ L)
    (hp : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,
      nextColumns q L 3,nextColumns q L 4,nextColumns q L 5,
      nextColumns q L 6,nextColumns q L 7,nextColumns q L 8] =
      [10,5,12,11,4,9,13,5,0]) : False := by
  exact P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.nine_column_prefix_impossible q L ha hL hp

#print axioms P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.nine_column_prefix_impossible

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hWidth : nextWidth q L = 29)
    (hWord : (List.range 29).map (nextColumns q L) = [10,5,12,11,4,9,13,5,0,0,9,18,18,3,14,3,18,18,9,0,0,5,13,9,4,11,12,5,10]) : False := by
  exact P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.whole_x_word_no_folded_predecessor q L ha hWidth hWord

#print axioms P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.whole_x_word_no_folded_predecessor

example : ¬ ∃ (n : Nat) (e : Nat → Nat), 0 < n ∧
      Canonical (Lychrel196.step n) e 29 ∧
      (List.range 29).map (columnSum e 29) = [10,5,12,11,4,9,13,5,0,0,9,18,18,3,14,3,18,18,9,0,0,5,13,9,4,11,12,5,10] := by
  exact P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.whole_x_word_no_numeric_predecessor

#print axioms P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction.whole_x_word_no_numeric_predecessor

