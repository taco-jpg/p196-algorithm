import P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction
open DecimalDigits FoldedDecimal DecimalZeroGap

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 2 ≤ L)
    (hg : carry q L = 1)
    (hp : [nextColumns q L 0,nextColumns q L 1] = [5,2]) : False := by
  exact P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction.growing_five_two_prefix_impossible q L ha hL hg hp

#print axioms P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction.growing_five_two_prefix_impossible

example (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hWidth : nextWidth q L = 53)
    (hWord : (List.range 53).map (nextColumns q L) = [5,2,16,5,2,4,16,12,0,6,4,13,3,12,18,4,1,14,11,1,1,11,14,1,4,18,16,18,4,1,14,11,1,1,11,14,1,4,18,12,3,13,4,6,0,12,16,4,2,5,16,2,5]) : False := by
  exact P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction.whole_y_word_no_folded_predecessor q L ha hWidth hWord

#print axioms P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction.whole_y_word_no_folded_predecessor

example : ¬ ∃ (n : Nat) (e : Nat → Nat), 0 < n ∧
      Canonical (Lychrel196.step n) e 53 ∧
      (List.range 53).map (columnSum e 53) = [5,2,16,5,2,4,16,12,0,6,4,13,3,12,18,4,1,14,11,1,1,11,14,1,4,18,16,18,4,1,14,11,1,1,11,14,1,4,18,12,3,13,4,6,0,12,16,4,2,5,16,2,5] := by
  exact P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction.whole_y_word_no_numeric_predecessor

#print axioms P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction.whole_y_word_no_numeric_predecessor

example : ¬ ∃ n : Nat, Lychrel196.step n = 52952499064939941991199149890052002500930400037000700 := by
  exact P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction.displayed_y_no_numeric_predecessor

#print axioms P196.Direct196Nongrowth.GroupThreeYWholeWordPredecessorObstruction.displayed_y_no_numeric_predecessor
