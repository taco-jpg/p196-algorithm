import P196.Direct196Nongrowth.NeighborSixGrandparentCuts

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : P196.Direct196Nongrowth.NeighborSixGrandparentCuts.newRankTree.All (fun p r =>
    (SevenColumn.prefixPredecessors p).all (fun q =>
      match (match (match lookup P196.Direct196Nongrowth.NeighborFiveRankCertificate.rankTree ((q).take 5) with
        | some r => some r
        | none => if (q) = [5,3,4,11,0,16] then some 0 else lookup P196.Direct196Nongrowth.NeighborSixElevenCuts.newRankTree (q)) with
      | some r => some r
      | none => lookup P196.Direct196Nongrowth.NeighborSixGrandparentCuts.newRankTree (q)) with
      | none => false
      | some s => decide (s < r)) = true) :=
  P196.Direct196Nongrowth.NeighborSixGrandparentCuts.checked_new_rows

example : P196.Direct196Nongrowth.NeighborSixGrandparentCuts.newRankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) :=
  P196.Direct196Nongrowth.NeighborSixGrandparentCuts.checked_new_widths

example : ([[5,3,4,10,18,4],[5,3,4,10,18,9],[5,3,4,11,0,11],[9,16,2,0,2,1],[9,16,2,0,2,10],[9,16,2,0,11,1],[9,16,2,0,11,10],[9,16,11,0,2,1],[9,16,11,0,2,10],[9,16,11,0,11,1],[9,16,11,0,11,10],[9,16,11,9,11,1],[5,3,4,11,0,12],[9,16,2,0,2,2],[9,16,2,0,2,11],[9,16,2,0,11,2],[9,16,2,0,11,11],[9,16,11,0,2,2],[9,16,11,0,2,11],[9,16,11,0,11,2],[9,16,11,0,11,11],[9,16,11,9,11,2],[9,16,2,0,2,3],[9,16,2,0,2,12],[9,16,2,0,11,3],[9,16,2,0,11,12],[9,16,11,0,2,3],[9,16,11,0,2,12],[9,16,11,0,11,3],[9,16,11,0,11,12],[9,16,11,9,11,3]] : List Word).all (fun w =>
    match (match (match lookup P196.Direct196Nongrowth.NeighborFiveRankCertificate.rankTree ((w).take 5) with
        | some r => some r
        | none => if (w) = [5,3,4,11,0,16] then some 0 else lookup P196.Direct196Nongrowth.NeighborSixElevenCuts.newRankTree (w)) with
      | some r => some r
      | none => lookup P196.Direct196Nongrowth.NeighborSixGrandparentCuts.newRankTree (w)) with
    | none => false
    | some r => decide (r ≤ 3)) = true :=
  P196.Direct196Nongrowth.NeighborSixGrandparentCuts.checked_initials

example : ∀ (n : Nat), 0 < n → ∀ (t : Nat) (d : Nat → Nat) (L r : Nat),
    Canonical (orbit n t) d L → 6 ≤ L →
    (match (match lookup P196.Direct196Nongrowth.NeighborFiveRankCertificate.rankTree ((wordPrefix (columnSum d L) 6).take 5) with
        | some r => some r
        | none => if (wordPrefix (columnSum d L) 6) = [5,3,4,11,0,16] then some 0 else lookup P196.Direct196Nongrowth.NeighborSixElevenCuts.newRankTree (wordPrefix (columnSum d L) 6)) with
      | some r => some r
      | none => lookup P196.Direct196Nongrowth.NeighborSixGrandparentCuts.newRankTree (wordPrefix (columnSum d L) 6)) = some r → t ≤ r :=
  P196.Direct196Nongrowth.NeighborSixGrandparentCuts.numeric_time_le_mixed_rank

example : ∀ (n t : Nat), 0 < n → 4 ≤ t → ∀ (d : Nat → Nat) (L : Nat),
    Canonical (orbit n t) d L → 6 ≤ L →
    ¬ (wordPrefix (columnSum d L) 6 ∈ ([[5,3,4,10,18,4],[5,3,4,10,18,9],[5,3,4,11,0,11],[9,16,2,0,2,1],[9,16,2,0,2,10],[9,16,2,0,11,1],[9,16,2,0,11,10],[9,16,11,0,2,1],[9,16,11,0,2,10],[9,16,11,0,11,1],[9,16,11,0,11,10],[9,16,11,9,11,1],[5,3,4,11,0,12],[9,16,2,0,2,2],[9,16,2,0,2,11],[9,16,2,0,11,2],[9,16,2,0,11,11],[9,16,11,0,2,2],[9,16,11,0,2,11],[9,16,11,0,11,2],[9,16,11,0,11,11],[9,16,11,9,11,2],[9,16,2,0,2,3],[9,16,2,0,2,12],[9,16,2,0,11,3],[9,16,2,0,11,12],[9,16,11,0,2,3],[9,16,11,0,2,12],[9,16,11,0,11,3],[9,16,11,0,11,12],[9,16,11,9,11,3]] : List Word)) :=
  P196.Direct196Nongrowth.NeighborSixGrandparentCuts.numeric_after_four_no_cut_prefix

#print axioms P196.Direct196Nongrowth.NeighborSixGrandparentCuts.checked_new_rows
#print axioms P196.Direct196Nongrowth.NeighborSixGrandparentCuts.checked_new_widths
#print axioms P196.Direct196Nongrowth.NeighborSixGrandparentCuts.checked_initials
#print axioms P196.Direct196Nongrowth.NeighborSixGrandparentCuts.numeric_time_le_mixed_rank
#print axioms P196.Direct196Nongrowth.NeighborSixGrandparentCuts.numeric_after_four_no_cut_prefix
