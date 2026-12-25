import P196.Direct196Nongrowth.NeighborSixElevenCuts

open DecimalDigits FoldedDecimal Lychrel196
open SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example : P196.Direct196Nongrowth.NeighborSixElevenCuts.newRankTree.All (fun p r =>
    (SevenColumn.prefixPredecessors p).all (fun q =>
      match (match lookup P196.Direct196Nongrowth.NeighborFiveRankCertificate.rankTree ((q).take 5) with
        | some s => some s
        | none => if (q) = [5,3,4,11,0,16] then some 0 else lookup P196.Direct196Nongrowth.NeighborSixElevenCuts.newRankTree (q)) with
      | none => false
      | some s => decide (s < r)) = true) :=
  P196.Direct196Nongrowth.NeighborSixElevenCuts.checked_new_rows

example : P196.Direct196Nongrowth.NeighborSixElevenCuts.newRankTree.All (fun w _r => w.length = 6 ∧ w ≠ w.reverse) :=
  P196.Direct196Nongrowth.NeighborSixElevenCuts.checked_new_widths

example : ([[10,6,9,1,8,0],[10,6,9,1,8,1],[10,6,9,1,8,10],[10,6,9,1,17,1],[10,6,9,2,2,12],[10,6,9,2,11,3],[10,6,9,2,11,12],[10,6,9,2,11,4],[10,6,9,2,11,13],[10,6,9,2,11,5],[10,6,9,2,11,14]] : List Word).all (fun w =>
    match (match lookup P196.Direct196Nongrowth.NeighborFiveRankCertificate.rankTree ((w).take 5) with
        | some s => some s
        | none => if (w) = [5,3,4,11,0,16] then some 0 else lookup P196.Direct196Nongrowth.NeighborSixElevenCuts.newRankTree (w)) with
    | none => false
    | some r => decide (r ≤ 4)) = true :=
  P196.Direct196Nongrowth.NeighborSixElevenCuts.checked_initials

example : ∀ (n : Nat), 0 < n → ∀ (t : Nat) (d : Nat → Nat) (L r : Nat),
    Canonical (orbit n t) d L → 6 ≤ L →
    (match lookup P196.Direct196Nongrowth.NeighborFiveRankCertificate.rankTree ((wordPrefix (columnSum d L) 6).take 5) with
        | some s => some s
        | none => if (wordPrefix (columnSum d L) 6) = [5,3,4,11,0,16] then some 0 else lookup P196.Direct196Nongrowth.NeighborSixElevenCuts.newRankTree (wordPrefix (columnSum d L) 6)) = some r → t ≤ r :=
  P196.Direct196Nongrowth.NeighborSixElevenCuts.numeric_time_le_mixed_rank

example : ∀ (n t : Nat), 0 < n → 5 ≤ t → ∀ (d : Nat → Nat) (L : Nat),
    Canonical (orbit n t) d L → 6 ≤ L →
    ¬ (wordPrefix (columnSum d L) 6 ∈ ([[10,6,9,1,8,0],[10,6,9,1,8,1],[10,6,9,1,8,10],[10,6,9,1,17,1],[10,6,9,2,2,12],[10,6,9,2,11,3],[10,6,9,2,11,12],[10,6,9,2,11,4],[10,6,9,2,11,13],[10,6,9,2,11,5],[10,6,9,2,11,14]] : List Word)) :=
  P196.Direct196Nongrowth.NeighborSixElevenCuts.numeric_after_five_no_cut_prefix

#print axioms P196.Direct196Nongrowth.NeighborSixElevenCuts.checked_new_rows
#print axioms P196.Direct196Nongrowth.NeighborSixElevenCuts.checked_new_widths
#print axioms P196.Direct196Nongrowth.NeighborSixElevenCuts.checked_initials
#print axioms P196.Direct196Nongrowth.NeighborSixElevenCuts.numeric_time_le_mixed_rank
#print axioms P196.Direct196Nongrowth.NeighborSixElevenCuts.numeric_after_five_no_cut_prefix
