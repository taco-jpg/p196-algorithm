import P196.Direct196Nongrowth.TwoLowJSixEmptyRank

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open SevenColumn SevenColumn.Certificate
open Direct196Nongrowth.TwoLowJSixEmptyRank

example : CheckedRows emptyTree prefixPredecessors := by
  exact @Direct196Nongrowth.TwoLowJSixEmptyRank.checked_empty_rows

example (p : List Nat) (hp : p ∈ emptyTargets) :
    lookup emptyTree p = some 0 := by
  exact @Direct196Nongrowth.TwoLowJSixEmptyRank.lookup_empty_zero p hp

example (t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 ∈ emptyTargets) : False := by
  exact @Direct196Nongrowth.TwoLowJSixEmptyRank.numeric196_not_empty_six t ht d L hd hp

example (t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (v : Nat) (hv : v ≤ 18)
    (hp : wordPrefix (columnSum d L) 6 = [1, 3, 10, 13, 10, v]) : v ≤ 15 := by
  exact @Direct196Nongrowth.TwoLowJSixEmptyRank.numeric196_ten_sixth_upper t ht d L hd v hv hp

example (t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (v : Nat) (hv : v ≤ 18)
    (hp : wordPrefix (columnSum d L) 6 = [1, 3, 10, 13, 11, v]) : v ≤ 16 := by
  exact @Direct196Nongrowth.TwoLowJSixEmptyRank.numeric196_eleven_sixth_upper t ht d L hd v hv hp

#print axioms Direct196Nongrowth.TwoLowJSixEmptyRank.checked_empty_rows
#print axioms Direct196Nongrowth.TwoLowJSixEmptyRank.lookup_empty_zero
#print axioms Direct196Nongrowth.TwoLowJSixEmptyRank.numeric196_not_empty_six
#print axioms Direct196Nongrowth.TwoLowJSixEmptyRank.numeric196_ten_sixth_upper
#print axioms Direct196Nongrowth.TwoLowJSixEmptyRank.numeric196_eleven_sixth_upper
