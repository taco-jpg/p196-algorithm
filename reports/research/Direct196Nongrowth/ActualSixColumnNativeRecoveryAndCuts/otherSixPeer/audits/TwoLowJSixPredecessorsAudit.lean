import P196.Direct196Nongrowth.TwoLowJSixPredecessors

open SevenColumn Direct196Nongrowth.TwoLowJSixPredecessors

example : sixRows.all (fun row => decide (prefixPredecessors row.1 = row.2)) = true := by
  exact @Direct196Nongrowth.TwoLowJSixPredecessors.checked_rows

example (p : List Nat) (qs : List (List Nat)) (hrow : (p, qs) ∈ sixRows) :
    prefixPredecessors p = qs := by
  exact @Direct196Nongrowth.TwoLowJSixPredecessors.row_exact p qs hrow

example (p q : List Nat) (hp : p ∈ sixTargets) (hq : q ∈ prefixPredecessors p) :
    (p, q) ∈ sixPairs := by
  exact @Direct196Nongrowth.TwoLowJSixPredecessors.predecessor_supported p q hp hq

example (d : Nat) (q : List Nat) (hd : d ≤ 18)
    (hq : q ∈ prefixPredecessors [1, 3, 10, 13, 10, d]) : d ≤ 15 := by
  exact @Direct196Nongrowth.TwoLowJSixPredecessors.ten_sixth_column_upper d q hd hq

example (d : Nat) (q : List Nat) (hd : d ≤ 18)
    (hq : q ∈ prefixPredecessors [1, 3, 10, 13, 11, d]) : d ≤ 16 := by
  exact @Direct196Nongrowth.TwoLowJSixPredecessors.eleven_sixth_column_upper d q hd hq

#print axioms Direct196Nongrowth.TwoLowJSixPredecessors.checked_rows
#print axioms Direct196Nongrowth.TwoLowJSixPredecessors.row_exact
#print axioms Direct196Nongrowth.TwoLowJSixPredecessors.predecessor_supported
#print axioms Direct196Nongrowth.TwoLowJSixPredecessors.ten_sixth_column_upper
#print axioms Direct196Nongrowth.TwoLowJSixPredecessors.eleven_sixth_column_upper
