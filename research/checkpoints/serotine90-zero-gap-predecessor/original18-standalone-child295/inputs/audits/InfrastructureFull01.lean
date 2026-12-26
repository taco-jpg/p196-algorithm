import P196.Agent104P620Witness.PrefixInverse

namespace SevenColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Exact imported statements for established dependency artifact interoperability only. Zero new mathematical endpoint credit. -/

example {p s : List Nat} {x y : Nat}
    (h : NoOverflow p s x y) : s ∈ noOverflowPred p x y := by
  exact @SevenColumn.NoOverflow.mem_noOverflowPred p s x y h

#print axioms SevenColumn.NoOverflow.mem_noOverflowPred

example {p s : List Nat} {a x y : Nat}
    (h : OverflowTail p s a x y) : s ∈ overflowTailPred p a x y := by
  exact @SevenColumn.OverflowTail.mem_overflowTailPred p s a x y h

#print axioms SevenColumn.OverflowTail.mem_overflowTailPred

example {p s : List Nat} {a x y : Nat}
    (h : OverflowTail p s a x y) : ∃ z, z < 2 ∧ carry a z = y := by
  exact @SevenColumn.OverflowTail.outer_carry p s a x y h

#print axioms SevenColumn.OverflowTail.outer_carry

example {v a z : Nat} (ha : a < 19) (hz : z < 2)
    (hy : carry a z = 1) (hv : v = 1 + lowDigit a 0) :
    v ≤ 10 ∧ overflowFirst v = a := by
  exact @SevenColumn.overflowFirst_eq v a z ha hz hy hv

#print axioms SevenColumn.overflowFirst_eq

example {p s : List Nat}
    (h : LongCompatible p s) : s ∈ prefixPredecessors p := by
  exact @SevenColumn.longCompatible_mem_prefixPredecessors p s h

#print axioms SevenColumn.longCompatible_mem_prefixPredecessors

example {p s : List Nat} {x y : Nat} :
    s ∈ noOverflowPred p x y ↔ NoOverflow p s x y := by
  exact @SevenColumn.noOverflowPred_mem_iff p s x y

#print axioms SevenColumn.noOverflowPred_mem_iff

example {p s : List Nat} {a x y : Nat} :
    s ∈ overflowTailPred p a x y ↔ OverflowTail p s a x y := by
  exact @SevenColumn.overflowTailPred_mem_iff p s a x y

#print axioms SevenColumn.overflowTailPred_mem_iff

example {v : Nat} (hvpos : 0 < v) (hv : v ≤ 10) :
    0 < overflowFirst v ∧ overflowFirst v < 19 ∧
      v = 1 + lowDigit (overflowFirst v) 0 := by
  exact @SevenColumn.overflowFirst_properties v hvpos hv

#print axioms SevenColumn.overflowFirst_properties

example {p s : List Nat} :
    s ∈ prefixPredecessors p ↔ LongCompatible p s := by
  exact @SevenColumn.mem_prefixPredecessors_iff p s

#print axioms SevenColumn.mem_prefixPredecessors_iff

example {p s : List Nat} {x y : Nat}
    (h : NoOverflow p s x y) : s.length = p.length := by
  exact @SevenColumn.NoOverflow.length_eq p s x y h

#print axioms SevenColumn.NoOverflow.length_eq

example {p s : List Nat} {a x y : Nat}
    (h : OverflowTail p s a x y) : s.length = p.length := by
  exact @SevenColumn.OverflowTail.length_eq p s a x y h

#print axioms SevenColumn.OverflowTail.length_eq

example {p s : List Nat}
    (h : LongCompatible p s) : s.length = p.length := by
  exact @SevenColumn.LongCompatible.length_eq p s h

#print axioms SevenColumn.LongCompatible.length_eq

example {p s : List Nat} {x y : Nat}
    (h : NoOverflow p s x y) : ∀ a ∈ s, a < 19 := by
  exact @SevenColumn.NoOverflow.source_lt19 p s x y h

#print axioms SevenColumn.NoOverflow.source_lt19

example {p s : List Nat} {a x y : Nat}
    (h : OverflowTail p s a x y) : ∀ b ∈ s, b < 19 := by
  exact @SevenColumn.OverflowTail.source_lt19 p s a x y h

#print axioms SevenColumn.OverflowTail.source_lt19

example {p s : List Nat}
    (h : LongCompatible p s) : ∀ a ∈ s, a < 19 := by
  exact @SevenColumn.LongCompatible.source_lt19 p s h

#print axioms SevenColumn.LongCompatible.source_lt19

example {p s : List Nat}
    (h : LongCompatible p s) : 0 < s.headD 0 := by
  exact @SevenColumn.LongCompatible.positive_exterior p s h

#print axioms SevenColumn.LongCompatible.positive_exterior

example : prefixPredecessors [0] = [] := by
  exact @SevenColumn.zero_exterior_has_no_predecessors

#print axioms SevenColumn.zero_exterior_has_no_predecessors

example : [9] ∈ prefixPredecessors [10] := by
  exact @SevenColumn.nine_overflow_boundary

#print axioms SevenColumn.nine_overflow_boundary

example : prefixPredecessors [1, 9, 6] = [] := by
  exact @SevenColumn.prefix_196_has_no_predecessors

#print axioms SevenColumn.prefix_196_has_no_predecessors

end SevenColumn
