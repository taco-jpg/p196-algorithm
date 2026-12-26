import P196.Agent104P620Witness.ActualPrefix

namespace SevenColumnProjection
open DecimalDigits FoldedDecimal OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Exact imported statements for established dependency artifact interoperability only. Zero new mathematical endpoint credit. -/

example (q : Nat → Nat) (start n : Nat) :
    segment q start n = (List.range' start n).map q := by
  exact @SevenColumnProjection.segment_eq_range_map q start n

#print axioms SevenColumnProjection.segment_eq_range_map

example (q : Nat → Nat) (k : Nat) :
    wordPrefix q k = (List.range k).map q := by
  exact @SevenColumnProjection.wordPrefix_eq_range_map q k

#print axioms SevenColumnProjection.wordPrefix_eq_range_map

example (q : Nat → Nat) (start n : Nat) :
    lowDigits (segment q start n) (DecimalDigits.carry q start) =
      segment (output q) start n := by
  exact @SevenColumnProjection.lowDigits_segment q start n

#print axioms SevenColumnProjection.lowDigits_segment

example (q : Nat → Nat) (L start n : Nat)
    (hs : ∀ i, i < L → q i = q (L - 1 - i)) (hw : start + n ≤ L) :
    highDigits (segment q start n) (DecimalDigits.carry q (L - (start + n))) =
      (DecimalDigits.carry q (L - start),
        segment (fun i => output q (L - 1 - i)) start n) := by
  exact @SevenColumnProjection.highDigits_segment q L start n hs hw

#print axioms SevenColumnProjection.highDigits_segment

example (f : Nat → Nat → Nat) (a b c : Nat → Nat)
    (sa sb sc n m : Nat) (hn : n ≤ m)
    (h : ∀ j, j < n → f (a (sa + j)) (b (sb + j)) = c (sc + j)) :
    List.zipWith f (segment a sa n) (segment b sb m) = segment c sc n := by
  exact @SevenColumnProjection.zip_segments f a b c sa sb sc n m hn h

#print axioms SevenColumnProjection.zip_segments

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk : k ≤ L) :
    forwardPrefix (wordPrefix q k) (DecimalDigits.carry q (L - k)) =
      wordPrefix (nextColumns q L) k := by
  exact @SevenColumnProjection.actual_forwardPrefix q L k ha hk

#print axioms SevenColumnProjection.actual_forwardPrefix

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk : k ≤ L) :
    ForwardAdmitted (wordPrefix q k) (wordPrefix (nextColumns q L) k) := by
  exact @SevenColumnProjection.actual_forward_admitted q L k ha hk

#print axioms SevenColumnProjection.actual_forward_admitted

example (q : Nat → Nat) (L : Nat) :
    DecimalDigits.carry q (L - L) = 0 := by
  exact @SevenColumnProjection.actual_full_width_inner_carry q L

#print axioms SevenColumnProjection.actual_full_width_inner_carry

example (q : Nat → Nat) (L start n : Nat)
    (ha : Admissible L q) (hw : start + n ≤ L)
    (ho : DecimalDigits.carry q L = 0) :
    SevenColumn.NoOverflow (segment (nextColumns q L) start n)
      (segment q start n) (DecimalDigits.carry q start)
      (DecimalDigits.carry q (L - start)) := by
  exact @SevenColumnProjection.actual_noOverflow q L start n ha hw ho

#print axioms SevenColumnProjection.actual_noOverflow

example (q : Nat → Nat) (L start n : Nat)
    (ha : Admissible L q) (hs : 0 < start) (hw : start + n ≤ L)
    (ho : DecimalDigits.carry q L = 1) :
    SevenColumn.OverflowTail (segment (nextColumns q L) start n)
      (segment q start n) (q (start - 1)) (DecimalDigits.carry q start)
      (DecimalDigits.carry q (L - start + 1)) := by
  exact @SevenColumnProjection.actual_overflowTail q L start n ha hs hw ho

#print axioms SevenColumnProjection.actual_overflowTail

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) :
    SevenColumn.LongCompatible (wordPrefix (nextColumns q L) k) (wordPrefix q k) := by
  exact @SevenColumnProjection.actual_longCompatible q L k ha hk0 hk

#print axioms SevenColumnProjection.actual_longCompatible

example (q : Nat → Nat) (L k : Nat)
    (ha : Admissible L q) (hk0 : 0 < k) (hk : k ≤ L) :
    wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k) := by
  exact @SevenColumnProjection.actual_mem_prefixPredecessors q L k ha hk0 hk

#print axioms SevenColumnProjection.actual_mem_prefixPredecessors

end SevenColumnProjection
