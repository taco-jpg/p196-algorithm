import P196.Direct196Overflow.AZeroAlternatingFiveFour
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example :
    ∀ (s : Nat → State) (q : Nat → Nat)
    (_ht : ∀ i, i < 13 → Transition (s i) (q i) (s (i+1)))
    (_hg : (s 0).overflow = 1) (_hl : (s 0).low ≤ 1)
    (_he : ∀ i, i < 13 →
      emit (s i) (q i) (s (i+1)).high =
        if i%2 = 0 then 5 else 4), False :=
  @Direct196Overflow.AZeroAlternatingFiveFour.growing_row_cannot_emit_thirteen_alternating_five_four

example :
    ∀ (L : Nat) (q : Nat → Nat) (j : Nat)
    (_ha : Admissible L q) (_hfit : j+12 < L)
    (_hg : DecimalDigits.carry q L = 1)
    (_hp : ∀ i, i < 13 →
      nextColumns q L (j+i) = if i%2 = 0 then 5 else 4), False :=
  @Direct196Overflow.AZeroAlternatingFiveFour.physical_growing_successor_cannot_alternate_five_four

#print axioms Direct196Overflow.AZeroAlternatingFiveFour.growing_row_cannot_emit_thirteen_alternating_five_four
#print axioms Direct196Overflow.AZeroAlternatingFiveFour.physical_growing_successor_cannot_alternate_five_four
