import P196.Direct196Overflow.AZeroFullColumns
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false

example : ∀ (L : Nat) (q : Nat → Nat)
    (_ha : Admissible L q) (i : Nat) (_hi : i < L),
    Transition (actualState L q i) (q i) (actualState L q (i+1)) :=
  @Direct196Overflow.AZeroFullColumns.actual_transition_full

example : ∀ (L : Nat) (q : Nat → Nat)
    (_ha : Admissible L q) (i : Nat) (_hi : i < L),
    emit (actualState L q i) (q i) (actualState L q (i+1)).high =
      nextColumns q L i :=
  @Direct196Overflow.AZeroFullColumns.actual_emit_full

#print axioms Direct196Overflow.AZeroFullColumns.actual_transition_full
#print axioms Direct196Overflow.AZeroFullColumns.actual_emit_full
