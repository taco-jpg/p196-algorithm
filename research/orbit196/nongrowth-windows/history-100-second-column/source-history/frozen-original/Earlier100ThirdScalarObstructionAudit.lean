import P196.Direct196Nongrowth.Earlier100ThirdScalarObstruction
open P196.Direct196Nongrowth.Earlier100ThirdColumn
open P196.Direct196Nongrowth.Earlier100ThirdScalarObstruction
set_option autoImplicit false
set_option Elab.async false
example (x : Nat) (hx : SourceThirdCases x) :
    ∃ y z w a b c d : Nat,
      ThirdRelations x y z w a b c d ∧
      y ≤ 17 ∧ z ≤ 15 ∧ w ≤ 11 ∧ w ≠ 3 ∧ w ≠ 8 :=
  every_source_case_survives_scalar_terminal_cuts x hx
#print axioms every_source_case_survives_scalar_terminal_cuts
