import P196.Direct196Overflow.AZeroElevenTailActual
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false

example : ∀ (f e : Nat → Nat) (WF WE i : Nat),
    Admissible WF f → Admissible WE e →
    WF ≤ WE → 2*(i+2) ≤ WF →
    carry f WF = 1 → carry e WE = 0 →
    (∀ j, j < WF → nextColumns f WF j = e j) →
    f i = 5 → f (i+1) = 9 →
    e i = 5 → e (i+1) = 15 →
    nextColumns e WE (i+1) = 11 → False :=
  Direct196Overflow.AZeroElevenTailActual.physical_five_nine_tail_impossible

#print axioms Direct196Overflow.AZeroElevenTailActual.physical_five_nine_tail_impossible
