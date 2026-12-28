import P196.Direct196Nongrowth.NongrowingOutputNineInverse

open P196 DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false

example (q : Nat→Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i<L)
    (hZero : carry q L=0)
    (hTarget : nextColumns q L i=9) :
    carry q i+backCarry q L (i+1)=1 ∧
      ((q i=4 ∧ carry q (i+1)=0 ∧ backCarry q L i=0) ∨
       (q i=9 ∧ carry q (i+1)=carry q i ∧
         backCarry q L i=backCarry q L (i+1)) ∨
       (q i=14 ∧ carry q (i+1)=1 ∧ backCarry q L i=1)) := by
  exact Direct196Nongrowth.NongrowingOutputNineInverse.nongrowing_output_nine_inverse
    q L i hq hi hZero hTarget

#print axioms P196.Direct196Nongrowth.NongrowingOutputNineInverse.nongrowing_output_nine_inverse
