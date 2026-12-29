import P196.Direct196Nongrowth.NOPQPhysicalBExample
open DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.NOPQPhysicalBExample
set_option autoImplicit false
set_option Elab.async false

example : Admissible 23 q ∧ Admissible 24 p ∧ Admissible 24 o ∧
    Admissible 25 n ∧ Admissible 25 m ∧
    (∀ i, i < 24 → nextColumns q 23 i = p i) ∧
    (∀ i, i < 24 → nextColumns p 24 i = o i) ∧
    (∀ i, i < 25 → nextColumns o 24 i = n i) ∧
    (∀ i, i < 25 → nextColumns n 25 i = m i) ∧
    (carry q 23 = 1 ∧
    [q 0,q 1,q 2,q 3,q 4,q 5] = [17,6,7,2,2,0] ∧
    carry p 24 = 0 ∧
    [p 0,p 1,p 2,p 3,p 4,p 5] = [8,14,13,9,4,2] ∧
    carry o 24 = 1 ∧
    [o 0,o 1,o 2,o 3,o 4,o 5] = [17,9,7,9,9,5] ∧
    carry n 25 = 0 ∧
    [n 0,n 1,n 2,n 3,n 4,n 5] = [8,7,17,16,18,14] ∧
    carry m 25 = 1 ∧
    [m 0,m 1,m 2,m 3,m 4,m 5] = [16,15,15,14,18,9] ∧
    p 6 = 10 ∧ o 6 = 0 ∧ n 6 = 5 ∧
    carry p 7 = 1 ∧ carry p 17 = 0 ∧ carry o 18 = 0 ∧ carry o 7 = 0) := by
  exact P196.Direct196Nongrowth.NOPQPhysicalBExample.physical_B_configuration

#print axioms P196.Direct196Nongrowth.NOPQPhysicalBExample.physical_B_configuration
