import P196.Prefix10176.OnePredecessorSixHeads

/-! SOURCE_ONLY_UNCOMPILED. Complete one-edge expected type; all8 binders applied. -/

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

example
    (Z A : Nat → Nat) (V L : Nat)
    (hV : 3 ≤ V) (haZ : Admissible V Z)
    (hZA : PhysicalStep Z A V L)
    (hHeads :
      (A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9) ∨
      (A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14) ∨
      (A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9)) :
    (((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9) ∧
       L = V ∧ carry Z V = 0 ∧ Z 0 = 3 ∧ Z 1 = 1 ∧
       (Z 2 = 9 ∨ Z 2 = 14) ∧ carry Z 1 = 0 ∧ carry Z 2 = 0 ∧
       carry Z (V - 1) = 0 ∧ carry Z (V - 2) = 1 ∧ carry Z (V - 3) = 1) ∨
     ((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14) ∧
       L = V ∧ carry Z V = 0 ∧ Z 0 = 3 ∧ Z 1 = 1 ∧ Z 2 = 17 ∧
       carry Z 1 = 0 ∧ carry Z 2 = 0 ∧
       carry Z (V - 1) = 0 ∧ carry Z (V - 2) = 1 ∧ carry Z (V - 3) = 0) ∨
     ((A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9) ∧
       ((L = V ∧ carry Z V = 0 ∧ Z 0 = 3 ∧ Z 1 = 4 ∧ Z 2 = 4 ∧
          carry Z 1 = 0 ∧ carry Z 2 = 0 ∧
          carry Z (V - 1) = 0 ∧ carry Z (V - 2) = 0 ∧ carry Z (V - 3) = 1) ∨
        (L = V + 1 ∧ carry Z V = 1 ∧ Z 0 = 15 ∧ carry Z 1 = 1 ∧
          ((Z 1 = 2 ∧ carry Z 2 = 0 ∧ carry Z (V - 1) = 0) ∨
           (Z 1 = 11 ∧ carry Z 2 = 1 ∧ carry Z (V - 1) = 1)) ∧
          ((Z 2 = 7 ∧ carry Z (V - 2) = 0) ∨
           (Z 2 = 16 ∧ carry Z (V - 2) = 1)) ∧
          carry Z (V - 3) ≤ 1)))) := by
  exact P196.Prefix10176.OnePredecessorSixHeads.physical_one_predecessor_six_heads
    (Z := Z) (A := A) (V := V) (L := L)
    (hV := hV) (haZ := haZ) (hZA := hZA) (hHeads := hHeads)

#print axioms P196.Prefix10176.OnePredecessorSixHeads.physical_one_predecessor_six_heads
