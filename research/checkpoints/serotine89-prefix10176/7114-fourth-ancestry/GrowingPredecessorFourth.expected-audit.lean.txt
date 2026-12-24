import P196.Prefix10176.GrowingPredecessorFourth

/-! SOURCE_ONLY_UNCOMPILED. Two complete imported expected-type examples. -/

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

example
    (B C : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L) (haB : Admissible L B)
    (hBC : PhysicalStep B C L (L + 1))
    (hgB : carry B L = 1)
    (hBp : B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hC3 : 16 ≤ C 3) :
    carry B (L - 2) = 0 ∧
    carry B (L - 3) = 0 ∧
    C 3 = B 3 + 9 ∧
    (B 3 = 7 ∨ B 3 = 8 ∨ B 3 = 9) ∧
    (B 3 = 9 → carry B (L - 4) = 0) := by
  exact P196.Prefix10176.GrowingPredecessorFourth.physical_growth_fourth_cases
    (B := B) (C := C) (L := L) (hL := hL)
    (haB := haB) (hBC := hBC) (hgB := hgB) (hBp := hBp)
    (hCp := hCp) (hC3 := hC3)

example
    (A B C : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L) (haA : Admissible L A)
    (hAB : PhysicalStep A B L L)
    (hBC : PhysicalStep B C L (L + 1))
    (hzA : carry A L = 0) (hgB : carry B L = 1)
    (hAp : A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9)
    (hBp : B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hC3 : 16 ≤ C 3) :
    carry A (L - 3) = 1 ∧
    ((A 3 = 13 ∧ B 3 = 7 ∧ C 3 = 16 ∧ carry A (L - 4) = 1) ∨
     (A 3 = 14 ∧ B 3 = 8 ∧ C 3 = 17 ∧ carry A (L - 4) = 0) ∨
     (A 3 = 9 ∧ B 3 = 9 ∧ C 3 = 18 ∧ carry A (L - 4) = 1) ∨
     (A 3 = 14 ∧ B 3 = 9 ∧ C 3 = 18 ∧ carry A (L - 4) = 1)) := by
  exact P196.Prefix10176.GrowingPredecessorFourth.physical_nongrowth_growth_fourth_cases
    (A := A) (B := B) (C := C) (L := L)
    (hL := hL) (haA := haA) (hAB := hAB) (hBC := hBC)
    (hzA := hzA) (hgB := hgB) (hAp := hAp) (hBp := hBp)
    (hCp := hCp) (hC3 := hC3)

#print axioms P196.Prefix10176.GrowingPredecessorFourth.physical_growth_fourth_cases
#print axioms P196.Prefix10176.GrowingPredecessorFourth.physical_nongrowth_growth_fourth_cases
