import P196.Prefix10176.RemainingPredecessorFourth

/-! SOURCE_ONLY_UNCOMPILED. Both full expected types retain actual row carries. -/

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example
    (A B C : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L) (haA : Admissible L A)
    (hAB : PhysicalStep A B L L)
    (hBC : PhysicalStep B C L (L + 1))
    (hzA : carry A L = 0) (hgB : carry B L = 1)
    (hAp : A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14)
    (hBp : B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hC3 : 16 ≤ C 3) :
    carry A (L - 3) = 1 ∧
    ((A 3 = 13 ∧ B 3 = 7 ∧ C 3 = 16 ∧ carry A (L - 4) = 0) ∨
     (A 3 = 13 ∧ B 3 = 8 ∧ C 3 = 17 ∧ carry A (L - 4) = 1) ∨
     (A 3 = 14 ∧ B 3 = 9 ∧ C 3 = 18 ∧ carry A (L - 4) = 0)) := by
  exact P196.Prefix10176.RemainingPredecessorFourth.physical_6314_predecessor_fourth_cases
    (A := A) (B := B) (C := C) (L := L)
    (hL := hL) (haA := haA) (hAB := hAB) (hBC := hBC)
    (hzA := hzA) (hgB := hgB) (hAp := hAp) (hBp := hBp)
    (hCp := hCp) (hC3 := hC3)

example
    (A B C : Nat → Nat) (L : Nat)
    (hL : 4 ≤ L) (haA : Admissible L A)
    (hAB : PhysicalStep A B L L)
    (hBC : PhysicalStep B C L (L + 1))
    (hzA : carry A L = 0) (hgB : carry B L = 1)
    (hAp : A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9)
    (hBp : B 0 = 12 ∧ B 1 = 16 ∧ B 2 = 18)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hC3 : 16 ≤ C 3) :
    carry A (L - 3) = 0 ∧ A 3 ≤ 9 ∧
    carry B (L - 2) = 1 ∧ carry B 3 = 1 ∧
    C 3 = (B 3 + 1) % 10 + (18 + carry B (L - 3)) % 10 ∧
    ((A 3 = 3 ∧ B 3 = 7 ∧ C 3 = 16 ∧
        carry A (L - 4) = 1 ∧ carry B (L - 3) = 0) ∨
     (A 3 = 4 ∧ B 3 = 8 ∧ C 3 = 17 ∧
        carry A (L - 4) = 0 ∧ carry B (L - 3) = 0) ∨
     (A 3 = 8 ∧ B 3 = 16 ∧ C 3 = 16 ∧
        carry A (L - 4) = 0 ∧ carry B (L - 3) = 1) ∨
     (A 3 = 8 ∧ B 3 = 17 ∧ C 3 = 17 ∧
        carry A (L - 4) = 1 ∧ carry B (L - 3) = 1) ∨
     (A 3 = 9 ∧ B 3 = 18 ∧ C 3 = 18 ∧
        carry A (L - 4) = 0 ∧ carry B (L - 3) = 1)) := by
  exact P196.Prefix10176.RemainingPredecessorFourth.physical_689_predecessor_fourth_cases
    (A := A) (B := B) (C := C) (L := L)
    (hL := hL) (haA := haA) (hAB := hAB) (hBC := hBC)
    (hzA := hzA) (hgB := hgB) (hAp := hAp) (hBp := hBp)
    (hCp := hCp) (hC3 := hC3)

#print axioms P196.Prefix10176.RemainingPredecessorFourth.physical_6314_predecessor_fourth_cases
#print axioms P196.Prefix10176.RemainingPredecessorFourth.physical_689_predecessor_fourth_cases
