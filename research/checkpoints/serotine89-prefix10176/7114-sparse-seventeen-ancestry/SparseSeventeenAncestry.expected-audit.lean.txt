import P196.Prefix10176.SparseSeventeenAncestry

/-! SOURCE_ONLY_UNCOMPILED. Full same-history expected type; all30 binders explicitly applied. -/

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

example
    (A B C D E F Q : Nat → Nat) (L : Nat)
    (hL : 5 ≤ L) (haA : Admissible L A)
    (hAB : PhysicalStep A B L L)
    (hBC : PhysicalStep B C L (L + 1))
    (hCD : PhysicalStep C D (L + 1) (L + 1))
    (hDE : PhysicalStep D E (L + 1) (L + 1))
    (hEF : PhysicalStep E F (L + 1) (L + 2))
    (hFQ : PhysicalStep F Q (L + 2) (L + 2))
    (hzA : carry A L = 0) (hgB : carry B L = 1)
    (hzC : carry C (L + 1) = 0) (hzD : carry D (L + 1) = 0)
    (hgE : carry E (L + 1) = 1) (hzF : carry F (L + 2) = 0)
    (hHeads :
      ((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9) ∧ (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)) ∨
      ((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14) ∧ (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9)) ∨
      ((A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9) ∧ (B 0 = 12 ∧ B 1 = 16 ∧ B 2 = 18)))
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hFp : F 0 = 5 ∧ F 1 = 8 ∧ F 2 = 13)
    (hQp : Q 0 = 10 ∧ Q 1 = 17 ∧ Q 2 = 6)
    (hC3 : C 3 = 18) (hQ3 : Q 3 = 17) :
    (((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 9) ∧
       (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9) ∧
       B 3 = 9 ∧ carry B (L - 4) = 0 ∧ carry A (L - 4) = 1 ∧
       ((A 3 = 9 ∧ carry A (L - 5) = 1) ∨
        (A 3 = 14 ∧ carry A (L - 5) = 0)) ∧
       ((A 4 = 12 ∧ B 4 = 5 ∧ C 4 = 14) ∨
        (A 4 = 13 ∧ B 4 = 7 ∧ C 4 = 16))) ∨
     ((A 0 = 6 ∧ A 1 = 3 ∧ A 2 = 14) ∧
       (B 0 = 12 ∧ B 1 = 7 ∧ B 2 = 9) ∧
       A 3 = 14 ∧ B 3 = 9 ∧ carry A (L - 4) = 0 ∧
       carry A (L - 5) = 0 ∧ carry B (L - 4) = 0 ∧
       ((A 4 = 2 ∧ B 4 = 5 ∧ C 4 = 14) ∨
        (A 4 = 3 ∧ B 4 = 7 ∧ C 4 = 16))) ∨
     ((A 0 = 6 ∧ A 1 = 8 ∧ A 2 = 9) ∧
       (B 0 = 12 ∧ B 1 = 16 ∧ B 2 = 18) ∧
       A 3 = 9 ∧ B 3 = 18 ∧ carry A (L - 4) = 0 ∧
       ((A 4 = 2 ∧ B 4 = 5 ∧ C 4 = 14 ∧
           carry A (L - 5) = 1 ∧ carry B (L - 4) = 0) ∨
        (A 4 = 3 ∧ B 4 = 7 ∧ C 4 = 16 ∧
           carry A (L - 5) = 1 ∧ carry B (L - 4) = 0) ∨
        (A 4 = 7 ∧ B 4 = 14 ∧ C 4 = 14 ∧
           carry A (L - 5) = 0 ∧ carry B (L - 4) = 1) ∨
        (A 4 = 8 ∧ B 4 = 16 ∧ C 4 = 16 ∧
           carry A (L - 5) = 0 ∧ carry B (L - 4) = 1)))) := by
  exact P196.Prefix10176.SparseSeventeenAncestry.physical_sparse_ancestor_fifth_cases
    (A := A) (B := B) (C := C) (D := D)
    (E := E) (F := F) (Q := Q) (L := L)
    (hL := hL) (haA := haA) (hAB := hAB) (hBC := hBC)
    (hCD := hCD) (hDE := hDE) (hEF := hEF) (hFQ := hFQ)
    (hzA := hzA) (hgB := hgB) (hzC := hzC) (hzD := hzD)
    (hgE := hgE) (hzF := hzF) (hHeads := hHeads) (hCp := hCp)
    (hDp := hDp) (hEp := hEp) (hFp := hFp) (hQp := hQp)
    (hC3 := hC3) (hQ3 := hQ3)

#print axioms P196.Prefix10176.SparseSeventeenAncestry.physical_sparse_ancestor_fifth_cases
