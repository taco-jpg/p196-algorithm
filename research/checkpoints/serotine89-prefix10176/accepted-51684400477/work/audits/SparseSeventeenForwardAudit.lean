import P196.Prefix10176.SparseSeventeenForward

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

example
    (C D E F Q : Nat → Nat) (W : Nat)
    (hW : 5 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hEF : PhysicalStep E F W (W + 1))
    (hFQ : PhysicalStep F Q (W + 1) (W + 1))
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hgE : carry E W = 1) (hzF : carry F (W + 1) = 0)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hFp : F 0 = 5 ∧ F 1 = 8 ∧ F 2 = 13)
    (hQp : Q 0 = 10 ∧ Q 1 = 17 ∧ Q 2 = 6)
    (hQ17 : Q 3 = 17) :
    (Q 4 = 16 ∨ Q 4 = 17 ∨ Q 4 = 18) ∧
    carry Q 4 = 1 ∧ carry Q (W - 3) = 1 ∧
    ((F 4 = 8 ∧ Q 4 = 16 ∧ carry F (W - 4) = 0) ∨
     (F 4 = 8 ∧ Q 4 = 17 ∧ carry F (W - 4) = 1) ∨
     (F 4 = 9 ∧ Q 4 = 18 ∧ carry F (W - 4) = 0)) ∧
    (Q 4 ≠ 18 →
      C 4 = 16 ∧ D 4 = 14 ∧ E 4 = 9 ∧ F 4 = 8 ∧
      carry C (W - 5) = 1 ∧ carry D (W - 5) = 0 ∧
      carry E (W - 5) = 0 ∧ carry E (W - 4) = 0) := by
  exact P196.Prefix10176.SparseSeventeenForward.physical_sparse_seventeen_fifth
    (C := C) (D := D) (E := E) (F := F) (Q := Q) (W := W)
    (hW := hW) (haC := haC) (hCD := hCD) (hDE := hDE)
    (hEF := hEF) (hFQ := hFQ) (hzC := hzC) (hzD := hzD)
    (hgE := hgE) (hzF := hzF) (hCp := hCp) (hDp := hDp)
    (hEp := hEp) (hFp := hFp) (hQp := hQp) (hQ17 := hQ17)

#print axioms P196.Prefix10176.SparseSeventeenForward.physical_sparse_seventeen_fifth
