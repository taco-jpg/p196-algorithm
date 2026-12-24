import P196.Prefix10176.SparseSeventeenNextColumns

/-! SOURCE_ONLY_UNCOMPILED. Full intended type; all22 named binders applied.
The dependency SparseSeventeenForward was accepted at run51684400477. -/

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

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
    7 ≤ W ∧
    (Q 4 = 16 → Q 5 = 18 ∧ Q 6 = 18) ∧
    (Q 4 ≠ 18 → Q 5 ≠ 1) ∧
    (Q 4 = 17 → Q 5 = 10 →
      C 5 = 10 ∧ D 5 = 2 ∧ E 5 = 5 ∧ F 5 = 15 ∧
      carry C (W - 6) = 1 ∧ carry D (W - 6) = 0 ∧
      carry F (W - 5) = 0) := by
  exact P196.Prefix10176.SparseSeventeenNextColumns.physical_sparse_seventeen_next_columns
    (C := C) (D := D) (E := E) (F := F) (Q := Q) (W := W)
    (hW := hW) (haC := haC) (hCD := hCD) (hDE := hDE)
    (hEF := hEF) (hFQ := hFQ) (hzC := hzC) (hzD := hzD)
    (hgE := hgE) (hzF := hzF) (hCp := hCp) (hDp := hDp)
    (hEp := hEp) (hFp := hFp) (hQp := hQp) (hQ17 := hQ17)

#print axioms P196.Prefix10176.SparseSeventeenNextColumns.physical_sparse_seventeen_next_columns
