import P196.Prefix10176.FurtherGrowthBound

/-!
SOURCE_ONLY_UNCOMPILED. Exact expected-type and axiom audit for the
single physical endpoint. All seventeen binders are supplied by name.
This file adds no independent mathematical proof.
-/

open DecimalDigits FoldedDecimal
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

example
    (C D E F : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hEF : PhysicalStep E F W (W + 1))
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hgE : carry E W = 1)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hEp : E 0 = 14 ∧ E 1 = 3 ∧ E 2 = 9)
    (hF2 : F 2 = 13) :
    16 ≤ C 3 ∧ (C 3 = 16 → carry C (W - 4) = 1) := by
  exact P196.Prefix10176.FurtherGrowthBound.physical_fourth_ge_sixteen
    (C := C) (D := D) (E := E) (F := F) (W := W)
    (hW := hW) (haC := haC) (hCD := hCD) (hDE := hDE) (hEF := hEF)
    (hzC := hzC) (hzD := hzD) (hgE := hgE)
    (hCp := hCp) (hDp := hDp) (hEp := hEp) (hF2 := hF2)

#print axioms P196.Prefix10176.FurtherGrowthBound.physical_fourth_ge_sixteen
