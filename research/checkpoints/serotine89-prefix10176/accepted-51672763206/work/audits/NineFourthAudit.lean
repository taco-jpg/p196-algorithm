import P196.Prefix10176.NineFourth

/-!
SOURCE_ONLY_UNCOMPILED. Full expected-type and axiom audit for all three
original endpoints. Every binder is explicitly supplied to the imported
declaration. This audit adds no independent mathematical proof.
-/

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Prefix10171.Branch1279Transport

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

example
    (C D E : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W C)
    (hCD : PhysicalStep C D W W)
    (hDE : PhysicalStep D E W W)
    (hzC : carry C W = 0) (hzD : carry D W = 0)
    (hCp : C 0 = 3 ∧ C 1 = 10 ∧ C 2 = 16)
    (hDp : D 0 = 7 ∧ D 1 = 1 ∧ D 2 = 14)
    (hE2 : E 2 = 9) : 14 ≤ C 3 := by
  exact P196.Prefix10176.NineFourth.physical_fourth_ge_fourteen
    (C := C) (D := D) (E := E) (W := W)
    (hW := hW) (haC := haC) (hCD := hCD) (hDE := hDE)
    (hzC := hzC) (hzD := hzD) (hCp := hCp) (hDp := hDp) (hE2 := hE2)

#print axioms P196.Prefix10176.NineFourth.physical_fourth_ge_fourteen

example
    (q : Nat → Nat) (W : Nat)
    (hW : 4 ≤ W) (haC : Admissible W q)
    (hzC : carry q W = 0)
    (hzD : carry (iterPairs q W 1).2 (iterPairs q W 1).1 = 0)
    (hCp : q 0 = 3 ∧ q 1 = 10 ∧ q 2 = 16)
    (hDp : (iterPairs q W 1).2 0 = 7 ∧ (iterPairs q W 1).2 1 = 1 ∧
      (iterPairs q W 1).2 2 = 14)
    (hE2 : (iterPairs q W 2).2 2 = 9) : 14 ≤ q 3 := by
  exact P196.Prefix10176.NineFourth.iterPairs_fourth_ge_fourteen
    (q := q) (W := W) (hW := hW) (haC := haC)
    (hzC := hzC) (hzD := hzD) (hCp := hCp) (hDp := hDp) (hE2 := hE2)

#print axioms P196.Prefix10176.NineFourth.iterPairs_fourth_ge_fourteen

example
    (n t W : Nat) (dC dD dE : Nat → Nat)
    (hW : 4 ≤ W)
    (hC : Canonical (orbit n t) dC W)
    (hD : Canonical (orbit n (t + 1)) dD W)
    (hE : Canonical (orbit n (t + 2)) dE W)
    (hzC : carry (columnSum dC W) W = 0)
    (hzD : carry (columnSum dD W) W = 0)
    (hCp : columnSum dC W 0 = 3 ∧ columnSum dC W 1 = 10 ∧
      columnSum dC W 2 = 16)
    (hDp : columnSum dD W 0 = 7 ∧ columnSum dD W 1 = 1 ∧
      columnSum dD W 2 = 14)
    (hE2 : columnSum dE W 2 = 9) : 14 ≤ columnSum dC W 3 := by
  exact P196.Prefix10176.NineFourth.canonical_orbit_fourth_ge_fourteen
    (n := n) (t := t) (W := W) (dC := dC) (dD := dD) (dE := dE)
    (hW := hW) (hC := hC) (hD := hD) (hE := hE)
    (hzC := hzC) (hzD := hzD) (hCp := hCp) (hDp := hDp) (hE2 := hE2)

#print axioms P196.Prefix10176.NineFourth.canonical_orbit_fourth_ge_fourteen
