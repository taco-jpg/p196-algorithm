import P196.Actual196NongrowthAdjacency.GrowingControlWordObstruction

/-!
UNCOMPILED IMPORTED INTENDED-TYPE AUDIT.
One public endpoint. The full width-12 paired word is written explicitly.
Proof binders are named with underscores for the strict warning policy.
-/
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#check (P196.Actual196NongrowthAdjacency.GrowingControlWordObstruction.numeric_positive_time_excludes_growing_control_word :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 1 ≤ t)
    (d : Nat → Nat) (_hd : Canonical (orbit n t) d 12),
    (List.range 12).map (columnSum d 12) ≠
      [13, 5, 5, 3, 2, 7, 7, 2, 3, 5, 5, 13])

#print axioms P196.Actual196NongrowthAdjacency.GrowingControlWordObstruction.numeric_positive_time_excludes_growing_control_word
