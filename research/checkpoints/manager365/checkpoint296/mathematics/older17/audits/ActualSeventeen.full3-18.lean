import P196.Direct196Nongrowth.TwoEntryActualSeventeenAncestry

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.TwoEntrySeventeenBackwardCore
open Direct196Nongrowth.TwoEntryTwelveOneSeventeenAncestry
open Direct196Nongrowth.TwoEntryActualSeventeenAncestry
set_option autoImplicit false
set_option Elab.async false

example (tau H : Nat) (d : Nat → Nat) :
    Direct196Nongrowth.TwoEntryActualSeventeenAncestry.Actual12117117Ancestry tau H d ↔
    (Actual12117Ancestry tau H d ∧
  columnSum d H 3 = 1 ∧ columnSum d H 4 = 17 ∧
  ∃ v V, Canonical (orbit 196 (tau - 1)) v V ∧
    step (orbit 196 (tau - 1)) = orbit 196 tau ∧
    SameIncomingDigits v d V H ∧
    SixZeroEighteenPorts (columnSum v V) V H ∧
    Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum v V) 3) ∧
    TwelveOneSeventeenDigits d H ∧
    ∃ u U, Canonical (orbit 196 (tau - 2)) u U ∧
      step (orbit 196 (tau - 2)) = orbit 196 (tau - 1) ∧
      SameIncomingDigits u v U V ∧
      ThreeZeroNinePorts (columnSum u U) U V ∧
      Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum u U) 3) ∧
      SixZeroEighteenDigits v V ∧
      H = V ∧ V = U ∧ 6 ≤ U ∧
      columnSum v V 3 = 10 ∧ carry (columnSum v V) 4 = 1 ∧
      carry (columnSum v V) (V - 4) = 0 ∧
      columnSum v V 4 = 8 ∧ carry (columnSum v V) 5 = 0 ∧
      carry (columnSum v V) (V - 5) = 0 ∧
      columnSum u U 3 = 5 ∧ carry (columnSum u U) 4 = 0 ∧
      carry (columnSum u U) (U - 4) = 0 ∧
      columnSum u U 4 = 4 ∧ carry (columnSum u U) 5 = 0 ∧
      carry (columnSum u U) (U - 5) = 0 ∧
      ∃ r M, Canonical (orbit 196 (tau - 3)) r M ∧
        step (orbit 196 (tau - 3)) = orbit 196 (tau - 2) ∧
        SameIncomingDigits r u M U ∧
        Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum r M) 3) ∧
        ∃ a L, Canonical (orbit 196 (tau - 4)) a L ∧
          step (orbit 196 (tau - 4)) = orbit 196 (tau - 3) ∧
          SameIncomingDigits a r L M ∧
          Agent124.Forward.Mem Agent124.FwdW3.fset (wordPrefix (columnSum a L) 3) ∧
          100 ≤ tau - 4 ∧ 5 ≤ L ∧
          carry (columnSum r M) M = 0 ∧ M = U ∧
          carry (columnSum a L) L = 1 ∧ L + 1 = M ∧
          Forced11922Ports M (columnSum r M) ∧
          Growing1018Ports L (columnSum a L)) := Iff.rfl

#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.Actual12117117Ancestry

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (old : Actual12117Ancestry tau H d)
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 17) :
    Actual12117117Ancestry tau H d :=
  Direct196Nongrowth.TwoEntryActualSeventeenAncestry.retain_existing_12117117 tau H d ht old h3 h4

#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.retain_existing_12117117

example
    (tau H : Nat) (d : Nat → Nat)
    (ht : 105 ≤ tau) (hcan : Canonical (orbit 196 tau) d H)
    (hprefix : wordPrefix (columnSum d H) 3 = [12,1,17])
    (h3 : columnSum d H 3 = 1) (h4 : columnSum d H 4 = 17) :
    Actual12117117Ancestry tau H d :=
  Direct196Nongrowth.TwoEntryActualSeventeenAncestry.actual_12117117_ancestry tau H d ht hcan hprefix h3 h4

#print axioms Direct196Nongrowth.TwoEntryActualSeventeenAncestry.actual_12117117_ancestry

