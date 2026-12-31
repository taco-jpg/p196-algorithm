import P196.Direct196Nongrowth.KFourUnitFourReturnPhysicalControl

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap DecimalMass
open Direct196Nongrowth.KFourUnitFourReturnPhysicalControl
set_option autoImplicit false
set_option Elab.async false

example : Nat → Nat :=
  @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedValue

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedValue
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedValue

example : Nat → Nat :=
  @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedWidth

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedWidth
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedWidth

example : Nat → Nat → Nat :=
  @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedDigits

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedDigits
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedDigits

example (q : Nat) : Nat → Nat :=
  @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedColumns q

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedColumns
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.fixedColumns

example (E F H : Nat → Nat) (L : Nat) : Prop :=
  @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.ExpandedGuard E F H L

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.ExpandedGuard
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.ExpandedGuard

example
    (t : Nat) (N W : Nat → Nat) (d : Nat → Nat → Nat) : Prop :=
  @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl t N W d

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.PhysicalNineStepControl

example (t : Nat) : Prop :=
  @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.OriginalRowOccurrence t

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.OriginalRowOccurrence
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalControl.OriginalRowOccurrence
