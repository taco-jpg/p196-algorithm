import P196.Direct196Nongrowth.KFourUnitFourZeroRunBarrier

open DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourPositiveContinuationCore
open Direct196Nongrowth.KFourUnitFourCoupledExitCore
open Direct196Nongrowth.KFourUnitFourSecondBoundaryPauseCore
open Direct196Nongrowth.KFourUnitFourZeroRunProgress
open Direct196Nongrowth.KFourPositiveSecondCore
open Direct196Nongrowth.KFourPositiveResetCore
open Direct196Nongrowth.KFourPositiveExitResetCore
open Direct196Nongrowth.KFourUnitFourZeroRunBarrier

set_option autoImplicit false

example
    (previous_incoming previous_middle incoming_low incoming_back
      source_low source_back middle_low middle_back emitted_low emitted_back
      first_low first_back second_low second_back : Nat) : BridgeCut :=
  BridgeCut.mk previous_incoming previous_middle incoming_low incoming_back
    source_low source_back middle_low middle_back emitted_low emitted_back
    first_low first_back second_low second_back
#print axioms BridgeCut

example (incoming source middle emitted first second final : Nat) : BridgeColumn :=
  BridgeColumn.mk incoming source middle emitted first second final
#print axioms BridgeColumn

example (s : BridgeCut) : Prop := BridgeCutBounded s
#print axioms BridgeCutBounded

example (v : BridgeColumn) : Prop := BridgeColumnBounded v
#print axioms BridgeColumnBounded

example (s t : BridgeCut) (v : BridgeColumn) : Prop := BridgeRelation s t v
#print axioms BridgeRelation

example (A B G E : Nat → Nat) (V U i : Nat) : BridgeCut :=
  sameBridgeCut A B G E V U i
#print axioms sameBridgeCut

example (A B G E : Nat → Nat) (U i : Nat) : BridgeColumn :=
  sameBridgeColumn A B G E U i
#print axioms sameBridgeColumn

example (cuts : Nat → BridgeCut) (columns : Nat → BridgeColumn) (n : Nat) : Prop :=
  BridgePath cuts columns n
#print axioms BridgePath

example : BridgeCut := stationaryBridgeCut
#print axioms stationaryBridgeCut

example : BridgeColumn := stationaryBridgeColumn
#print axioms stationaryBridgeColumn

example (B : Nat → Nat) (U b : Nat) : Prop := DoubleZeroSourceModes B U b
#print axioms DoubleZeroSourceModes

example (A B G E : Nat → Nat) (V U a r : Nat) : Prop :=
  PostZeroBridgeReport A B G E V U a r
#print axioms PostZeroBridgeReport

example (p pl pb pln pbn : Nat) : Prop := StationaryUpstreamCell p pl pb pln pbn
#print axioms StationaryUpstreamCell
