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
    (A B G E : Nat → Nat) (V U i : Nat)
    (hC : CoupledRows A B G E V U) (hi0 : 0 < i) (hi : i < V) : 
    BridgeRelation (sameBridgeCut A B G E V U i)
      (sameBridgeCut A B G E V U (i + 1)) (sameBridgeColumn A B G E U i) :=
  same_bridge_relation A B G E V U i hC hi0 hi

#print axioms same_bridge_relation

example
    (A B G E : Nat → Nat) (V U a n : Nat)
    (hC : CoupledRows A B G E V U) (ha0 : 0 < a) (hRoom : a + n ≤ V) : 
    BridgePath (fun k => sameBridgeCut A B G E V U (a + k))
      (fun k => sameBridgeColumn A B G E U (a + k)) n :=
  same_bridge_path A B G E V U a n hC ha0 hRoom

#print axioms same_bridge_path

example : 
    BridgeRelation stationaryBridgeCut stationaryBridgeCut stationaryBridgeColumn :=
  stationary_bridge_relation

#print axioms stationary_bridge_relation

example (n : Nat) : 
    BridgePath (fun _ => stationaryBridgeCut) (fun _ => stationaryBridgeColumn) n :=
  stationary_bridge_paths n

#print axioms stationary_bridge_paths

example (rank : BridgeCut → Nat) : 
    ¬ (∀ s t v, BridgeRelation s t v → 0 < v.middle → rank t < rank s) :=
  no_positive_bridge_strict_rank rank

#print axioms no_positive_bridge_strict_rank

example
    (B G : Nat → Nat) (U b : Nat)
    (hB : Admissible U B) (hNG : carry B U = 0)
    (hMap : ∀ i, i < U → nextColumns B U i = G i)
    (hRoom : b + 1 < U) (hZero : G b = 0 ∧ G (b + 1) = 0) : 
    DoubleZeroSourceModes B U b :=
  same_double_zero_modes B G U b hB hNG hMap hRoom hZero

#print axioms same_double_zero_modes

example
    (Q Z Y A B G E : Nat → Nat) (K U i r : Nat)
    (hC : CoupledRows A B G E (K + 1) U) (hi : i + 5 < K)
    (hOld : LargeEightZeroSmallPorts Q Z Y A B G E K U i)
    (hBNine : B (i + 5) = 9) (hGZero : G (i + 6) = 0)
    (hr : 2 ≤ r) (hRoom : i + 8 + r < U)
    (hPositive : ∀ k, 0 < k → k ≤ r → 0 < G (i + 6 + k))
    (hExit : G (i + 7 + r) = 0 ∧ G (i + 8 + r) = 0) : 
    PostZeroBridgeReport A B G E (K + 1) U (i + 6) r :=
  same_post_zero_bridge Q Z Y A B G E K U i r hC hi hOld hBNine hGZero hr hRoom hPositive hExit

#print axioms same_post_zero_bridge

example : 
    StationaryUpstreamCell 13 0 1 1 1 ∧
    StationaryUpstreamCell 13 1 1 1 0 ∧
    StationaryUpstreamCell 3 1 0 0 0 ∧
    StationaryUpstreamCell 3 0 0 0 1 :=
  stationary_upstream_four_cycle

#print axioms stationary_upstream_four_cycle
