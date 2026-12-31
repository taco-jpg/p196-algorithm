import CompactActualCenterRoot
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactActualCenterRoot
set_option autoImplicit false

example (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5) (hcheck : compactCheck 0 C=true)
    (hcenter : ∀ t : Time80,
      ((compactRun 0 C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    ∃ f : Block → Bit,
      profileEighty C k=CompactVariableRoot.rootFamily f :=
  actual_fixed_center_trace_is_root C k hb hs hlen hcheck hcenter

example (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5) (hcheck : compactCheck 0 C=true)
    (hcenter : ∀ t : Time80,
      ((compactRun 0 C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    Core (profileEighty C k) :=
  actual_fixed_center_trace_is_core C k hb hs hlen hcheck hcenter

#print axioms Rec0Rotation.CompactActualCenterRoot.actual_fixed_center_trace_is_root
#print axioms Rec0Rotation.CompactActualCenterRoot.actual_fixed_center_trace_is_core
