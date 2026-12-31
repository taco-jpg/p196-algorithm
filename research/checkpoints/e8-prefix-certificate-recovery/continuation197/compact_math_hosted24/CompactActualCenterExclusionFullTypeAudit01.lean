import CompactActualCenterExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactActualCenterExclusion
set_option autoImplicit false

example (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hk : k+4 ≤ C.length)
    (hhead : ∀ i : Time80, columnEighty C k i =
      if i.val%2=0 then 0 else 10) :
    ¬ (compactCheck 0 C=true) :=
  no_compact_alternating_zero_ten_cut C k hb hs hk hhead

example (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5)
    (hcenter : ∀ t : Time80,
      ((compactRun 0 C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    ¬ (compactCheck 0 C=true) :=
  no_compact_actual_fixed_center_trace C k hb hs hlen hcenter

#print axioms Rec0Rotation.CompactActualCenterExclusion.no_compact_alternating_zero_ten_cut
#print axioms Rec0Rotation.CompactActualCenterExclusion.no_compact_actual_fixed_center_trace
