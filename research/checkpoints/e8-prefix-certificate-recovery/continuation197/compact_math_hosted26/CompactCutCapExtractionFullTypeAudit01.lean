import CompactCutCapExtraction
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactCutCapExtraction
set_option autoImplicit false
set_option Elab.async false

example (u : Nat) (C : List Nat)
    (h : compactCheck u C=true) (r : Nat) :
    liftEighty (cutProfileEighty u C r) =
        (fun i : Time =>
          cutPort i.val (donorPort u i.val) (coreRow u C i.val) r) ∧
      liftEighty (cutColumnEighty u C r) =
        (fun i : Time => digitAt (coreRow u C i.val) r) :=
  compact_check_cut_profiles_are_lifts u C h r

example (u : Nat) (C : List Nat)
    (hb : Bounded C) (hs : C.reverse=C) (h : compactCheck u C=true)
    (k : Nat) (hk : k+2 ≤ C.length) :
    cutProfileEighty u C 0=(fun i : Time80 => donorPort u i.val) ∧
      ∀ r : Nat, r<k →
        Link (liftEighty (cutProfileEighty u C r))
          (liftEighty (cutColumnEighty u C r))
          (liftEighty (cutProfileEighty u C (r+1))) :=
  compact_check_cut_cap_links u C hb hs h k hk

example
    (u : Nat) (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5) (hcheck : compactCheck u C=true)
    (hcenter : ∀ t : Time80,
      ((compactRun u C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    ∃ f : Block → Bit,
      cutProfileEighty u C k=CompactVariableRoot.rootFamily f :=
  actual_cut_fixed_center_trace_is_root u C k hb hs hlen hcheck hcenter

example
    (u : Nat) (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5) (hcheck : compactCheck u C=true)
    (hcenter : ∀ t : Time80,
      ((compactRun u C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    Core (cutProfileEighty u C k) :=
  actual_cut_fixed_center_trace_is_core u C k hb hs hlen hcheck hcenter

#print axioms Rec0Rotation.CompactCutCapExtraction.compact_check_cut_profiles_are_lifts
#print axioms Rec0Rotation.CompactCutCapExtraction.compact_check_cut_cap_links
#print axioms Rec0Rotation.CompactCutCapExtraction.actual_cut_fixed_center_trace_is_root
#print axioms Rec0Rotation.CompactCutCapExtraction.actual_cut_fixed_center_trace_is_core
