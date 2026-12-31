import CompactCutActualExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactCutCapExtraction
open Rec0Rotation.CompactCutActualExclusion
set_option autoImplicit false

example (u : Nat) (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hcheck : compactCheck u C=true) (k : Nat) (hk : k+2≤C.length) :
    reversedCutProfile u C k 0=cutProfileEighty u C k ∧
      Path k (reversedCutProfile u C k) (reversedCutColumn u C k) ∧
      liftEighty (reversedCutProfile u C k k)=
        liftEighty (fun t : Time80 => donorPort u t.val) :=
  compact_check_reversed_cut_path u C hb hs hcheck k hk

example (u : Fin 20) (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2≤C.length) (hcore : Core (cutProfileEighty u.val C k)) :
    ¬ compactCheck u.val C=true :=
  no_compact_cut_core_cap u C hb hs k hk hcore

example (u : Fin 20) (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+4≤C.length)
    (hhead : ∀ i : Time80, cutColumnEighty u.val C k i =
      if i.val%2=0 then 0 else 10) :
    ¬ compactCheck u.val C=true :=
  no_compact_cut_alternating_zero_ten u C hb hs k hk hhead

example (u : Fin 20) (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5)
    (hcenter : ∀ t : Time80,
      ((compactRun u.val C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    ¬ compactCheck u.val C=true :=
  no_compact_cut_fixed_center_trace u C k hb hs hlen hcenter

#print axioms Rec0Rotation.CompactCutActualExclusion.compact_check_reversed_cut_path
#print axioms Rec0Rotation.CompactCutActualExclusion.no_compact_cut_core_cap
#print axioms Rec0Rotation.CompactCutActualExclusion.no_compact_cut_alternating_zero_ten
#print axioms Rec0Rotation.CompactCutActualExclusion.no_compact_cut_fixed_center_trace
