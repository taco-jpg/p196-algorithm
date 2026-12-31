import CompactCoreCapExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial Rec0Rotation
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactCoreCapExclusion
set_option autoImplicit false

example (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2 ≤ C.length)
    (hcore : Core (profileEighty C k)) :
    ¬ (compactCheck 0 C=true) :=
  no_compact_core_cap C hb hs k hk hcore

example (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2 ≤ C.length)
    (hcore : Core (profileEighty C k)) :
    compactCheck 0 C=false :=
  compact_core_cap_check_false C hb hs k hk hcore

#print axioms Rec0Rotation.CompactCoreCapExclusion.no_compact_core_cap
#print axioms Rec0Rotation.CompactCoreCapExclusion.compact_core_cap_check_false
