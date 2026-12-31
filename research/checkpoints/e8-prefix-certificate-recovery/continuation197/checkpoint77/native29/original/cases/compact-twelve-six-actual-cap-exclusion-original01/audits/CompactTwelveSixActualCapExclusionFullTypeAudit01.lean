import CompactTwelveSixActualCapExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactTwelveSixPredecessor
open Rec0Rotation.CompactCutCapExtraction
open Rec0Rotation.CompactTwelveSixActualCapExclusion
set_option autoImplicit false
set_option Elab.async false

example
    (u : Fin 20) (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2≤C.length)
    (hstock : cutProfileEighty u.val C k=stockProfile) :
    ¬ compactCheck u.val C=true :=
  no_compact_cut_twelve_six_cap u C hb hs k hk hstock

#print axioms Rec0Rotation.CompactTwelveSixActualCapExclusion.no_compact_cut_twelve_six_cap
