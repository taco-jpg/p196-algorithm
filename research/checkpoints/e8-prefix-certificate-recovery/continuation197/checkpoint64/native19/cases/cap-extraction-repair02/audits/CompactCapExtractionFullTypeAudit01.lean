import CompactCapExtraction
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactCapExtraction
set_option autoImplicit false

example (u : Nat) (C : List Nat) (h : compactCheck u C=true) (t : Nat) :
    coreRow u C (80+t)=coreRow u C t :=
  compact_check_rows_periodic u C h t

example (C : List Nat) (h : compactCheck 0 C=true) (r : Nat) :
    liftEighty (profileEighty C r)=(fun i : Time => actualPort C r i.val) ∧
      liftEighty (columnEighty C r)=(fun i : Time => actualColumn C r i.val) :=
  compact_check_profiles_are_lifts C h r

example (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (h : compactCheck 0 C=true) (k : Nat) (hk : k+2 ≤ C.length) :
    liftEighty (profileEighty C 0)=zeroDonorProfile ∧
      ∀ r : Nat, r<k →
        Link (liftEighty (profileEighty C r))
          (liftEighty (columnEighty C r))
          (liftEighty (profileEighty C (r+1))) :=
  compact_check_cap_links C hb hs h k hk

#print axioms Rec0Rotation.CompactCapExtraction.compact_check_rows_periodic
#print axioms Rec0Rotation.CompactCapExtraction.compact_check_profiles_are_lifts
#print axioms Rec0Rotation.CompactCapExtraction.compact_check_cap_links
