import CompactActualCapBridge
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactActualCapBridge
set_option autoImplicit false

example (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (h : compactCheck 0 C=true) (k : Nat) (hk : k+2 ≤ C.length) :
    reversedProfile C k 0=profileEighty C k ∧
      Path k (reversedProfile C k) (reversedColumn C k) ∧
      liftEighty (reversedProfile C k k)=zeroDonorProfile :=
  compact_check_reversed_cap_path C hb hs h k hk

example (hall : ∀ (n : Nat) (p : Time80 → Port), Core p → Safe p n)
    (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2 ≤ C.length)
    (hcore : Core (profileEighty C k)) :
    ¬ (compactCheck 0 C=true) :=
  compact_check_core_cap_impossible hall C hb hs k hk hcore

#print axioms Rec0Rotation.CompactActualCapBridge.compact_check_reversed_cap_path
#print axioms Rec0Rotation.CompactActualCapBridge.compact_check_core_cap_impossible
