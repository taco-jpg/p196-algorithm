import CompactActualCapBridge
import CompactRootCapObstruction

namespace Rec0Rotation.CompactCoreCapExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
set_option autoImplicit false
set_option Elab.async false

theorem no_compact_core_cap
    (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2 ≤ C.length)
    (hcore : Core (profileEighty C k)) :
    ¬ (compactCheck 0 C=true) :=
  CompactActualCapBridge.compact_check_core_cap_impossible
    CompactRootCapObstruction.all_core_safe C hb hs k hk hcore

theorem compact_core_cap_check_false
    (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2 ≤ C.length)
    (hcore : Core (profileEighty C k)) :
    compactCheck 0 C=false := by
  cases h : compactCheck 0 C with
  | false => rfl
  | true => exact False.elim (no_compact_core_cap C hb hs k hk hcore h)

#print axioms no_compact_core_cap
#print axioms compact_core_cap_check_false
end Rec0Rotation.CompactCoreCapExclusion
