import CompactActualCenterRoot
import CompactCoreCapExclusion
import Lean.PrivateName

namespace Rec0Rotation.CompactActualCenterExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactCapExtraction
open Rec0Rotation.CompactRootCapFramework
set_option autoImplicit false
set_option Elab.async false

macro "sameActualZeroTenRoot" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactActualCenterRoot
    `Rec0Rotation.CompactActualCenterRoot.actual_zero_ten_column_root))

theorem no_compact_alternating_zero_ten_cut
    (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hk : k+4 ≤ C.length)
    (hhead : ∀ i : Time80, columnEighty C k i =
      if i.val%2=0 then 0 else 10) :
    ¬ (compactCheck 0 C=true) := by
  intro hcheck
  obtain ⟨f,hf⟩ := sameActualZeroTenRoot C k hb hs hk hcheck hhead
  have hcore : Core (profileEighty C k) := by
    rw [hf]
    exact Core.root f
  exact CompactCoreCapExclusion.no_compact_core_cap
    C hb hs k (by omega) hcore hcheck

theorem no_compact_actual_fixed_center_trace
    (C : List Nat) (k : Nat) (hb : Bounded C) (hs : C.reverse=C)
    (hlen : C.length=2*k+5)
    (hcenter : ∀ t : Time80,
      ((compactRun 0 C t.val).1.drop k).take (centerRow t.val).length =
        centerRow t.val) :
    ¬ (compactCheck 0 C=true) := by
  intro hcheck
  have hcore := CompactActualCenterRoot.actual_fixed_center_trace_is_core
    C k hb hs hlen hcheck hcenter
  exact CompactCoreCapExclusion.no_compact_core_cap
    C hb hs k (by omega) hcore hcheck

#print axioms no_compact_alternating_zero_ten_cut
#print axioms no_compact_actual_fixed_center_trace
end Rec0Rotation.CompactActualCenterExclusion
