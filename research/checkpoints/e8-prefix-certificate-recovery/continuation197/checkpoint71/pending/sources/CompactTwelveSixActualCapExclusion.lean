import CompactTwelveSixCapObstruction
import CompactCutActualExclusion

/-! Conditional physical application at the SAME original cut and epoch.
The terminal stock profile remains an explicit premise. -/
namespace Rec0Rotation.CompactTwelveSixActualCapExclusion
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactTwelveSixPredecessor
open Rec0Rotation.CompactTwelveSixCapObstruction
open Rec0Rotation.CompactCutCapExtraction
open Rec0Rotation.CompactCutActualExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

/-- An actual original fixed-return cap cannot end at the 12/6 stock.
No middle-row realization or inferred center condition is substituted. -/
theorem no_compact_cut_twelve_six_cap
    (u : Fin 20) (C : List Nat) (hb : Bounded C) (hs : C.reverse=C)
    (k : Nat) (hk : k+2≤C.length)
    (hstock : cutProfileEighty u.val C k=stockProfile) :
    ¬ compactCheck u.val C=true := by
  intro hcheck
  obtain ⟨hstart,hpath,hend⟩ :=
    compact_check_reversed_cut_path u.val C hb hs hcheck k hk
  exact (no_finite_twelve_six_to_cut_donor_path u k
    (reversedCutProfile u.val C k) (reversedCutColumn u.val C k)
    (hstart.trans hstock) hpath) hend

#print axioms no_compact_cut_twelve_six_cap
end Rec0Rotation.CompactTwelveSixActualCapExclusion
