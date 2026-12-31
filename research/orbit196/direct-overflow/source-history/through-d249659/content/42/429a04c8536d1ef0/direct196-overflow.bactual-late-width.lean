import Lean
import P196.Agent124ForwardInvariant.Agent124Forward
import P196.Agent104P620Witness.PalindromeBridge

/-! SOURCE_ONLY_UNCOMPILED.
Expose the width consequence of the original accepted clock100 seed.
The actual orbit value, canonical seed and monotone folded iteration are
reused unchanged; no orbit table or invariant is recomputed.
-/
namespace Direct196Overflow.BActualLateWidth
open Lychrel196 DecimalDigits FoldedDecimal
open CarryHistory OverflowCarryNormalization SevenColumnProjection SevenColumn.Certificate
open SevenColumnKernel.PalindromeBridge Agent124.Forward
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Every supplied canonical actual196 row at clock>=100 has own width>=47. -/
theorem actual_late_width
    (t L : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d L) (late : 100≤t) : 47≤L := by
  obtain ⟨s,rfl⟩ : ∃ s,t=100+s := ⟨t-100,by omega⟩
  have can' : Canonical (orbit N100 s) d L := by
    simpa only [LychrelCertificates.orbit_add,orbit196_100] using can
  obtain ⟨e,canE,_representation⟩ :=
    iterPairs_representation N100 d100 q100 47 s canonical100
      (fun _ _ => rfl)
  have width : L=(iterPairs q100 47 s).1 :=
    (canonical_unique can' canE).1
  have seedWidth := iterPairs_width_ge q100 47 s
  omega

end Direct196Overflow.BActualLateWidth
