import P196.Boundaries.UniformCaps.UniformZeroCap.Main
import P196.Boundaries.UniformCaps.UniformCapConverse.Equivalence

namespace N76UniformZeroCap
open N76UniformCapGluing N76UniformCapConverse
set_option Elab.async false

/-- The exclusion applies directly to the original First228 condition on
every aligned uniform-zero seam, for every interior length at least four. -/
theorem no_zero_first228 (P R : Nat → List Nat) (n : Nat) (hcut : CutAligned P) :
    ¬ N228Construction.First228 (seam P R (fun _ => 0) n) := by
  intro h
  apply no_zero_caps P R
  exact first228_splits_caps P R (fun _ => 0) (fun _ => 0) (fun _ => 0) n hcut
    (by intros; change 0≤18; decide)
    (by intro t ht b hb; change (0+b)/10=0; omega)
    (by intros; rfl)
    (by intros; rfl) h

#print axioms no_zero_first228
end N76UniformZeroCap
