import P196.Direct196Overflow.ForwardPrefix

/-!
The accepted exact time100 anchor has47 digits. Transport its already
verified width monotonicity to any selected canonical row of196.
No finite orbit is recomputed. This source remains pending its own gate.
-/
namespace Direct196Overflow.AZeroLateWidth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open NormalizationBridge CarryHistory SevenColumnProjection
open Agent124.Forward

set_option autoImplicit false
set_option Elab.async false

/-- Every actual canonical row after the accepted time100 anchor has
at least47 digits. The supplied representation is kept unchanged. -/
theorem late_canonical_width (t L : Nat) (d : Nat → Nat)
    (ht : 100 ≤ t) (hcan : Canonical (orbit 196 t) d L) :
    47 ≤ L := by
  obtain ⟨s,rfl⟩ : ∃ s, t = 100+s := ⟨t-100,by omega⟩
  have hcan' : Canonical (orbit N100 s) d L := by
    simpa only [LychrelCertificates.orbit_add,orbit196_100] using hcan
  obtain ⟨e,he,_⟩ :=
    iterPairs_representation N100 d100 q100 47 s canonical100
      (fun _ _ => rfl)
  have hwidth :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hcan' he).1
  have hge := iterPairs_width_ge q100 47 s
  omega

/-- The SAME R row in a late ten-predecessor history has at least23
physical folded columns. In particular every boundary below23 must
admit another genuine transition before the physical centre. -/
theorem earlier_root_folded_width (t L : Nat) (r : Nat → Nat)
    (ht : 110 ≤ t)
    (hr : Canonical (orbit 196 (t-10)) r (L-4)) :
    23 ≤ (L-4)/2 := by
  have hwidth := late_canonical_width (t-10) (L-4) r (by omega) hr
  omega

#print axioms late_canonical_width
#print axioms earlier_root_folded_width

end Direct196Overflow.AZeroLateWidth
