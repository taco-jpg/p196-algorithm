import P196.NeutralNineCap.EightBulkCanonicalMovingStencil
import P196.NeutralNineCap.EightBulkD13CoordinateTransport

/-!
SOURCE ONLY, UNCOMPILED.

The existing canonical anchor needs at most two actual crops during
its ten displayed rows. This sharpens the accepted width-seven interior
margin to every width and the optional width-fifteen strict-cap margin
to width eight, while preserving every actual coefficient/carry law.

The CoordinateTransport dependency remains pending native acceptance
at authoring. No new accepted input map or proof result is assumed.
No graph/table census, cap realization, width exclusion, Fields.Laws,
First228 witness or original196 Entry is asserted.
-/
namespace NeutralNineCap.EightBulkCanonicalSharpMargins

open N76LiteralBridge N76UniformCapGluing
open N76AssemblyMod11 (displacement)
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkCanonicalMovingStencil

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSharpFullRowLength" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCanonicalMovingStencil
    `NeutralNineCap.EightBulkCanonicalMovingStencil.fullRow_length))

private theorem cumulative_crop_add (t i : Nat) :
    cumulativeCrop t i+displacement t=displacement (t+i) := by
  induction i with
  | zero =>
      change 0+displacement t=displacement (t+0)
      omega
  | succ i ih =>
      change cumulativeCrop t i+(rightFrameAt (t+i)).targetLeft.length+
        displacement t=displacement (t+(i+1))
      rw [EightBulkD13CoordinateTransport.right_crop_displacement]
      have hm : displacement (t+i)≤displacement (t+i+1) := by
        unfold displacement
        omega
      omega

/-- The actual accumulated crop telescopes to the original displacement.
The already supplied single-step identity is reused without rechecking
its fixture table. -/
theorem cumulative_crop_eq_displacement (t i : Nat) :
    cumulativeCrop t i=displacement (t+i)-displacement t := by
  have h := cumulative_crop_add t i
  omega

/-- At most two cells are cropped over any nine actual transitions.
This follows symbolically from displacement(u)=u*10/76. -/
theorem cumulative_crop_le_two (t i : Nat) (hi : i≤9) :
    cumulativeCrop t i≤2 := by
  have h := cumulative_crop_add t i
  unfold displacement at h
  omega

private theorem rightAnchor_margin_sharp (R : Nat → List Nat) (t i : Nat)
    (hi : i≤9) :
    5≤rightAnchor R t i ∧ rightAnchor R t i<8+(R 0).length := by
  have hc := cumulative_crop_le_two t i hi
  unfold rightAnchor
  omega

private theorem rightAnchor_crop_sharp (R : Nat → List Nat) (t i : Nat)
    (hi : i≤8) :
    rightAnchor R t (i+1)+(rightFrameAt (t+i)).targetLeft.length=
      rightAnchor R t i := by
  have hc := cumulative_crop_le_two t (i+1) (by omega)
  change cumulativeCrop t i+(rightFrameAt (t+i)).targetLeft.length≤2 at hc
  change 8+(R 0).length-1-
      (cumulativeCrop t i+(rightFrameAt (t+i)).targetLeft.length)+
      (rightFrameAt (t+i)).targetLeft.length=
    8+(R 0).length-1-cumulativeCrop t i
  omega

/-- All original ten-row actual scan laws, using the SAME canonical anchor,
now hold with no width-seven premise. Width eight suffices to keep every
displayed depth zero through five inside the actual cap.

The theorem strengthens only the supplied geometric margins; it neither
creates a complete return nor excludes any possible cap width. -/
theorem returning_canonical_stencil_all_widths (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t : Nat) (heven : t%2=0) :
    (∀ i, i≤9 →
      5≤rightAnchor R t i ∧ rightAnchor R t i<(fullRow k R (t+i)).length) ∧
    (∀ i, i≤8 →
      rightAnchor R t (i+1)+(rightFrameAt (t+i)).targetLeft.length=
        rightAnchor R t i) ∧
    (8≤(R 0).length → ∀ i, i≤9 → ∀ d, d≤5 →
      8≤rightAnchor R t i-d) ∧
    (∀ i, i≤8 → ∀ d,
      column k R t (rightAnchor R t) i d≤18 ∧
      lowColumn k R t (rightAnchor R t) i d≤1 ∧
      highColumn k R t (rightAnchor R t) i d≤1) ∧
    (∀ i, i≤8 → ∀ d, 1≤d → d≤3 →
      lowColumn k R t (rightAnchor R t) i d=
        (column k R t (rightAnchor R t) i (d+1)+
          lowColumn k R t (rightAnchor R t) i (d+1))/10) ∧
    (∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
      highColumn k R t (rightAnchor R t) i d=
        (column k R t (rightAnchor R t) i d+
          highColumn k R t (rightAnchor R t) i (d-1))/10) ∧
    (∀ i, i≤8 → i%2=0 → ∀ d, 1≤d → d≤4 →
      column k R t (rightAnchor R t) (i+1) d=
        (column k R t (rightAnchor R t) i d+
          lowColumn k R t (rightAnchor R t) i d)%10+
        (column k R t (rightAnchor R t) i (d+1)+
          highColumn k R t (rightAnchor R t) i d)%10) ∧
    (∀ i, i≤7 → i%2=1 → ∀ d, 1≤d → d≤4 →
      column k R t (rightAnchor R t) (i+1) d=
        (column k R t (rightAnchor R t) i d+
          lowColumn k R t (rightAnchor R t) i d)%10+
        (column k R t (rightAnchor R t) i d+
          highColumn k R t (rightAnchor R t) i (d-1))%10) := by
  have hm : ∀ i, i≤9 →
      5≤rightAnchor R t i ∧ rightAnchor R t i<(fullRow k R (t+i)).length := by
    intro i hi
    rw [existingSharpFullRowLength k R hk h (t+i)]
    exact rightAnchor_margin_sharp R t i hi
  have hc : ∀ i, i≤8 →
      rightAnchor R t (i+1)+(rightFrameAt (t+i)).targetLeft.length=
        rightAnchor R t i := by
    intro i hi
    exact rightAnchor_crop_sharp R t i hi
  have hs : 8≤(R 0).length → ∀ i, i≤9 → ∀ d, d≤5 →
      8≤rightAnchor R t i-d := by
    intro hw8 i hi d hd
    have hb := cumulative_crop_le_two t i hi
    unfold rightAnchor
    omega
  exact ⟨hm,hc,hs,
    returning_local_stencil k R hk h t heven (rightAnchor R t) hm hc⟩

#print axioms cumulative_crop_eq_displacement
#print axioms cumulative_crop_le_two
#print axioms returning_canonical_stencil_all_widths

end NeutralNineCap.EightBulkCanonicalSharpMargins
