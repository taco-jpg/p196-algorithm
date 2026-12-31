import CompactSpatialTwelveSecondSourceInverse
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactSpatialTwelveSecondExtension
open Rec0Rotation.CompactSpatialTwelveSecondSourceInverse
set_option autoImplicit false
set_option Elab.async false

example (B C D E F : TwelveBlock → Fin 2)
    (p : Profile) (x : Column) :
    Link p x (innerProfile B C D E F) ↔
    (∀ j, (B j).val≤(D j).val) ∧
    (∀ j, (E j).val≤(B j).val) ∧
    ∃ M : Time → Fin 2,
      p=outerProfile B C D E F M ∧ x=outerColumn B C D E F ∧
      (∀ i, (M i).val=(p i).lo) ∧
      (∀ i, (phase i).val=2 →
        (M i).val≤4*(C (block i)).val+2*(D (block i)).val-(B (block i)).val) ∧
      (∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val) :=
  Rec0Rotation.CompactSpatialTwelveSecondSourceInverse.incoming_second_iff B C D E F p x

example
    (A B : TwelveBlock → Fin 2) (L : Time → Fin 2) (p : Profile) (x : Column) :
    Link p x (capProfile A B L) ↔
    A=(fun _ => 1) ∧
    (∀ j, (L (atTime j 0)).val=1 ∧ (L (atTime j 2)).val=1) ∧
    (∀ j, (B j).val≤(lowWord L 6 j).val) ∧
    (∀ j, (lowWord L 8 j).val≤(B j).val) ∧
    ∃ M : Time → Fin 2,
      p=outerProfile B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) M ∧
      x=outerColumn B (lowWord L 4) (lowWord L 6) (lowWord L 8) (lowWord L 10) ∧
      (∀ i, (M i).val=(p i).lo) ∧
      (∀ i, (phase i).val=2 →
        (M i).val≤4*(lowWord L 4 (block i)).val+
          2*(lowWord L 6 (block i)).val-(B (block i)).val) ∧
      (∀ i, (phase i).val=6 → (B (block i)).val≤(M i).val) :=
  Rec0Rotation.CompactSpatialTwelveSecondSourceInverse.incoming_cap_second_iff A B L p x

#print Rec0Rotation.CompactSpatialTwelveSecondSourceInverse.incoming_second_iff
#print axioms Rec0Rotation.CompactSpatialTwelveSecondSourceInverse.incoming_second_iff
#print Rec0Rotation.CompactSpatialTwelveSecondSourceInverse.incoming_cap_second_iff
#print axioms Rec0Rotation.CompactSpatialTwelveSecondSourceInverse.incoming_cap_second_iff
