import CompactSpatialTwelveSourceInverse
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactSpatialTwelveSourceInverse
set_option autoImplicit false
set_option Elab.async false

example (E : Time → Fin 2) (p : Profile) (x : Column) :
    Link p x (fullCenterProfile E) ↔
    ∃ L : Time → Fin 2,
      p=capProfile (firstWord E) (ninthWord E) L ∧
      x=capColumn (firstWord E) (ninthWord E) ∧
      fullCenterProfile E=centerProfile (firstWord E) (ninthWord E) ∧
      (∀ i, (L i).val=(p i).lo) ∧
      (∀ i, (phase i).val=6 → (ninthWord E (block i)).val≤(L i).val) ∧
      (∀ i, (phase i).val=10 →
        (L i).val≤(firstWord E (nextBlock (block i))).val) :=
  incoming_cap_iff E p x

#print Rec0Rotation.CompactSpatialTwelveSourceInverse.incoming_cap_iff
#print axioms Rec0Rotation.CompactSpatialTwelveSourceInverse.incoming_cap_iff
