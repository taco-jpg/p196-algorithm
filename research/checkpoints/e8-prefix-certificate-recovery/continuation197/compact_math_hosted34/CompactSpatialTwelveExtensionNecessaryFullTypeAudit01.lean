import CompactSpatialTwelveExtensionNecessary
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
set_option autoImplicit false
set_option Elab.async false

example (E : Time → Fin 2) (p : Profile) (x : Column)
    (h : Link p x (fullCenterProfile E)) :
    ∀ j : TwelveBlock,
      (E (atTime j 2)).val=1 ∧ (E (atTime j 4)).val=1 ∧
      (E (atTime j 6)).val=0 ∧ (E (atTime j 10)).val=0 :=
  incoming_bit_projection E p x h

example (E : Time → Fin 2) (p : Profile) (x : Column)
    (h : Link p x (fullCenterProfile E)) :
    x=capColumn (firstWord E) (ninthWord E) ∧
    fullCenterProfile E=centerProfile (firstWord E) (ninthWord E) :=
  incoming_column_and_target E p x h

#print Rec0Rotation.CompactSpatialTwelveExtensionNecessary.incoming_bit_projection
#print Rec0Rotation.CompactSpatialTwelveExtensionNecessary.incoming_column_and_target
#print axioms Rec0Rotation.CompactSpatialTwelveExtensionNecessary.incoming_bit_projection
#print axioms Rec0Rotation.CompactSpatialTwelveExtensionNecessary.incoming_column_and_target
