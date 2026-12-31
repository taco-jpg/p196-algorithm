import CompactSpatialTwelveSecondNecessary
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
set_option autoImplicit false
set_option Elab.async false

example
    (A B : TwelveBlock → Fin 2) (L : Time → Fin 2) (p : Profile) (x : Column)
    (h : Link p x (capProfile A B L)) :
    A=(fun _ => 1) ∧
    ∀ j : TwelveBlock,
      (L (atTime j 0)).val=1 ∧ (L (atTime j 2)).val=1 ∧
      x (atTime j 0)=12 ∧ x (atTime j 1)=6 ∧ x (atTime j 2)=12 ∧
      x (atTime j 11)=6 ∧ (p (atTime j 0)).hi=1 ∧
      (p (atTime j 0)).delay=2+(p (atTime j 0)).lo ∧
      (p (atTime j 11)).lo=0 ∧ (p (atTime j 11)).hi=0 ∧
      (p (atTime j 11)).delay=0 :=
  Rec0Rotation.CompactSpatialTwelveSecondNecessary.second_incoming_forced_data A B L p x h

#print Rec0Rotation.CompactSpatialTwelveSecondNecessary.second_incoming_forced_data
#print axioms Rec0Rotation.CompactSpatialTwelveSecondNecessary.second_incoming_forced_data
