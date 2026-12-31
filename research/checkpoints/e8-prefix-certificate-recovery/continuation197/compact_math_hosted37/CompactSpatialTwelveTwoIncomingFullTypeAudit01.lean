import CompactSpatialTwelveTwoIncoming
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
set_option autoImplicit false
set_option Elab.async false

example
    (E : Time → Fin 2) (inner outer : Profile) (innerColumn outerColumn : Column)
    (hinner : Link inner innerColumn (fullCenterProfile E))
    (houter : Link outer outerColumn inner) :
    firstWord E=(fun _ => 1) ∧
    ∀ j : TwelveBlock,
      (inner (atTime j 0)).lo=1 ∧ (inner (atTime j 2)).lo=1 ∧
      outerColumn (atTime j 0)=12 ∧ outerColumn (atTime j 1)=6 ∧
      outerColumn (atTime j 2)=12 ∧ outerColumn (atTime j 11)=6 ∧
      (outer (atTime j 0)).hi=1 ∧
      (outer (atTime j 0)).delay=2+(outer (atTime j 0)).lo ∧
      (outer (atTime j 11)).lo=0 ∧ (outer (atTime j 11)).hi=0 ∧
      (outer (atTime j 11)).delay=0 :=
  Rec0Rotation.CompactSpatialTwelveTwoIncoming.two_incoming_forced_data E inner outer innerColumn outerColumn hinner houter

#print Rec0Rotation.CompactSpatialTwelveTwoIncoming.two_incoming_forced_data
#print axioms Rec0Rotation.CompactSpatialTwelveTwoIncoming.two_incoming_forced_data
