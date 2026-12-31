import CompactSpatialTwelveIncoming
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveIncoming
set_option autoImplicit false
set_option Elab.async false

example (p : Profile) (x : Column) (h : Link p x (ringProfile 0)) :
    x=ringColumn 3 := incoming_column p x h

example (e : Time → Fin 2) :
    Link (incomingProfile e) (ringColumn 3) (ringProfile 0) := incoming_links e

example (p : Profile) (x : Column) :
    Link p x (ringProfile 0) ↔
      x=ringColumn 3 ∧ ∃ e : Time → Fin 2, p=incomingProfile e := incoming_iff p x

#print axioms Rec0Rotation.CompactSpatialTwelveIncoming.incoming_column
#print axioms Rec0Rotation.CompactSpatialTwelveIncoming.incoming_links
#print axioms Rec0Rotation.CompactSpatialTwelveIncoming.incoming_iff
