import CompactSpatialTwelveRing
open W20Spatial Rec0Rotation.CompactSpatialTwelveRing
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

example (j : Site4) :
    Link (ringProfile j) (ringColumn j) (ringProfile (nextSite j)) :=
  ring_links j

example :
    ringColumn 0 (0 : Time)=4 ∧ ringColumn 0 (80 : Time)=2 ∧
    ringColumn 0 (160 : Time)=5 ∧
    ringProfile 0 (0 : Time)=⟨1,0,5⟩ ∧
    ringProfile 0 (80 : Time)=⟨0,0,2⟩ ∧
    ringProfile 0 (160 : Time)=⟨1,0,6⟩ :=
  ring_lap_values

example :
    ∀ t : Phase12, ∀ j : Site4,
      ringRow t j = ringRow t (mirrorSite t j) :=
  ring_spatial_reflection

example :
    ∀ j : Site4,
      ringRow 5 j=row4 10 13 16 13 j ∧
      ringRow 9 j=row4 4 10 16 10 j ∧
      ringRow 1 j=row4 8 7 6 7 j :=
  ring_original_epoch_rows

#print axioms Rec0Rotation.CompactSpatialTwelveRing.ring_links
#print axioms Rec0Rotation.CompactSpatialTwelveRing.ring_lap_values
#print axioms Rec0Rotation.CompactSpatialTwelveRing.ring_spatial_reflection
#print axioms Rec0Rotation.CompactSpatialTwelveRing.ring_original_epoch_rows
