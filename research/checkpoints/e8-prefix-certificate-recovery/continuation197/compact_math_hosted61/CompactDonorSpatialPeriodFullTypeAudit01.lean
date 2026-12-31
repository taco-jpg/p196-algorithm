import CompactDonorSpatialPeriod
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorSpatialPeriod
set_option autoImplicit false
set_option Elab.async false

example (u : Nat) (hu : u≤19) :
    donorProfile (u+20)=donorProfile u :=
  donor_profile_add_twenty u hu

example :
    Link (donorProfile 19) (donorColumn 19) (donorProfile 20) :=
  donor_last_column_link

example (u : Fin 20) :
    Link (donorProfile u.val) (donorColumn u.val)
      (donorProfile ((u.val+1)%20)) :=
  donor_twenty_ring_links u

#check @Rec0Rotation.CompactDonorSpatialPeriod.donor_profile_add_twenty
#print axioms Rec0Rotation.CompactDonorSpatialPeriod.donor_profile_add_twenty
#check @Rec0Rotation.CompactDonorSpatialPeriod.donor_last_column_link
#print axioms Rec0Rotation.CompactDonorSpatialPeriod.donor_last_column_link
#check @Rec0Rotation.CompactDonorSpatialPeriod.donor_twenty_ring_links
#print axioms Rec0Rotation.CompactDonorSpatialPeriod.donor_twenty_ring_links
