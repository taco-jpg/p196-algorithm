import CompactDonorNineteenRingMeeting

open W20Spatial
set_option autoImplicit false

example (r : Profile) (x y : Column)
    (hleft : Link (fun i : Time => Rec0Rotation.donorPort 19 i.val) x r)
    (hright : Link r y
      (Rec0Rotation.CompactSpatialTwelveRing.ringProfile 2)) : False :=
  Rec0Rotation.CompactDonorNineteenRingMeeting.donor_nineteen_ring_two_no_two_links
    r x y hleft hright

#check @Rec0Rotation.CompactDonorNineteenRingMeeting.donor_nineteen_ring_two_no_two_links
#print axioms Rec0Rotation.CompactDonorNineteenRingMeeting.donor_nineteen_ring_two_no_two_links
