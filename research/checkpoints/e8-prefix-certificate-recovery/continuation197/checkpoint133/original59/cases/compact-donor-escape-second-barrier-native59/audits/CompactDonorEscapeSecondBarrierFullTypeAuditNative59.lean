import CompactDonorEscapeSecondBarrier
open W20Spatial
open Rec0Rotation.CompactDonorEscapeFourColumns
set_option autoImplicit false

example (p q r : Profile) (x y z : Column)
    (h1 : Link profileTwo x p)
    (h2 : Link p y q)
    (h3 : Link q z r) : False :=
  Rec0Rotation.CompactDonorEscapeSecondBarrier.profile_two_no_three_more p q r x y z h1 h2 h3

#check @Rec0Rotation.CompactDonorEscapeSecondBarrier.profile_two_no_three_more
#print axioms Rec0Rotation.CompactDonorEscapeSecondBarrier.profile_two_no_three_more
