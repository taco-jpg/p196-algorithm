import CompactDonorEscapeFourthBarrier
open W20Spatial
open Rec0Rotation.CompactDonorEscapeFourColumns
set_option autoImplicit false

example :
    profileFour (⟨34,by omega⟩ : Time)=(⟨1,0,7⟩ : Port) ∧
    profileFour (⟨35,by omega⟩ : Time)=(⟨1,0,0⟩ : Port) ∧
    profileFour (⟨36,by omega⟩ : Time)=(⟨0,0,1⟩ : Port) :=
  Rec0Rotation.CompactDonorEscapeFourthBarrier.fourth_barrier_ports

#check @Rec0Rotation.CompactDonorEscapeFourthBarrier.fourth_barrier_ports
#print axioms Rec0Rotation.CompactDonorEscapeFourthBarrier.fourth_barrier_ports

example (p : Profile) (x : Column)
    (h : Link profileFour x p) : False :=
  Rec0Rotation.CompactDonorEscapeFourthBarrier.profile_four_no_next_link p x h

#check @Rec0Rotation.CompactDonorEscapeFourthBarrier.profile_four_no_next_link
#print axioms Rec0Rotation.CompactDonorEscapeFourthBarrier.profile_four_no_next_link
