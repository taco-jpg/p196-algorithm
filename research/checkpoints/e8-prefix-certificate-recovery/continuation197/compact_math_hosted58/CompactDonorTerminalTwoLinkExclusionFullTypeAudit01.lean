import CompactDonorTerminalTwoLinkExclusion
namespace Root197DonorTerminalTwoLinkAudit
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactSpatialMeetingCycle
open Rec0Rotation.CompactDonorTerminalTwoLinkExclusion
set_option autoImplicit false
example (u : Fin 20) :
    donorProfile u.val (atTime (witnessBlock u) 0)=(⟨0,1,3⟩ : Port) :=
  donor_witness_port u
example (u : Nat) (hu : u≤19) (E : Time → Fin 2)
    (p : Profile) (x y : Column)
    (hout : Link (donorProfile u) x p)
    (hin : Link p y (fullCenterProfile E)) : False :=
  donor_no_two_terminal_links u hu E p x y hout hin
example (u : Nat) (hu : u≤19) (E : Time → Fin 2)
    (hp : ∀ i : Time, (donorProfile u i).lo≤1) :
    solveMeeting (donorProfile u) (fullCenterProfile E) hp=none :=
  donor_terminal_meeting_none u hu E hp
#print Rec0Rotation.CompactDonorTerminalTwoLinkExclusion.donor_witness_port
#print axioms Rec0Rotation.CompactDonorTerminalTwoLinkExclusion.donor_witness_port
#print Rec0Rotation.CompactDonorTerminalTwoLinkExclusion.donor_no_two_terminal_links
#print axioms Rec0Rotation.CompactDonorTerminalTwoLinkExclusion.donor_no_two_terminal_links
#print Rec0Rotation.CompactDonorTerminalTwoLinkExclusion.donor_terminal_meeting_none
#print axioms Rec0Rotation.CompactDonorTerminalTwoLinkExclusion.donor_terminal_meeting_none
end Root197DonorTerminalTwoLinkAudit
