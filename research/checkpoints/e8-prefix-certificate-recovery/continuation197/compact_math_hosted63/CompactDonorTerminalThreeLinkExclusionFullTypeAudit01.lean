import CompactDonorTerminalThreeLinkExclusion
namespace Root197DonorTerminalThreeLinkAudit
open W20Spatial
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactDonorTerminalThreeLinkExclusion
set_option autoImplicit false
example (u : Fin 20) :
    donorProfile u.val (atTime (highWitnessBlock u) 11)=(⟨0,1,0⟩ : Port) :=
  donor_high_witness_port u
example (u : Nat) (hu : u≤19) (E : Time → Fin 2)
    (p q : Profile) (x y z : Column)
    (h1 : Link (donorProfile u) x p)
    (h2 : Link p y q)
    (h3 : Link q z (fullCenterProfile E)) : False :=
  donor_no_three_terminal_links u hu E p q x y z h1 h2 h3
#print Rec0Rotation.CompactDonorTerminalThreeLinkExclusion.donor_high_witness_port
#print axioms Rec0Rotation.CompactDonorTerminalThreeLinkExclusion.donor_high_witness_port
#print Rec0Rotation.CompactDonorTerminalThreeLinkExclusion.donor_no_three_terminal_links
#print axioms Rec0Rotation.CompactDonorTerminalThreeLinkExclusion.donor_no_three_terminal_links
end Root197DonorTerminalThreeLinkAudit
