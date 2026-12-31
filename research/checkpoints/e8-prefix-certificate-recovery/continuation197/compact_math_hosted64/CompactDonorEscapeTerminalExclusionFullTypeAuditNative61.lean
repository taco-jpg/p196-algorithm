import CompactDonorEscapeTerminalExclusion
namespace Root197DonorEscapeTerminalAudit
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveExtensionNecessary
open Rec0Rotation.CompactDonorEscapeFourColumns (profileTwo)
open Rec0Rotation.CompactDonorEscapeTerminalExclusion
set_option autoImplicit false
example (n : Nat) (P : Nat → Profile) (X : Nat → Column)
    (E : Time → Fin 2)
    (hstart : P 0=profileTwo)
    (hend : P n=fullCenterProfile E)
    (hchain : ∀ k : Nat, k<n → Link (P k) (X k) (P (k+1))) : False :=
  profile_two_no_finite_terminal_path n P X E hstart hend hchain
#print Rec0Rotation.CompactDonorEscapeTerminalExclusion.profile_two_no_finite_terminal_path
#print axioms Rec0Rotation.CompactDonorEscapeTerminalExclusion.profile_two_no_finite_terminal_path
end Root197DonorEscapeTerminalAudit
