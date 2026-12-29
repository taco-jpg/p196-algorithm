import HCParityQuietFast
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcParityQuietFastCheck10 : hcQuietHPart10.all hcQuietFast=true := by decide +kernel
#print axioms hcParityQuietFastCheck10
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
