import HCParityQuietFast
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcParityQuiet_fast_tiny_bench : (hcQuietHPart10.take 4).all hcQuietFast=true := by decide +kernel
#print axioms hcParityQuiet_fast_tiny_bench
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
