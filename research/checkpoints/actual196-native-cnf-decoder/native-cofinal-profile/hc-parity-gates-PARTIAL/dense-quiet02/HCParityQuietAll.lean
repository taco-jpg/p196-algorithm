import HCParityQuietFastCheck1
import HCParityQuietFastCheck2
import HCParityQuietFastCheck3
import HCParityQuietFastCheck4
import HCParityQuietFastCheck5
import HCParityQuietFastCheck6
import HCParityQuietFastCheck7
import HCParityQuietFastCheck8
import HCParityQuietFastCheck9
import HCParityQuietFastCheck10
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParityQuietAll : ∀ x∈hcQuietHPrefixes, QuietH x := by
  intro x hx
  have h : hcQuietHPrefixes.all hcQuietFast=true := by
    unfold hcQuietHPrefixes
    simp only [List.all_append,hcParityQuietFastCheck1,hcParityQuietFastCheck2,hcParityQuietFastCheck3,hcParityQuietFastCheck4,hcParityQuietFastCheck5,hcParityQuietFastCheck6,hcParityQuietFastCheck7,hcParityQuietFastCheck8,hcParityQuietFastCheck9,hcParityQuietFastCheck10,Bool.true_and]
  exact hc_quiet_fast_sound x (List.all_eq_true.mp h x hx)
#print axioms hcParityQuietAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
