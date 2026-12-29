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
  unfold hcQuietHPrefixes at hx
  simp only [List.mem_append] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck1 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck2 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck3 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck4 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck5 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck6 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck7 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck8 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck9 x h)
  · exact hc_quiet_fast_sound x (List.all_eq_true.mp hcParityQuietFastCheck10 x h)
#print axioms hcParityQuietAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
