import HCParityRiskCheck1
import HCParityRiskCheck2
import HCParityRiskCheck3
import HCParityRiskCheck4
import HCParityRiskCheck5
import HCParityRiskCheck6
import HCParityRiskCheck7
import HCParityRiskCheck8
import HCParityRiskCheck9
import HCParityRiskCheck10
import HCParityRiskCheck11
import HCParityRiskCheck12
import HCParityRiskCheck13
import HCParityRiskCheck14
import HCParityRiskCheck15
import HCParityRiskCheck16
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParityRiskAll : ∀ x∈hcRiskHPairs, HCParityHCompatGate x.1 x.2 := by
  intro x hx
  unfold hcRiskHPairs at hx
  simp only [List.mem_append] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact hcParityRiskCheck1 x h
  · exact hcParityRiskCheck2 x h
  · exact hcParityRiskCheck3 x h
  · exact hcParityRiskCheck4 x h
  · exact hcParityRiskCheck5 x h
  · exact hcParityRiskCheck6 x h
  · exact hcParityRiskCheck7 x h
  · exact hcParityRiskCheck8 x h
  · exact hcParityRiskCheck9 x h
  · exact hcParityRiskCheck10 x h
  · exact hcParityRiskCheck11 x h
  · exact hcParityRiskCheck12 x h
  · exact hcParityRiskCheck13 x h
  · exact hcParityRiskCheck14 x h
  · exact hcParityRiskCheck15 x h
  · exact hcParityRiskCheck16 x h
#print axioms hcParityRiskAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
