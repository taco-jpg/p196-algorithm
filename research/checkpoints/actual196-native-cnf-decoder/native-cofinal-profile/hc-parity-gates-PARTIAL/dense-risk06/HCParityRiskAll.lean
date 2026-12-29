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
  let f : Fin HCGraphHCount × Fin 2 → Bool := fun y => decide (HCParityHCompatGate y.1 y.2)
  have h1 : hcRiskHPart1.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck1 y hy))
  have h2 : hcRiskHPart2.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck2 y hy))
  have h3 : hcRiskHPart3.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck3 y hy))
  have h4 : hcRiskHPart4.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck4 y hy))
  have h5 : hcRiskHPart5.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck5 y hy))
  have h6 : hcRiskHPart6.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck6 y hy))
  have h7 : hcRiskHPart7.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck7 y hy))
  have h8 : hcRiskHPart8.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck8 y hy))
  have h9 : hcRiskHPart9.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck9 y hy))
  have h10 : hcRiskHPart10.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck10 y hy))
  have h11 : hcRiskHPart11.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck11 y hy))
  have h12 : hcRiskHPart12.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck12 y hy))
  have h13 : hcRiskHPart13.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck13 y hy))
  have h14 : hcRiskHPart14.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck14 y hy))
  have h15 : hcRiskHPart15.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck15 y hy))
  have h16 : hcRiskHPart16.all f=true := List.all_eq_true.mpr (fun y hy => decide_eq_true (hcParityRiskCheck16 y hy))
  have h : hcRiskHPairs.all f=true := by
    unfold hcRiskHPairs
    simp only [List.all_append,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)
#print axioms hcParityRiskAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
