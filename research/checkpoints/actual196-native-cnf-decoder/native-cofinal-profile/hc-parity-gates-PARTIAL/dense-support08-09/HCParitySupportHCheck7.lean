import HCParitySupportSelection
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcSupportHCheck7Bool (i : Fin 64) (r : Fin 2) : Bool :=
  decide (HCParityHJointGate ⟨i.val+384,by change i.val+384<1873; have := i.isLt; omega⟩ r)
theorem hcParitysupporthCheck7Bool : (List.finRange 64).all
    (fun i => (List.finRange 2).all (hcSupportHCheck7Bool i))=true := by decide +kernel
theorem hcParitysupporthCheck7 : ∀ (i:Fin 64) (r:Fin 2), HCParityHJointGate ⟨i.val+384,by change i.val+384<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := List.all_eq_true.mp hcParitysupporthCheck7Bool i (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have hr := List.all_eq_true.mp hi r (List.mem_ofFn.mpr ⟨r,rfl⟩)
  exact of_decide_eq_true hr
#print axioms hcParitysupporthCheck7Bool
#print axioms hcParitysupporthCheck7
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
