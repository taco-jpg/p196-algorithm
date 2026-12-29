import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1560Codes : List Nat := [17,17,19,19,20,20,21,21,22,22,23,23,61,61,12,12]
def hcIndexedH1560Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1560Codes[2*i.val+r.val]!
theorem hcIndexedH1560_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1560,by change i.val+1560<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1560,by change i.val+1560<1873; have := i.isLt; omega⟩ r (hcIndexedH1560Code i r) := by decide +kernel
theorem hcParitysupporthCheck252S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1560,by change i.val+1560<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1560_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1560_check i r).2⟩
#print axioms hcIndexedH1560_check
#print axioms hcParitysupporthCheck252S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
