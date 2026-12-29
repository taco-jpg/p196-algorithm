import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1096Codes : List Nat := [19,19,19,19,19,19,58,58,59,59,61,61,23,23,23,23]
def hcIndexedH1096Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1096Codes[2*i.val+r.val]!
theorem hcIndexedH1096_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1096,by change i.val+1096<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1096,by change i.val+1096<1873; have := i.isLt; omega⟩ r (hcIndexedH1096Code i r) := by decide +kernel
theorem hcParitysupporthCheck18A2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1096,by change i.val+1096<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1096_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1096_check i r).2⟩
#print axioms hcIndexedH1096_check
#print axioms hcParitysupporthCheck18A2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
