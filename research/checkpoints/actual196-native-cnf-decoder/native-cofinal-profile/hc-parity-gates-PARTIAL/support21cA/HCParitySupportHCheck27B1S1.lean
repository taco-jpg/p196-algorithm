import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1664Codes : List Nat := [135,135,57,57,19,19,61,61,23,23,60,60,46,46,17,17]
def hcIndexedH1664Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1664Codes[2*i.val+r.val]!
theorem hcIndexedH1664_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1664,by change i.val+1664<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1664,by change i.val+1664<1873; have := i.isLt; omega⟩ r (hcIndexedH1664Code i r) := by decide +kernel
theorem hcParitysupporthCheck27B1S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1664,by change i.val+1664<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1664_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1664_check i r).2⟩
#print axioms hcIndexedH1664_check
#print axioms hcParitysupporthCheck27B1S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
