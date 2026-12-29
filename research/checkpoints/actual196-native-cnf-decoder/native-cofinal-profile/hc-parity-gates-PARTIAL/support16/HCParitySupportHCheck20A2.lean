import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1232Codes : List Nat := [46,46,152,152,12,12,17,17,20,20,19,19,21,21,22,22,23,23,102,102,12,12,18,18,20,20,19,19,22,22,23,23]
def hcIndexedH1232Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1232Codes[2*i.val+r.val]!
theorem hcIndexedH1232_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1232,by change i.val+1232<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1232,by change i.val+1232<1873; have := i.isLt; omega⟩ r (hcIndexedH1232Code i r) := by decide +kernel
theorem hcParitysupporthCheck20A2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1232,by change i.val+1232<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1232_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1232_check i r).2⟩
#print axioms hcIndexedH1232_check
#print axioms hcParitysupporthCheck20A2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
