import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1392Codes : List Nat := [98,98,46,46,22,22,12,12,17,17,20,20,19,19,21,21,23,23,100,100,46,46,12,12,18,18,20,20,19,19,22,22]
def hcIndexedH1392Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1392Codes[2*i.val+r.val]!
theorem hcIndexedH1392_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1392,by change i.val+1392<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1392,by change i.val+1392<1873; have := i.isLt; omega⟩ r (hcIndexedH1392Code i r) := by decide +kernel
theorem hcParitysupporthCheck22B2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1392,by change i.val+1392<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1392_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1392_check i r).2⟩
#print axioms hcIndexedH1392_check
#print axioms hcParitysupporthCheck22B2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
