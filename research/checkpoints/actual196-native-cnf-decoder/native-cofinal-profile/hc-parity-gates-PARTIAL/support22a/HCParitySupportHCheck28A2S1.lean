import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1712Codes : List Nat := [20,20,21,21,61,61,23,23,60,60,46,46,123,123,18,18]
def hcIndexedH1712Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1712Codes[2*i.val+r.val]!
theorem hcIndexedH1712_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1712,by change i.val+1712<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1712,by change i.val+1712<1873; have := i.isLt; omega⟩ r (hcIndexedH1712Code i r) := by decide +kernel
theorem hcParitysupporthCheck28A2S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1712,by change i.val+1712<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1712_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1712_check i r).2⟩
#print axioms hcIndexedH1712_check
#print axioms hcParitysupporthCheck28A2S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
