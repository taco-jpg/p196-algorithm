import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1784Codes : List Nat := [145,145,399,400,52,52,0,0,19,19,58,58,23,23,24,24]
def hcIndexedH1784Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1784Codes[2*i.val+r.val]!
theorem hcIndexedH1784_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1784,by change i.val+1784<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1784,by change i.val+1784<1873; have := i.isLt; omega⟩ r (hcIndexedH1784Code i r) := by decide +kernel
theorem hcParitysupporthCheck29A2S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1784,by change i.val+1784<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1784_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1784_check i r).2⟩
#print axioms hcIndexedH1784_check
#print axioms hcParitysupporthCheck29A2S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
