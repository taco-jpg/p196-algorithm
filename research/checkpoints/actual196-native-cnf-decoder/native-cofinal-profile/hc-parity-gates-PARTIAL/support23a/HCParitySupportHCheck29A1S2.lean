import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1768Codes : List Nat := [43,43,45,45,12,12,43,43,44,44,17,17,21,21,22,22]
def hcIndexedH1768Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1768Codes[2*i.val+r.val]!
theorem hcIndexedH1768_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1768,by change i.val+1768<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1768,by change i.val+1768<1873; have := i.isLt; omega⟩ r (hcIndexedH1768Code i r) := by decide +kernel
theorem hcParitysupporthCheck29A1S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1768,by change i.val+1768<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1768_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1768_check i r).2⟩
#print axioms hcIndexedH1768_check
#print axioms hcParitysupporthCheck29A1S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
