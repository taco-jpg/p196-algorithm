import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1536Codes : List Nat := [23,23,60,60,46,46,12,12,17,17,57,57,19,19,20,20]
def hcIndexedH1536Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1536Codes[2*i.val+r.val]!
theorem hcIndexedH1536_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1536,by change i.val+1536<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1536,by change i.val+1536<1873; have := i.isLt; omega⟩ r (hcIndexedH1536Code i r) := by decide +kernel
theorem hcParitysupporthCheck251S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1536,by change i.val+1536<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1536_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1536_check i r).2⟩
#print axioms hcIndexedH1536_check
#print axioms hcParitysupporthCheck251S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
