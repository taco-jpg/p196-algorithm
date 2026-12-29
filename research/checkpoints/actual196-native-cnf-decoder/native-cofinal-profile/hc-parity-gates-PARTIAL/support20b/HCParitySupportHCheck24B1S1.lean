import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1504Codes : List Nat := [22,22,135,135,6,6,57,57,19,19,61,61,23,23,60,60]
def hcIndexedH1504Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1504Codes[2*i.val+r.val]!
theorem hcIndexedH1504_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1504,by change i.val+1504<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1504,by change i.val+1504<1873; have := i.isLt; omega⟩ r (hcIndexedH1504Code i r) := by decide +kernel
theorem hcParitysupporthCheck24B1S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1504,by change i.val+1504<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1504_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1504_check i r).2⟩
#print axioms hcIndexedH1504_check
#print axioms hcParitysupporthCheck24B1S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
