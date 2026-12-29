import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1640Codes : List Nat := [393,394,87,87,17,17,139,139,104,104,57,57,19,19,17,17]
def hcIndexedH1640Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1640Codes[2*i.val+r.val]!
theorem hcIndexedH1640_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1640,by change i.val+1640<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1640,by change i.val+1640<1873; have := i.isLt; omega⟩ r (hcIndexedH1640Code i r) := by decide +kernel
theorem hcParitysupporthCheck27A1S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1640,by change i.val+1640<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1640_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1640_check i r).2⟩
#print axioms hcIndexedH1640_check
#print axioms hcParitysupporthCheck27A1S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
