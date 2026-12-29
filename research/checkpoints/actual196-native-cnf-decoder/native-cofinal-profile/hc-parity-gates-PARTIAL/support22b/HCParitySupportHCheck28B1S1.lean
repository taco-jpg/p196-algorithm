import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1728Codes : List Nat := [12,12,17,17,19,19,20,20,21,21,22,22,61,61,23,23]
def hcIndexedH1728Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1728Codes[2*i.val+r.val]!
theorem hcIndexedH1728_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1728,by change i.val+1728<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1728,by change i.val+1728<1873; have := i.isLt; omega⟩ r (hcIndexedH1728Code i r) := by decide +kernel
theorem hcParitysupporthCheck28B1S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1728,by change i.val+1728<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1728_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1728_check i r).2⟩
#print axioms hcIndexedH1728_check
#print axioms hcParitysupporthCheck28B1S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
