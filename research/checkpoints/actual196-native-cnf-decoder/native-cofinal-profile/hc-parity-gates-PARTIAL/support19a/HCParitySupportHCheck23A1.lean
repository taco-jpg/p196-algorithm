import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1408Codes : List Nat := [23,23,102,102,12,12,17,17,20,20,19,19,21,21,22,22,23,23,103,103,355,356,357,358,42,42,22,22,22,22,145,145]
def hcIndexedH1408Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1408Codes[2*i.val+r.val]!
theorem hcIndexedH1408_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1408,by change i.val+1408<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1408,by change i.val+1408<1873; have := i.isLt; omega⟩ r (hcIndexedH1408Code i r) := by decide +kernel
theorem hcParitysupporthCheck23A1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1408,by change i.val+1408<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1408_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1408_check i r).2⟩
#print axioms hcIndexedH1408_check
#print axioms hcParitysupporthCheck23A1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
