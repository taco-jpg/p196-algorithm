import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1496Codes : List Nat := [22,22,57,57,19,19,61,61,23,23,60,60,17,17,21,21]
def hcIndexedH1496Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1496Codes[2*i.val+r.val]!
theorem hcIndexedH1496_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1496,by change i.val+1496<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1496,by change i.val+1496<1873; have := i.isLt; omega⟩ r (hcIndexedH1496Code i r) := by decide +kernel
theorem hcParitysupporthCheck24A2S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1496,by change i.val+1496<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1496_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1496_check i r).2⟩
#print axioms hcIndexedH1496_check
#print axioms hcParitysupporthCheck24A2S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
