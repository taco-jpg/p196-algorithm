import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1512Codes : List Nat := [22,22,17,17,57,57,19,19,61,61,23,23,60,60,21,21]
def hcIndexedH1512Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1512Codes[2*i.val+r.val]!
theorem hcIndexedH1512_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1512,by change i.val+1512<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1512,by change i.val+1512<1873; have := i.isLt; omega⟩ r (hcIndexedH1512Code i r) := by decide +kernel
theorem hcParitysupporthCheck24B1S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1512,by change i.val+1512<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1512_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1512_check i r).2⟩
#print axioms hcIndexedH1512_check
#print axioms hcParitysupporthCheck24B1S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
