import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1424Codes : List Nat := [359,360,38,38,46,46,0,0,43,43,39,39,0,0,48,48,17,17,8,8,19,19,19,19,19,19,57,57,9,9,58,58]
def hcIndexedH1424Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1424Codes[2*i.val+r.val]!
theorem hcIndexedH1424_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1424,by change i.val+1424<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1424,by change i.val+1424<1873; have := i.isLt; omega⟩ r (hcIndexedH1424Code i r) := by decide +kernel
theorem hcParitysupporthCheck23A2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1424,by change i.val+1424<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1424_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1424_check i r).2⟩
#print axioms hcIndexedH1424_check
#print axioms hcParitysupporthCheck23A2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
