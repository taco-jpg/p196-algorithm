import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1136Codes : List Nat := [305,306,307,308,309,310,311,312,313,314,124,124,118,118,146,146,315,316,317,318,73,73,79,79,319,320,138,138,114,114,66,66]
def hcIndexedH1136Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1136Codes[2*i.val+r.val]!
theorem hcIndexedH1136_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1136,by change i.val+1136<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1136,by change i.val+1136<1873; have := i.isLt; omega⟩ r (hcIndexedH1136Code i r) := by decide +kernel
theorem hcParitysupporthCheck18B2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1136,by change i.val+1136<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1136_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1136_check i r).2⟩
#print axioms hcIndexedH1136_check
#print axioms hcParitysupporthCheck18B2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
