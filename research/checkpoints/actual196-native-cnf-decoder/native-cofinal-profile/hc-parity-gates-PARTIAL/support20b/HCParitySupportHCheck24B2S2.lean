import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1528Codes : List Nat := [60,60,46,46,22,22,18,18,57,57,19,19,20,20,61,61]
def hcIndexedH1528Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1528Codes[2*i.val+r.val]!
theorem hcIndexedH1528_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1528,by change i.val+1528<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1528,by change i.val+1528<1873; have := i.isLt; omega⟩ r (hcIndexedH1528Code i r) := by decide +kernel
theorem hcParitysupporthCheck24B2S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1528,by change i.val+1528<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1528_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1528_check i r).2⟩
#print axioms hcIndexedH1528_check
#print axioms hcParitysupporthCheck24B2S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
