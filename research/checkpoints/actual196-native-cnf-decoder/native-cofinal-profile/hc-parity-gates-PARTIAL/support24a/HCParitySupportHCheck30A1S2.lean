import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1832Codes : List Nat := [5,5,6,6,19,19,20,20,22,22,21,21,22,22,60,60]
def hcIndexedH1832Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1832Codes[2*i.val+r.val]!
theorem hcIndexedH1832_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1832,by change i.val+1832<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1832,by change i.val+1832<1873; have := i.isLt; omega⟩ r (hcIndexedH1832Code i r) := by decide +kernel
theorem hcParitysupporthCheck30A1S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1832,by change i.val+1832<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1832_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1832_check i r).2⟩
#print axioms hcIndexedH1832_check
#print axioms hcParitysupporthCheck30A1S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
