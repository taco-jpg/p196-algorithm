import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1632Codes : List Nat := [127,127,122,122,115,115,387,388,389,390,71,71,391,392,86,86]
def hcIndexedH1632Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1632Codes[2*i.val+r.val]!
theorem hcIndexedH1632_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1632,by change i.val+1632<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1632,by change i.val+1632<1873; have := i.isLt; omega⟩ r (hcIndexedH1632Code i r) := by decide +kernel
theorem hcParitysupporthCheck27A1S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1632,by change i.val+1632<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1632_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1632_check i r).2⟩
#print axioms hcIndexedH1632_check
#print axioms hcParitysupporthCheck27A1S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
