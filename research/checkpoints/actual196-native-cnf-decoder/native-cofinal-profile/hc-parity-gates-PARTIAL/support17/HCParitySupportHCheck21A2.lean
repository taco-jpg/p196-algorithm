import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1296Codes : List Nat := [27,27,29,29,110,110,77,77,148,148,105,105,105,105,27,27,112,112,75,75,84,84,0,0,327,328,329,330,331,332,333,334]
def hcIndexedH1296Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1296Codes[2*i.val+r.val]!
theorem hcIndexedH1296_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1296,by change i.val+1296<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1296,by change i.val+1296<1873; have := i.isLt; omega⟩ r (hcIndexedH1296Code i r) := by decide +kernel
theorem hcParitysupporthCheck21A2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1296,by change i.val+1296<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1296_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1296_check i r).2⟩
#print axioms hcIndexedH1296_check
#print axioms hcParitysupporthCheck21A2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
