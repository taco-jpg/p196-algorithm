import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1864Codes : List Nat := [45,45,14,14,14,14,134,134,52,52,14,14,14,14,14,14]
def hcIndexedH1864Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1864Codes[2*i.val+r.val]!
theorem hcIndexedH1864_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1864,by change i.val+1864<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1864,by change i.val+1864<1873; have := i.isLt; omega⟩ r (hcIndexedH1864Code i r) := by decide +kernel
theorem hcParitysupporthCheck30B1S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1864,by change i.val+1864<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1864_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1864_check i r).2⟩
#print axioms hcIndexedH1864_check
#print axioms hcParitysupporthCheck30B1S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
