import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1544Codes : List Nat := [21,21,22,22,61,61,23,23,60,60,12,12,18,18,19,19]
def hcIndexedH1544Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1544Codes[2*i.val+r.val]!
theorem hcIndexedH1544_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1544,by change i.val+1544<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1544,by change i.val+1544<1873; have := i.isLt; omega⟩ r (hcIndexedH1544Code i r) := by decide +kernel
theorem hcParitysupporthCheck251S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1544,by change i.val+1544<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1544_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1544_check i r).2⟩
#print axioms hcIndexedH1544_check
#print axioms hcParitysupporthCheck251S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
