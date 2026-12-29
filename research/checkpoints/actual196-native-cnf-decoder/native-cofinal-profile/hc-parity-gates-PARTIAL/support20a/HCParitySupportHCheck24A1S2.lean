import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1480Codes : List Nat := [74,74,81,81,142,142,142,142,17,17,21,21,22,22,60,60]
def hcIndexedH1480Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1480Codes[2*i.val+r.val]!
theorem hcIndexedH1480_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1480,by change i.val+1480<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1480,by change i.val+1480<1873; have := i.isLt; omega⟩ r (hcIndexedH1480Code i r) := by decide +kernel
theorem hcParitysupporthCheck24A1S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1480,by change i.val+1480<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1480_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1480_check i r).2⟩
#print axioms hcIndexedH1480_check
#print axioms hcParitysupporthCheck24A1S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
