import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1280Codes : List Nat := [23,23,61,61,64,64,90,90,94,94,98,98,102,102,0,0,107,107,30,30,32,32,82,82,0,0,93,93,97,97,101,101]
def hcIndexedH1280Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1280Codes[2*i.val+r.val]!
theorem hcIndexedH1280_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1280,by change i.val+1280<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1280,by change i.val+1280<1873; have := i.isLt; omega⟩ r (hcIndexedH1280Code i r) := by decide +kernel
theorem hcParitysupporthCheck21A1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1280,by change i.val+1280<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1280_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1280_check i r).2⟩
#print axioms hcIndexedH1280_check
#print axioms hcParitysupporthCheck21A1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
