import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1376Codes : List Nat := [94,94,21,21,22,22,12,12,17,17,19,19,23,23,96,96,46,46,22,22,18,18,0,0,20,20,19,19,23,23,41,41]
def hcIndexedH1376Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1376Codes[2*i.val+r.val]!
theorem hcIndexedH1376_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1376,by change i.val+1376<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1376,by change i.val+1376<1873; have := i.isLt; omega⟩ r (hcIndexedH1376Code i r) := by decide +kernel
theorem hcParitysupporthCheck22B1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1376,by change i.val+1376<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1376_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1376_check i r).2⟩
#print axioms hcIndexedH1376_check
#print axioms hcParitysupporthCheck22B1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
