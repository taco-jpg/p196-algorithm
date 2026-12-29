import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1216Codes : List Nat := [96,96,21,21,22,22,126,126,7,7,20,20,19,19,23,23,98,98,46,46,22,22,18,18,20,20,19,19,23,23,100,100]
def hcIndexedH1216Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1216Codes[2*i.val+r.val]!
theorem hcIndexedH1216_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1216,by change i.val+1216<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1216,by change i.val+1216<1873; have := i.isLt; omega⟩ r (hcIndexedH1216Code i r) := by decide +kernel
theorem hcParitysupporthCheck20A1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1216,by change i.val+1216<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1216_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1216_check i r).2⟩
#print axioms hcIndexedH1216_check
#print axioms hcParitysupporthCheck20A1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
