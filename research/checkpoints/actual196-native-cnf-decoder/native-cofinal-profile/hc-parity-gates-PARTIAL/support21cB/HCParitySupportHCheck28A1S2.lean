import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1704Codes : List Nat := [41,41,60,60,46,46,22,22,12,12,17,17,57,57,19,19]
def hcIndexedH1704Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1704Codes[2*i.val+r.val]!
theorem hcIndexedH1704_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1704,by change i.val+1704<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1704,by change i.val+1704<1873; have := i.isLt; omega⟩ r (hcIndexedH1704Code i r) := by decide +kernel
theorem hcParitysupporthCheck28A1S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1704,by change i.val+1704<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1704_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1704_check i r).2⟩
#print axioms hcIndexedH1704_check
#print axioms hcParitysupporthCheck28A1S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
