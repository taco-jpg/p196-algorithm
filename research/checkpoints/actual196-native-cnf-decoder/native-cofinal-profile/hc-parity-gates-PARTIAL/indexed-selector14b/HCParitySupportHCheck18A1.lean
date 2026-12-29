import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH18A1Codes : List Nat := [0,0,52,52,14,14,52,52,53,53,54,54,55,55,17,17]
def hcIndexedH18A1Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH18A1Codes[2*i.val+r.val]!
theorem hcIndexedH18A1_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1088,by change i.val+1088<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1088,by change i.val+1088<1873; have := i.isLt; omega⟩ r (hcIndexedH18A1Code i r) := by decide +kernel
theorem hcParitysupporthCheck18A1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1088,by change i.val+1088<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH18A1_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH18A1_check i r).2⟩
#print axioms hcIndexedH18A1_check
#print axioms hcParitysupporthCheck18A1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
