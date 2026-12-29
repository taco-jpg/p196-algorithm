import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1328Codes : List Nat := [122,122,115,115,67,67,71,71,353,354,86,86,0,0,0,0,60,60,24,24,56,56,58,58,61,61,61,61,87,87,0,0]
def hcIndexedH1328Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1328Codes[2*i.val+r.val]!
theorem hcIndexedH1328_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1328,by change i.val+1328<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1328,by change i.val+1328<1873; have := i.isLt; omega⟩ r (hcIndexedH1328Code i r) := by decide +kernel
theorem hcParitysupporthCheck21B2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1328,by change i.val+1328<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1328_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1328_check i r).2⟩
#print axioms hcIndexedH1328_check
#print axioms hcParitysupporthCheck21B2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
