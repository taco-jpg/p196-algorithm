import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1680Codes : List Nat := [46,46,53,53,55,55,21,21,22,22,131,131,12,12,136,136]
def hcIndexedH1680Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1680Codes[2*i.val+r.val]!
theorem hcIndexedH1680_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1680,by change i.val+1680<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1680,by change i.val+1680<1873; have := i.isLt; omega⟩ r (hcIndexedH1680Code i r) := by decide +kernel
theorem hcParitysupporthCheck27B2S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1680,by change i.val+1680<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1680_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1680_check i r).2⟩
#print axioms hcIndexedH1680_check
#print axioms hcParitysupporthCheck27B2S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
