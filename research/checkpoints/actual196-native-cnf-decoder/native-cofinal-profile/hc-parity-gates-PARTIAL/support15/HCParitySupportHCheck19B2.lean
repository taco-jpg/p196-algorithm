import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1200Codes : List Nat := [21,21,22,22,135,135,0,0,6,6,19,19,23,23,94,94,53,53,22,22,128,128,136,136,137,137,17,17,19,19,23,23]
def hcIndexedH1200Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1200Codes[2*i.val+r.val]!
theorem hcIndexedH1200_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1200,by change i.val+1200<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1200,by change i.val+1200<1873; have := i.isLt; omega⟩ r (hcIndexedH1200Code i r) := by decide +kernel
theorem hcParitysupporthCheck19B2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1200,by change i.val+1200<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1200_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1200_check i r).2⟩
#print axioms hcIndexedH1200_check
#print axioms hcParitysupporthCheck19B2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
