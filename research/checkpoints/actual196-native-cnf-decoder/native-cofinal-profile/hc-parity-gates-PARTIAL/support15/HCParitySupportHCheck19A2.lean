import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1168Codes : List Nat := [0,0,0,0,0,0,17,17,0,0,22,22,139,139,64,64,24,24,0,0,19,19,23,23,88,88,0,0,0,0,17,17]
def hcIndexedH1168Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1168Codes[2*i.val+r.val]!
theorem hcIndexedH1168_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1168,by change i.val+1168<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1168,by change i.val+1168<1873; have := i.isLt; omega⟩ r (hcIndexedH1168Code i r) := by decide +kernel
theorem hcParitysupporthCheck19A2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1168,by change i.val+1168<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1168_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1168_check i r).2⟩
#print axioms hcIndexedH1168_check
#print axioms hcParitysupporthCheck19A2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
