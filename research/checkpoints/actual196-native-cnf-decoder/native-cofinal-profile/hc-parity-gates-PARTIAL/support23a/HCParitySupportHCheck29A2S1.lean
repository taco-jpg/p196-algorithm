import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1776Codes : List Nat := [40,40,19,19,23,23,12,12,14,14,49,49,17,17,22,22]
def hcIndexedH1776Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1776Codes[2*i.val+r.val]!
theorem hcIndexedH1776_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1776,by change i.val+1776<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1776,by change i.val+1776<1873; have := i.isLt; omega⟩ r (hcIndexedH1776Code i r) := by decide +kernel
theorem hcParitysupporthCheck29A2S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1776,by change i.val+1776<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1776_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1776_check i r).2⟩
#print axioms hcIndexedH1776_check
#print axioms hcParitysupporthCheck29A2S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
