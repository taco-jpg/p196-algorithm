import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1808Codes : List Nat := [146,146,38,38,0,0,19,19,9,9,10,10,22,22,0,0]
def hcIndexedH1808Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1808Codes[2*i.val+r.val]!
theorem hcIndexedH1808_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1808,by change i.val+1808<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1808,by change i.val+1808<1873; have := i.isLt; omega⟩ r (hcIndexedH1808Code i r) := by decide +kernel
theorem hcParitysupporthCheck29B2S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1808,by change i.val+1808<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1808_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1808_check i r).2⟩
#print axioms hcIndexedH1808_check
#print axioms hcParitysupporthCheck29B2S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
