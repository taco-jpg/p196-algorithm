import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1696Codes : List Nat := [22,22,128,128,7,7,57,57,19,19,20,20,61,61,23,23]
def hcIndexedH1696Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1696Codes[2*i.val+r.val]!
theorem hcIndexedH1696_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1696,by change i.val+1696<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1696,by change i.val+1696<1873; have := i.isLt; omega⟩ r (hcIndexedH1696Code i r) := by decide +kernel
theorem hcParitysupporthCheck28A1S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1696,by change i.val+1696<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1696_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1696_check i r).2⟩
#print axioms hcIndexedH1696_check
#print axioms hcParitysupporthCheck28A1S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
