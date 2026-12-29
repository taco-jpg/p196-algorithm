import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1840Codes : List Nat := [61,61,23,23,3,3,6,6,43,43,45,45,41,41,43,43]
def hcIndexedH1840Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1840Codes[2*i.val+r.val]!
theorem hcIndexedH1840_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1840,by change i.val+1840<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1840,by change i.val+1840<1873; have := i.isLt; omega⟩ r (hcIndexedH1840Code i r) := by decide +kernel
theorem hcParitysupporthCheck30A2S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1840,by change i.val+1840<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1840_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1840_check i r).2⟩
#print axioms hcIndexedH1840_check
#print axioms hcParitysupporthCheck30A2S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
