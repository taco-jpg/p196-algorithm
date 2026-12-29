import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1344Codes : List Nat := [0,0,0,0,17,17,21,21,22,22,24,24,0,0,19,19,23,23,88,88,0,0,0,0,17,17,22,22,19,19,23,23]
def hcIndexedH1344Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1344Codes[2*i.val+r.val]!
theorem hcIndexedH1344_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1344,by change i.val+1344<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1344,by change i.val+1344<1873; have := i.isLt; omega⟩ r (hcIndexedH1344Code i r) := by decide +kernel
theorem hcParitysupporthCheck22A1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1344,by change i.val+1344<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1344_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1344_check i r).2⟩
#print axioms hcIndexedH1344_check
#print axioms hcParitysupporthCheck22A1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
