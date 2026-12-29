import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1856Codes : List Nat := [0,0,14,14,61,61,134,134,45,45,0,0,14,14,14,14]
def hcIndexedH1856Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1856Codes[2*i.val+r.val]!
theorem hcIndexedH1856_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1856,by change i.val+1856<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1856,by change i.val+1856<1873; have := i.isLt; omega⟩ r (hcIndexedH1856Code i r) := by decide +kernel
theorem hcParitysupporthCheck30B1S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1856,by change i.val+1856<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1856_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1856_check i r).2⟩
#print axioms hcIndexedH1856_check
#print axioms hcParitysupporthCheck30B1S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
