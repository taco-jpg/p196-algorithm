import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1760Codes : List Nat := [57,57,9,9,61,61,23,23,3,3,0,0,43,43,45,45]
def hcIndexedH1760Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1760Codes[2*i.val+r.val]!
theorem hcIndexedH1760_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1760,by change i.val+1760<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1760,by change i.val+1760<1873; have := i.isLt; omega⟩ r (hcIndexedH1760Code i r) := by decide +kernel
theorem hcParitysupporthCheck29A1S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1760,by change i.val+1760<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1760_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1760_check i r).2⟩
#print axioms hcIndexedH1760_check
#print axioms hcParitysupporthCheck29A1S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
