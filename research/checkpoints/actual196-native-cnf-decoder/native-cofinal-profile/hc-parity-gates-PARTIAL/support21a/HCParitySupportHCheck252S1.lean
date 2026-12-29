import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1552Codes : List Nat := [20,20,22,22,61,61,23,23,60,60,11,11,12,12,12,12]
def hcIndexedH1552Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1552Codes[2*i.val+r.val]!
theorem hcIndexedH1552_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1552,by change i.val+1552<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1552,by change i.val+1552<1873; have := i.isLt; omega⟩ r (hcIndexedH1552Code i r) := by decide +kernel
theorem hcParitysupporthCheck252S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1552,by change i.val+1552<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1552_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1552_check i r).2⟩
#print axioms hcIndexedH1552_check
#print axioms hcParitysupporthCheck252S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
