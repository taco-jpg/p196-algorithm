import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1800Codes : List Nat := [43,43,40,40,43,43,45,45,44,44,102,102,103,103,401,402]
def hcIndexedH1800Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1800Codes[2*i.val+r.val]!
theorem hcIndexedH1800_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1800,by change i.val+1800<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1800,by change i.val+1800<1873; have := i.isLt; omega⟩ r (hcIndexedH1800Code i r) := by decide +kernel
theorem hcParitysupporthCheck29B1S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1800,by change i.val+1800<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1800_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1800_check i r).2⟩
#print axioms hcIndexedH1800_check
#print axioms hcParitysupporthCheck29B1S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
