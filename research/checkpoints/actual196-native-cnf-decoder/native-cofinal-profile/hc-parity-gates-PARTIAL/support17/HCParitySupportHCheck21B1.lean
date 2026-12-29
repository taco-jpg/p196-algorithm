import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1312Codes : List Nat := [335,336,337,338,339,340,341,342,106,106,106,106,343,344,345,346,121,121,113,113,347,348,349,350,76,76,85,85,351,352,127,127]
def hcIndexedH1312Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1312Codes[2*i.val+r.val]!
theorem hcIndexedH1312_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1312,by change i.val+1312<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1312,by change i.val+1312<1873; have := i.isLt; omega⟩ r (hcIndexedH1312Code i r) := by decide +kernel
theorem hcParitysupporthCheck21B1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1312,by change i.val+1312<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1312_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1312_check i r).2⟩
#print axioms hcIndexedH1312_check
#print axioms hcParitysupporthCheck21B1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
