import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1464Codes : List Nat := [361,362,363,364,124,124,118,118,365,366,73,73,79,79,367,368]
def hcIndexedH1464Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1464Codes[2*i.val+r.val]!
theorem hcIndexedH1464_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1464,by change i.val+1464<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1464,by change i.val+1464<1873; have := i.isLt; omega⟩ r (hcIndexedH1464Code i r) := by decide +kernel
theorem hcParitysupporthCheck23B2S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1464,by change i.val+1464<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1464_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1464_check i r).2⟩
#print axioms hcIndexedH1464_check
#print axioms hcParitysupporthCheck23B2S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
