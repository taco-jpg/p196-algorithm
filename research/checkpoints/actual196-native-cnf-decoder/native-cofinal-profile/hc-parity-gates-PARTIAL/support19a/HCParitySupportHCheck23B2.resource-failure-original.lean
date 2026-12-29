import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1456Codes : List Nat := [34,34,104,104,104,104,149,149,149,149,140,140,140,140,146,146,361,362,363,364,124,124,118,118,365,366,73,73,79,79,367,368]
def hcIndexedH1456Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1456Codes[2*i.val+r.val]!
theorem hcIndexedH1456_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1456,by change i.val+1456<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1456,by change i.val+1456<1873; have := i.isLt; omega⟩ r (hcIndexedH1456Code i r) := by decide +kernel
theorem hcParitysupporthCheck23B2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1456,by change i.val+1456<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1456_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1456_check i r).2⟩
#print axioms hcIndexedH1456_check
#print axioms hcParitysupporthCheck23B2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
