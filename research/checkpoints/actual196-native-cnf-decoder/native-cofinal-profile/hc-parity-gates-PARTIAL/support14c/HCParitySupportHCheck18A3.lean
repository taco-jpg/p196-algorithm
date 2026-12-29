import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1104Codes : List Nat := [0,0,92,92,96,96,100,100,144,144,147,147,26,26,28,28,109,109,34,34,104,104,0,0,91,91,95,95,99,99,103,103]
def hcIndexedH1104Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1104Codes[2*i.val+r.val]!
theorem hcIndexedH1104_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1104,by change i.val+1104<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1104,by change i.val+1104<1873; have := i.isLt; omega⟩ r (hcIndexedH1104Code i r) := by decide +kernel
theorem hcParitysupporthCheck18A3 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1104,by change i.val+1104<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1104_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1104_check i r).2⟩
#print axioms hcIndexedH1104_check
#print axioms hcParitysupporthCheck18A3
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
