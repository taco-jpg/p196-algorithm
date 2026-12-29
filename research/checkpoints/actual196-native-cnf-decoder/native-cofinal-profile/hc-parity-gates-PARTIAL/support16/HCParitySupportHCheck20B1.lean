import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1248Codes : List Nat := [11,11,12,12,47,47,48,48,60,60,147,147,24,24,13,13,14,14,20,20,23,23,61,61,2,2,0,0,46,46,14,14]
def hcIndexedH1248Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1248Codes[2*i.val+r.val]!
theorem hcIndexedH1248_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1248,by change i.val+1248<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1248,by change i.val+1248<1873; have := i.isLt; omega⟩ r (hcIndexedH1248Code i r) := by decide +kernel
theorem hcParitysupporthCheck20B1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1248,by change i.val+1248<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1248_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1248_check i r).2⟩
#print axioms hcIndexedH1248_check
#print axioms hcParitysupporthCheck20B1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
