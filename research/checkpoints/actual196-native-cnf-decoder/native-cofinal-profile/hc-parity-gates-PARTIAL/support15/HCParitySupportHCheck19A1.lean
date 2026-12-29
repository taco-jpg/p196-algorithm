import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1152Codes : List Nat := [114,114,114,114,130,130,125,125,321,322,151,151,323,324,69,69,74,74,81,81,142,142,325,326,0,0,87,87,0,0,0,0]
def hcIndexedH1152Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1152Codes[2*i.val+r.val]!
theorem hcIndexedH1152_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1152,by change i.val+1152<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1152,by change i.val+1152<1873; have := i.isLt; omega⟩ r (hcIndexedH1152Code i r) := by decide +kernel
theorem hcParitysupporthCheck19A1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1152,by change i.val+1152<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1152_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1152_check i r).2⟩
#print axioms hcIndexedH1152_check
#print axioms hcParitysupporthCheck19A1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
