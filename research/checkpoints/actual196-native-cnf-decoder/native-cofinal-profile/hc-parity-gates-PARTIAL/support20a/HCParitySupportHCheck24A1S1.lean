import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1472Codes : List Nat := [369,370,151,151,132,132,130,130,125,125,371,372,151,151,69,69]
def hcIndexedH1472Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1472Codes[2*i.val+r.val]!
theorem hcIndexedH1472_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1472,by change i.val+1472<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1472,by change i.val+1472<1873; have := i.isLt; omega⟩ r (hcIndexedH1472Code i r) := by decide +kernel
theorem hcParitysupporthCheck24A1S1 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1472,by change i.val+1472<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1472_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1472_check i r).2⟩
#print axioms hcIndexedH1472_check
#print axioms hcParitysupporthCheck24A1S1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
