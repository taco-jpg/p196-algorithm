import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1752Codes : List Nat := [0,0,55,55,10,10,60,60,103,103,395,396,397,398,0,0]
def hcIndexedH1752Code (i : Fin 8) (r : Fin 2) : Nat := hcIndexedH1752Codes[2*i.val+r.val]!
theorem hcIndexedH1752_check : ∀ (i : Fin 8) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1752,by change i.val+1752<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1752,by change i.val+1752<1873; have := i.isLt; omega⟩ r (hcIndexedH1752Code i r) := by decide +kernel
theorem hcParitysupporthCheck28B2S2 : ∀ (i : Fin 8) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1752,by change i.val+1752<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1752_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1752_check i r).2⟩
#print axioms hcIndexedH1752_check
#print axioms hcParitysupporthCheck28B2S2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
