import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1264Codes : List Nat := [0,0,22,22,60,60,46,46,42,42,0,0,52,52,53,53,45,45,17,17,19,19,57,57,57,57,20,20,60,60,23,23]
def hcIndexedH1264Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1264Codes[2*i.val+r.val]!
theorem hcIndexedH1264_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1264,by change i.val+1264<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1264,by change i.val+1264<1873; have := i.isLt; omega⟩ r (hcIndexedH1264Code i r) := by decide +kernel
theorem hcParitysupporthCheck20B2 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1264,by change i.val+1264<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1264_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1264_check i r).2⟩
#print axioms hcIndexedH1264_check
#print axioms hcParitysupporthCheck20B2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
