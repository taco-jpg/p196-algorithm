import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1120Codes : List Nat := [0,0,108,108,31,31,33,33,83,83,83,83,117,117,149,149,78,78,140,140,0,0,295,296,297,298,299,300,301,302,303,304]
def hcIndexedH1120Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1120Codes[2*i.val+r.val]!
theorem hcIndexedH1120_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1120,by change i.val+1120<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1120,by change i.val+1120<1873; have := i.isLt; omega⟩ r (hcIndexedH1120Code i r) := by decide +kernel
theorem hcParitysupporthCheck18B1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1120,by change i.val+1120<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1120_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1120_check i r).2⟩
#print axioms hcIndexedH1120_check
#print axioms hcParitysupporthCheck18B1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
