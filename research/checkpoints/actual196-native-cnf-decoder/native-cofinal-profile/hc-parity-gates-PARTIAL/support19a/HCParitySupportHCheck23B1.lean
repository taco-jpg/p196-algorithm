import HCParitySupportIndexedSelector
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
def hcIndexedH1440Codes : List Nat := [10,10,22,22,60,60,23,23,23,23,23,23,61,61,147,147,88,88,92,92,96,96,100,100,147,147,26,26,28,28,109,109]
def hcIndexedH1440Code (i : Fin 16) (r : Fin 2) : Nat := hcIndexedH1440Codes[2*i.val+r.val]!
theorem hcIndexedH1440_check : ∀ (i : Fin 16) (r : Fin 2),
    HCParitySupportHGate ⟨i.val+1440,by change i.val+1440<1873; have := i.isLt; omega⟩ r ∧
    HCParityHIndexedSelectGate ⟨i.val+1440,by change i.val+1440<1873; have := i.isLt; omega⟩ r (hcIndexedH1440Code i r) := by decide +kernel
theorem hcParitysupporthCheck23B1 : ∀ (i : Fin 16) (r : Fin 2),
    HCParityHJointGate ⟨i.val+1440,by change i.val+1440<1873; have := i.isLt; omega⟩ r := by
  intro i r
  exact ⟨(hcIndexedH1440_check i r).1,hc_H_indexed_select_sound _ _ _ (hcIndexedH1440_check i r).2⟩
#print axioms hcIndexedH1440_check
#print axioms hcParitysupporthCheck23B1
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
