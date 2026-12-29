import HCParitySupportHCheck10A
import HCParitySupportHCheck10B
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthCheck10 : ∀ (i : Fin 64) (r : Fin 2), HCParityHJointGate ⟨i.val+576,by change i.val+576<1873; have := i.isLt; omega⟩ r := by
  intro i r
  have hi := i.isLt
  by_cases h : i.val<32
  · exact hcParitysupporthCheck10A ⟨i.val,h⟩ r
  · have ht := hcParitysupporthCheck10B ⟨i.val-32,by omega⟩ r
    have he : (⟨i.val-32+608,by change i.val-32+608<1873; omega⟩ : Fin HCGraphHCount)=⟨i.val+576,by change i.val+576<1873; omega⟩ := Fin.ext (by dsimp; omega)
    rwa [he] at ht
#print axioms hcParitysupporthCheck10
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
