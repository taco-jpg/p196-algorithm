import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk384 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+384,by change a.val+384<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk384
theorem hcGraphH_check_chunk400 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+400,by change a.val+400<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk400
theorem hcGraphH_check_chunk416 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+416,by change a.val+416<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk416
theorem hcGraphH_range384 (i : Fin HCGraphHCount) (hlo : 384≤i.val) (hhi : i.val<432) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh384 : i.val<400
  · have hh : i.val-384<16 := by omega
    have he : (⟨(i.val-384)+384,by change (i.val-384)+384<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-384+384=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk384 ⟨i.val-384,hh⟩)
  ·
    by_cases hh400 : i.val<416
    · have hh : i.val-400<16 := by omega
      have he : (⟨(i.val-400)+400,by change (i.val-400)+400<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-400+400=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk400 ⟨i.val-400,hh⟩)
    ·
      have hh : i.val-416<16 := by omega
      have he : (⟨(i.val-416)+416,by change (i.val-416)+416<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-416+416=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk416 ⟨i.val-416,hh⟩)
#print axioms hcGraphH_range384
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
