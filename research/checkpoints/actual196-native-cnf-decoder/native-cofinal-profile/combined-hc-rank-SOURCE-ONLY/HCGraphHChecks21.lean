import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk960 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+960,by change a.val+960<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk960
theorem hcGraphH_check_chunk976 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+976,by change a.val+976<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk976
theorem hcGraphH_check_chunk992 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+992,by change a.val+992<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk992
theorem hcGraphH_range960 (i : Fin HCGraphHCount) (hlo : 960≤i.val) (hhi : i.val<1008) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh960 : i.val<976
  · have hh : i.val-960<16 := by omega
    have he : (⟨(i.val-960)+960,by change (i.val-960)+960<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-960+960=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk960 ⟨i.val-960,hh⟩)
  ·
    by_cases hh976 : i.val<992
    · have hh : i.val-976<16 := by omega
      have he : (⟨(i.val-976)+976,by change (i.val-976)+976<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-976+976=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk976 ⟨i.val-976,hh⟩)
    ·
      have hh : i.val-992<16 := by omega
      have he : (⟨(i.val-992)+992,by change (i.val-992)+992<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-992+992=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk992 ⟨i.val-992,hh⟩)
#print axioms hcGraphH_range960
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
