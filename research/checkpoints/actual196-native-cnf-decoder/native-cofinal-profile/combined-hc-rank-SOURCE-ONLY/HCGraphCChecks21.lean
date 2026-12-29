import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk960 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+960,by change a.val+960<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk960
theorem hcGraphC_check_chunk976 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+976,by change a.val+976<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk976
theorem hcGraphC_check_chunk992 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+992,by change a.val+992<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk992
theorem hcGraphC_range960 (i : Fin HCGraphCCount) (hlo : 960≤i.val) (hhi : i.val<1008) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh960 : i.val<976
  · have hh : i.val-960<16 := by omega
    have he : (⟨(i.val-960)+960,by change (i.val-960)+960<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-960+960=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk960 ⟨i.val-960,hh⟩)
  ·
    by_cases hh976 : i.val<992
    · have hh : i.val-976<16 := by omega
      have he : (⟨(i.val-976)+976,by change (i.val-976)+976<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-976+976=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk976 ⟨i.val-976,hh⟩)
    ·
      have hh : i.val-992<16 := by omega
      have he : (⟨(i.val-992)+992,by change (i.val-992)+992<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-992+992=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk992 ⟨i.val-992,hh⟩)
#print axioms hcGraphC_range960
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
