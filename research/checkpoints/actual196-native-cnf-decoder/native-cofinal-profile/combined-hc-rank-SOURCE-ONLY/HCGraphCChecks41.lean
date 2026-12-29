import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1920 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1920,by change a.val+1920<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1920
theorem hcGraphC_check_chunk1936 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1936,by change a.val+1936<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1936
theorem hcGraphC_check_chunk1952 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1952,by change a.val+1952<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1952
theorem hcGraphC_range1920 (i : Fin HCGraphCCount) (hlo : 1920≤i.val) (hhi : i.val<1968) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1920 : i.val<1936
  · have hh : i.val-1920<16 := by omega
    have he : (⟨(i.val-1920)+1920,by change (i.val-1920)+1920<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1920+1920=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1920 ⟨i.val-1920,hh⟩)
  ·
    by_cases hh1936 : i.val<1952
    · have hh : i.val-1936<16 := by omega
      have he : (⟨(i.val-1936)+1936,by change (i.val-1936)+1936<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1936+1936=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1936 ⟨i.val-1936,hh⟩)
    ·
      have hh : i.val-1952<16 := by omega
      have he : (⟨(i.val-1952)+1952,by change (i.val-1952)+1952<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1952+1952=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1952 ⟨i.val-1952,hh⟩)
#print axioms hcGraphC_range1920
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
