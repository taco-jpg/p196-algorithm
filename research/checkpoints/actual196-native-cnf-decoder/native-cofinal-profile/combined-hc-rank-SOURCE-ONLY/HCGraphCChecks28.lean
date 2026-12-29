import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1296 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1296,by change a.val+1296<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1296
theorem hcGraphC_check_chunk1312 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1312,by change a.val+1312<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1312
theorem hcGraphC_check_chunk1328 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1328,by change a.val+1328<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1328
theorem hcGraphC_range1296 (i : Fin HCGraphCCount) (hlo : 1296≤i.val) (hhi : i.val<1344) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1296 : i.val<1312
  · have hh : i.val-1296<16 := by omega
    have he : (⟨(i.val-1296)+1296,by change (i.val-1296)+1296<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1296+1296=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1296 ⟨i.val-1296,hh⟩)
  ·
    by_cases hh1312 : i.val<1328
    · have hh : i.val-1312<16 := by omega
      have he : (⟨(i.val-1312)+1312,by change (i.val-1312)+1312<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1312+1312=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1312 ⟨i.val-1312,hh⟩)
    ·
      have hh : i.val-1328<16 := by omega
      have he : (⟨(i.val-1328)+1328,by change (i.val-1328)+1328<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1328+1328=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1328 ⟨i.val-1328,hh⟩)
#print axioms hcGraphC_range1296
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
