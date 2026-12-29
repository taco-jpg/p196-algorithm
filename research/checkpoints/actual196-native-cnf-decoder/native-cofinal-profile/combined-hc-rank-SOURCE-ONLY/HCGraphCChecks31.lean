import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1440 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1440,by change a.val+1440<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1440
theorem hcGraphC_check_chunk1456 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1456,by change a.val+1456<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1456
theorem hcGraphC_check_chunk1472 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1472,by change a.val+1472<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1472
theorem hcGraphC_range1440 (i : Fin HCGraphCCount) (hlo : 1440≤i.val) (hhi : i.val<1488) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1440 : i.val<1456
  · have hh : i.val-1440<16 := by omega
    have he : (⟨(i.val-1440)+1440,by change (i.val-1440)+1440<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1440+1440=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1440 ⟨i.val-1440,hh⟩)
  ·
    by_cases hh1456 : i.val<1472
    · have hh : i.val-1456<16 := by omega
      have he : (⟨(i.val-1456)+1456,by change (i.val-1456)+1456<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1456+1456=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1456 ⟨i.val-1456,hh⟩)
    ·
      have hh : i.val-1472<16 := by omega
      have he : (⟨(i.val-1472)+1472,by change (i.val-1472)+1472<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1472+1472=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1472 ⟨i.val-1472,hh⟩)
#print axioms hcGraphC_range1440
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
