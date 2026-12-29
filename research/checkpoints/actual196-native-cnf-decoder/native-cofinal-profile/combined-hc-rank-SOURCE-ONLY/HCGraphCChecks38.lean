import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1776 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1776,by change a.val+1776<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1776
theorem hcGraphC_check_chunk1792 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1792,by change a.val+1792<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1792
theorem hcGraphC_check_chunk1808 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1808,by change a.val+1808<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1808
theorem hcGraphC_range1776 (i : Fin HCGraphCCount) (hlo : 1776≤i.val) (hhi : i.val<1824) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1776 : i.val<1792
  · have hh : i.val-1776<16 := by omega
    have he : (⟨(i.val-1776)+1776,by change (i.val-1776)+1776<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1776+1776=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1776 ⟨i.val-1776,hh⟩)
  ·
    by_cases hh1792 : i.val<1808
    · have hh : i.val-1792<16 := by omega
      have he : (⟨(i.val-1792)+1792,by change (i.val-1792)+1792<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1792+1792=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1792 ⟨i.val-1792,hh⟩)
    ·
      have hh : i.val-1808<16 := by omega
      have he : (⟨(i.val-1808)+1808,by change (i.val-1808)+1808<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1808+1808=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1808 ⟨i.val-1808,hh⟩)
#print axioms hcGraphC_range1776
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
