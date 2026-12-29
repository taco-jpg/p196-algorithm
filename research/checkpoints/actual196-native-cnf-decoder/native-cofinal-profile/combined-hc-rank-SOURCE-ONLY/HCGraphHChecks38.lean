import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1776 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1776,by change a.val+1776<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1776
theorem hcGraphH_check_chunk1792 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1792,by change a.val+1792<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1792
theorem hcGraphH_check_chunk1808 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1808,by change a.val+1808<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1808
theorem hcGraphH_range1776 (i : Fin HCGraphHCount) (hlo : 1776≤i.val) (hhi : i.val<1824) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1776 : i.val<1792
  · have hh : i.val-1776<16 := by omega
    have he : (⟨(i.val-1776)+1776,by change (i.val-1776)+1776<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1776+1776=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1776 ⟨i.val-1776,hh⟩)
  ·
    by_cases hh1792 : i.val<1808
    · have hh : i.val-1792<16 := by omega
      have he : (⟨(i.val-1792)+1792,by change (i.val-1792)+1792<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1792+1792=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1792 ⟨i.val-1792,hh⟩)
    ·
      have hh : i.val-1808<16 := by omega
      have he : (⟨(i.val-1808)+1808,by change (i.val-1808)+1808<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1808+1808=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1808 ⟨i.val-1808,hh⟩)
#print axioms hcGraphH_range1776
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
