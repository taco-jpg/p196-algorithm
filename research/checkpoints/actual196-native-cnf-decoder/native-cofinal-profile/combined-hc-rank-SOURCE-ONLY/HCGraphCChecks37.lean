import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1728 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1728,by change a.val+1728<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1728
theorem hcGraphC_check_chunk1744 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1744,by change a.val+1744<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1744
theorem hcGraphC_check_chunk1760 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1760,by change a.val+1760<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1760
theorem hcGraphC_range1728 (i : Fin HCGraphCCount) (hlo : 1728≤i.val) (hhi : i.val<1776) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1728 : i.val<1744
  · have hh : i.val-1728<16 := by omega
    have he : (⟨(i.val-1728)+1728,by change (i.val-1728)+1728<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1728+1728=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1728 ⟨i.val-1728,hh⟩)
  ·
    by_cases hh1744 : i.val<1760
    · have hh : i.val-1744<16 := by omega
      have he : (⟨(i.val-1744)+1744,by change (i.val-1744)+1744<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1744+1744=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1744 ⟨i.val-1744,hh⟩)
    ·
      have hh : i.val-1760<16 := by omega
      have he : (⟨(i.val-1760)+1760,by change (i.val-1760)+1760<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1760+1760=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1760 ⟨i.val-1760,hh⟩)
#print axioms hcGraphC_range1728
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
