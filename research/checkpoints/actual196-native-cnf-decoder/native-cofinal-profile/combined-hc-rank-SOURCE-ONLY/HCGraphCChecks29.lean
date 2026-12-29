import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1344 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1344,by change a.val+1344<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1344
theorem hcGraphC_check_chunk1360 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1360,by change a.val+1360<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1360
theorem hcGraphC_check_chunk1376 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1376,by change a.val+1376<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1376
theorem hcGraphC_range1344 (i : Fin HCGraphCCount) (hlo : 1344≤i.val) (hhi : i.val<1392) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1344 : i.val<1360
  · have hh : i.val-1344<16 := by omega
    have he : (⟨(i.val-1344)+1344,by change (i.val-1344)+1344<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1344+1344=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1344 ⟨i.val-1344,hh⟩)
  ·
    by_cases hh1360 : i.val<1376
    · have hh : i.val-1360<16 := by omega
      have he : (⟨(i.val-1360)+1360,by change (i.val-1360)+1360<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1360+1360=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1360 ⟨i.val-1360,hh⟩)
    ·
      have hh : i.val-1376<16 := by omega
      have he : (⟨(i.val-1376)+1376,by change (i.val-1376)+1376<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1376+1376=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1376 ⟨i.val-1376,hh⟩)
#print axioms hcGraphC_range1344
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
