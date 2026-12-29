import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk2016 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2016,by change a.val+2016<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2016
theorem hcGraphC_check_chunk2032 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2032,by change a.val+2032<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2032
theorem hcGraphC_check_chunk2048 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2048,by change a.val+2048<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2048
theorem hcGraphC_range2016 (i : Fin HCGraphCCount) (hlo : 2016≤i.val) (hhi : i.val<2064) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh2016 : i.val<2032
  · have hh : i.val-2016<16 := by omega
    have he : (⟨(i.val-2016)+2016,by change (i.val-2016)+2016<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2016+2016=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk2016 ⟨i.val-2016,hh⟩)
  ·
    by_cases hh2032 : i.val<2048
    · have hh : i.val-2032<16 := by omega
      have he : (⟨(i.val-2032)+2032,by change (i.val-2032)+2032<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2032+2032=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2032 ⟨i.val-2032,hh⟩)
    ·
      have hh : i.val-2048<16 := by omega
      have he : (⟨(i.val-2048)+2048,by change (i.val-2048)+2048<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2048+2048=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2048 ⟨i.val-2048,hh⟩)
#print axioms hcGraphC_range2016
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
