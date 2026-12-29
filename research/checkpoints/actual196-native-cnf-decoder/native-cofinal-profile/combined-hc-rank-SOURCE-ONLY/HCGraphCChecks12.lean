import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk528 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+528,by change a.val+528<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk528
theorem hcGraphC_check_chunk544 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+544,by change a.val+544<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk544
theorem hcGraphC_check_chunk560 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+560,by change a.val+560<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk560
theorem hcGraphC_range528 (i : Fin HCGraphCCount) (hlo : 528≤i.val) (hhi : i.val<576) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh528 : i.val<544
  · have hh : i.val-528<16 := by omega
    have he : (⟨(i.val-528)+528,by change (i.val-528)+528<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-528+528=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk528 ⟨i.val-528,hh⟩)
  ·
    by_cases hh544 : i.val<560
    · have hh : i.val-544<16 := by omega
      have he : (⟨(i.val-544)+544,by change (i.val-544)+544<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-544+544=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk544 ⟨i.val-544,hh⟩)
    ·
      have hh : i.val-560<16 := by omega
      have he : (⟨(i.val-560)+560,by change (i.val-560)+560<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-560+560=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk560 ⟨i.val-560,hh⟩)
#print axioms hcGraphC_range528
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
