import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk432 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+432,by change a.val+432<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk432
theorem hcGraphC_check_chunk448 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+448,by change a.val+448<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk448
theorem hcGraphC_check_chunk464 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+464,by change a.val+464<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk464
theorem hcGraphC_range432 (i : Fin HCGraphCCount) (hlo : 432≤i.val) (hhi : i.val<480) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh432 : i.val<448
  · have hh : i.val-432<16 := by omega
    have he : (⟨(i.val-432)+432,by change (i.val-432)+432<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-432+432=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk432 ⟨i.val-432,hh⟩)
  ·
    by_cases hh448 : i.val<464
    · have hh : i.val-448<16 := by omega
      have he : (⟨(i.val-448)+448,by change (i.val-448)+448<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-448+448=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk448 ⟨i.val-448,hh⟩)
    ·
      have hh : i.val-464<16 := by omega
      have he : (⟨(i.val-464)+464,by change (i.val-464)+464<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-464+464=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk464 ⟨i.val-464,hh⟩)
#print axioms hcGraphC_range432
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
