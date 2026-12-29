import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1680 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1680,by change a.val+1680<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1680
theorem hcGraphC_check_chunk1696 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1696,by change a.val+1696<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1696
theorem hcGraphC_check_chunk1712 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1712,by change a.val+1712<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1712
theorem hcGraphC_range1680 (i : Fin HCGraphCCount) (hlo : 1680≤i.val) (hhi : i.val<1728) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1680 : i.val<1696
  · have hh : i.val-1680<16 := by omega
    have he : (⟨(i.val-1680)+1680,by change (i.val-1680)+1680<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1680+1680=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1680 ⟨i.val-1680,hh⟩)
  ·
    by_cases hh1696 : i.val<1712
    · have hh : i.val-1696<16 := by omega
      have he : (⟨(i.val-1696)+1696,by change (i.val-1696)+1696<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1696+1696=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1696 ⟨i.val-1696,hh⟩)
    ·
      have hh : i.val-1712<16 := by omega
      have he : (⟨(i.val-1712)+1712,by change (i.val-1712)+1712<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1712+1712=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1712 ⟨i.val-1712,hh⟩)
#print axioms hcGraphC_range1680
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
