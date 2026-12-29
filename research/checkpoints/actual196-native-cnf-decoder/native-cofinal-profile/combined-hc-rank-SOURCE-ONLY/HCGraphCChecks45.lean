import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk2112 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2112,by change a.val+2112<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2112
theorem hcGraphC_check_chunk2128 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2128,by change a.val+2128<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2128
theorem hcGraphC_check_chunk2144 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2144,by change a.val+2144<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2144
theorem hcGraphC_range2112 (i : Fin HCGraphCCount) (hlo : 2112≤i.val) (hhi : i.val<2160) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh2112 : i.val<2128
  · have hh : i.val-2112<16 := by omega
    have he : (⟨(i.val-2112)+2112,by change (i.val-2112)+2112<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2112+2112=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk2112 ⟨i.val-2112,hh⟩)
  ·
    by_cases hh2128 : i.val<2144
    · have hh : i.val-2128<16 := by omega
      have he : (⟨(i.val-2128)+2128,by change (i.val-2128)+2128<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2128+2128=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2128 ⟨i.val-2128,hh⟩)
    ·
      have hh : i.val-2144<16 := by omega
      have he : (⟨(i.val-2144)+2144,by change (i.val-2144)+2144<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2144+2144=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2144 ⟨i.val-2144,hh⟩)
#print axioms hcGraphC_range2112
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
