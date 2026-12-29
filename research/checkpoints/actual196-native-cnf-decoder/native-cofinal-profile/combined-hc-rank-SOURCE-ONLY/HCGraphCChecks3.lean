import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk96 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+96,by change a.val+96<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk96
theorem hcGraphC_check_chunk112 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+112,by change a.val+112<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk112
theorem hcGraphC_check_chunk128 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+128,by change a.val+128<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk128
theorem hcGraphC_range96 (i : Fin HCGraphCCount) (hlo : 96≤i.val) (hhi : i.val<144) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh96 : i.val<112
  · have hh : i.val-96<16 := by omega
    have he : (⟨(i.val-96)+96,by change (i.val-96)+96<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-96+96=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk96 ⟨i.val-96,hh⟩)
  ·
    by_cases hh112 : i.val<128
    · have hh : i.val-112<16 := by omega
      have he : (⟨(i.val-112)+112,by change (i.val-112)+112<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-112+112=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk112 ⟨i.val-112,hh⟩)
    ·
      have hh : i.val-128<16 := by omega
      have he : (⟨(i.val-128)+128,by change (i.val-128)+128<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-128+128=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk128 ⟨i.val-128,hh⟩)
#print axioms hcGraphC_range96
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
