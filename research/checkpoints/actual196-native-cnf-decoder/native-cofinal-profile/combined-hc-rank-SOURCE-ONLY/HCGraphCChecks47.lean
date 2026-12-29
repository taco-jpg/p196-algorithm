import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk2208 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2208,by change a.val+2208<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2208
theorem hcGraphC_check_chunk2224 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2224,by change a.val+2224<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2224
theorem hcGraphC_check_chunk2240 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2240,by change a.val+2240<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2240
theorem hcGraphC_range2208 (i : Fin HCGraphCCount) (hlo : 2208≤i.val) (hhi : i.val<2256) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh2208 : i.val<2224
  · have hh : i.val-2208<16 := by omega
    have he : (⟨(i.val-2208)+2208,by change (i.val-2208)+2208<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2208+2208=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk2208 ⟨i.val-2208,hh⟩)
  ·
    by_cases hh2224 : i.val<2240
    · have hh : i.val-2224<16 := by omega
      have he : (⟨(i.val-2224)+2224,by change (i.val-2224)+2224<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2224+2224=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2224 ⟨i.val-2224,hh⟩)
    ·
      have hh : i.val-2240<16 := by omega
      have he : (⟨(i.val-2240)+2240,by change (i.val-2240)+2240<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2240+2240=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2240 ⟨i.val-2240,hh⟩)
#print axioms hcGraphC_range2208
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
