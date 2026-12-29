import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk0 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+0,by change a.val+0<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk0
theorem hcGraphC_check_chunk16 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+16,by change a.val+16<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk16
theorem hcGraphC_check_chunk32 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+32,by change a.val+32<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk32
theorem hcGraphC_range0 (i : Fin HCGraphCCount) (hlo : 0≤i.val) (hhi : i.val<48) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh0 : i.val<16
  · have hh : i.val-0<16 := by omega
    have he : (⟨(i.val-0)+0,by change (i.val-0)+0<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk0 ⟨i.val-0,hh⟩)
  ·
    by_cases hh16 : i.val<32
    · have hh : i.val-16<16 := by omega
      have he : (⟨(i.val-16)+16,by change (i.val-16)+16<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-16+16=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk16 ⟨i.val-16,hh⟩)
    ·
      have hh : i.val-32<16 := by omega
      have he : (⟨(i.val-32)+32,by change (i.val-32)+32<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-32+32=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk32 ⟨i.val-32,hh⟩)
#print axioms hcGraphC_range0
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
