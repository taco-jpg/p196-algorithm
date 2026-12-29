import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk672 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+672,by change a.val+672<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk672
theorem hcGraphC_check_chunk688 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+688,by change a.val+688<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk688
theorem hcGraphC_check_chunk704 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+704,by change a.val+704<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk704
theorem hcGraphC_range672 (i : Fin HCGraphCCount) (hlo : 672≤i.val) (hhi : i.val<720) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh672 : i.val<688
  · have hh : i.val-672<16 := by omega
    have he : (⟨(i.val-672)+672,by change (i.val-672)+672<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-672+672=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk672 ⟨i.val-672,hh⟩)
  ·
    by_cases hh688 : i.val<704
    · have hh : i.val-688<16 := by omega
      have he : (⟨(i.val-688)+688,by change (i.val-688)+688<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-688+688=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk688 ⟨i.val-688,hh⟩)
    ·
      have hh : i.val-704<16 := by omega
      have he : (⟨(i.val-704)+704,by change (i.val-704)+704<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-704+704=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk704 ⟨i.val-704,hh⟩)
#print axioms hcGraphC_range672
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
