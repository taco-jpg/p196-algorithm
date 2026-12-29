import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1872 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1872,by change a.val+1872<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1872
theorem hcGraphC_check_chunk1888 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1888,by change a.val+1888<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1888
theorem hcGraphC_check_chunk1904 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1904,by change a.val+1904<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1904
theorem hcGraphC_range1872 (i : Fin HCGraphCCount) (hlo : 1872≤i.val) (hhi : i.val<1920) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1872 : i.val<1888
  · have hh : i.val-1872<16 := by omega
    have he : (⟨(i.val-1872)+1872,by change (i.val-1872)+1872<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1872+1872=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1872 ⟨i.val-1872,hh⟩)
  ·
    by_cases hh1888 : i.val<1904
    · have hh : i.val-1888<16 := by omega
      have he : (⟨(i.val-1888)+1888,by change (i.val-1888)+1888<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1888+1888=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1888 ⟨i.val-1888,hh⟩)
    ·
      have hh : i.val-1904<16 := by omega
      have he : (⟨(i.val-1904)+1904,by change (i.val-1904)+1904<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1904+1904=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1904 ⟨i.val-1904,hh⟩)
#print axioms hcGraphC_range1872
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
