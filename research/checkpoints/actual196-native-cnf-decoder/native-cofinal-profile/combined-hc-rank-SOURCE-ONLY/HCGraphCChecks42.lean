import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1968 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1968,by change a.val+1968<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1968
theorem hcGraphC_check_chunk1984 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1984,by change a.val+1984<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1984
theorem hcGraphC_check_chunk2000 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+2000,by change a.val+2000<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk2000
theorem hcGraphC_range1968 (i : Fin HCGraphCCount) (hlo : 1968≤i.val) (hhi : i.val<2016) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1968 : i.val<1984
  · have hh : i.val-1968<16 := by omega
    have he : (⟨(i.val-1968)+1968,by change (i.val-1968)+1968<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1968+1968=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1968 ⟨i.val-1968,hh⟩)
  ·
    by_cases hh1984 : i.val<2000
    · have hh : i.val-1984<16 := by omega
      have he : (⟨(i.val-1984)+1984,by change (i.val-1984)+1984<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1984+1984=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1984 ⟨i.val-1984,hh⟩)
    ·
      have hh : i.val-2000<16 := by omega
      have he : (⟨(i.val-2000)+2000,by change (i.val-2000)+2000<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-2000+2000=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk2000 ⟨i.val-2000,hh⟩)
#print axioms hcGraphC_range1968
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
