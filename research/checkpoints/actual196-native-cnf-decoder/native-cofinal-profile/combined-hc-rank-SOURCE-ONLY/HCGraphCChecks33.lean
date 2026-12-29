import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk1536 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1536,by change a.val+1536<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1536
theorem hcGraphC_check_chunk1552 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1552,by change a.val+1552<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1552
theorem hcGraphC_check_chunk1568 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+1568,by change a.val+1568<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk1568
theorem hcGraphC_range1536 (i : Fin HCGraphCCount) (hlo : 1536≤i.val) (hhi : i.val<1584) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh1536 : i.val<1552
  · have hh : i.val-1536<16 := by omega
    have he : (⟨(i.val-1536)+1536,by change (i.val-1536)+1536<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1536+1536=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk1536 ⟨i.val-1536,hh⟩)
  ·
    by_cases hh1552 : i.val<1568
    · have hh : i.val-1552<16 := by omega
      have he : (⟨(i.val-1552)+1552,by change (i.val-1552)+1552<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1552+1552=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1552 ⟨i.val-1552,hh⟩)
    ·
      have hh : i.val-1568<16 := by omega
      have he : (⟨(i.val-1568)+1568,by change (i.val-1568)+1568<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-1568+1568=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk1568 ⟨i.val-1568,hh⟩)
#print axioms hcGraphC_range1536
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
