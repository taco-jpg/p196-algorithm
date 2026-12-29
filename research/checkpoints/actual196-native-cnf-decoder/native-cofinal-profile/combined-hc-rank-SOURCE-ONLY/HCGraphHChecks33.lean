import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1536 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1536,by change a.val+1536<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1536
theorem hcGraphH_check_chunk1552 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1552,by change a.val+1552<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1552
theorem hcGraphH_check_chunk1568 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1568,by change a.val+1568<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1568
theorem hcGraphH_range1536 (i : Fin HCGraphHCount) (hlo : 1536≤i.val) (hhi : i.val<1584) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1536 : i.val<1552
  · have hh : i.val-1536<16 := by omega
    have he : (⟨(i.val-1536)+1536,by change (i.val-1536)+1536<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1536+1536=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1536 ⟨i.val-1536,hh⟩)
  ·
    by_cases hh1552 : i.val<1568
    · have hh : i.val-1552<16 := by omega
      have he : (⟨(i.val-1552)+1552,by change (i.val-1552)+1552<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1552+1552=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1552 ⟨i.val-1552,hh⟩)
    ·
      have hh : i.val-1568<16 := by omega
      have he : (⟨(i.val-1568)+1568,by change (i.val-1568)+1568<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1568+1568=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1568 ⟨i.val-1568,hh⟩)
#print axioms hcGraphH_range1536
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
