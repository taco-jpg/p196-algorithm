import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1584 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1584,by change a.val+1584<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1584
theorem hcGraphH_check_chunk1600 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1600,by change a.val+1600<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1600
theorem hcGraphH_check_chunk1616 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1616,by change a.val+1616<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1616
theorem hcGraphH_range1584 (i : Fin HCGraphHCount) (hlo : 1584≤i.val) (hhi : i.val<1632) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1584 : i.val<1600
  · have hh : i.val-1584<16 := by omega
    have he : (⟨(i.val-1584)+1584,by change (i.val-1584)+1584<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1584+1584=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1584 ⟨i.val-1584,hh⟩)
  ·
    by_cases hh1600 : i.val<1616
    · have hh : i.val-1600<16 := by omega
      have he : (⟨(i.val-1600)+1600,by change (i.val-1600)+1600<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1600+1600=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1600 ⟨i.val-1600,hh⟩)
    ·
      have hh : i.val-1616<16 := by omega
      have he : (⟨(i.val-1616)+1616,by change (i.val-1616)+1616<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1616+1616=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1616 ⟨i.val-1616,hh⟩)
#print axioms hcGraphH_range1584
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
