import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1440 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1440,by change a.val+1440<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1440
theorem hcGraphH_check_chunk1456 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1456,by change a.val+1456<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1456
theorem hcGraphH_check_chunk1472 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1472,by change a.val+1472<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1472
theorem hcGraphH_range1440 (i : Fin HCGraphHCount) (hlo : 1440≤i.val) (hhi : i.val<1488) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1440 : i.val<1456
  · have hh : i.val-1440<16 := by omega
    have he : (⟨(i.val-1440)+1440,by change (i.val-1440)+1440<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1440+1440=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1440 ⟨i.val-1440,hh⟩)
  ·
    by_cases hh1456 : i.val<1472
    · have hh : i.val-1456<16 := by omega
      have he : (⟨(i.val-1456)+1456,by change (i.val-1456)+1456<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1456+1456=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1456 ⟨i.val-1456,hh⟩)
    ·
      have hh : i.val-1472<16 := by omega
      have he : (⟨(i.val-1472)+1472,by change (i.val-1472)+1472<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1472+1472=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1472 ⟨i.val-1472,hh⟩)
#print axioms hcGraphH_range1440
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
