import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1248 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1248,by change a.val+1248<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1248
theorem hcGraphH_check_chunk1264 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1264,by change a.val+1264<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1264
theorem hcGraphH_check_chunk1280 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1280,by change a.val+1280<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1280
theorem hcGraphH_range1248 (i : Fin HCGraphHCount) (hlo : 1248≤i.val) (hhi : i.val<1296) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1248 : i.val<1264
  · have hh : i.val-1248<16 := by omega
    have he : (⟨(i.val-1248)+1248,by change (i.val-1248)+1248<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1248+1248=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1248 ⟨i.val-1248,hh⟩)
  ·
    by_cases hh1264 : i.val<1280
    · have hh : i.val-1264<16 := by omega
      have he : (⟨(i.val-1264)+1264,by change (i.val-1264)+1264<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1264+1264=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1264 ⟨i.val-1264,hh⟩)
    ·
      have hh : i.val-1280<16 := by omega
      have he : (⟨(i.val-1280)+1280,by change (i.val-1280)+1280<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1280+1280=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1280 ⟨i.val-1280,hh⟩)
#print axioms hcGraphH_range1248
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
