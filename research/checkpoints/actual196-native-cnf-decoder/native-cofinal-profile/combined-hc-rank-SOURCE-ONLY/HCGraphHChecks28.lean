import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1296 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1296,by change a.val+1296<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1296
theorem hcGraphH_check_chunk1312 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1312,by change a.val+1312<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1312
theorem hcGraphH_check_chunk1328 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1328,by change a.val+1328<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1328
theorem hcGraphH_range1296 (i : Fin HCGraphHCount) (hlo : 1296≤i.val) (hhi : i.val<1344) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1296 : i.val<1312
  · have hh : i.val-1296<16 := by omega
    have he : (⟨(i.val-1296)+1296,by change (i.val-1296)+1296<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1296+1296=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1296 ⟨i.val-1296,hh⟩)
  ·
    by_cases hh1312 : i.val<1328
    · have hh : i.val-1312<16 := by omega
      have he : (⟨(i.val-1312)+1312,by change (i.val-1312)+1312<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1312+1312=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1312 ⟨i.val-1312,hh⟩)
    ·
      have hh : i.val-1328<16 := by omega
      have he : (⟨(i.val-1328)+1328,by change (i.val-1328)+1328<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1328+1328=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1328 ⟨i.val-1328,hh⟩)
#print axioms hcGraphH_range1296
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
