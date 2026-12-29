import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1200 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1200,by change a.val+1200<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1200
theorem hcGraphH_check_chunk1216 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1216,by change a.val+1216<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1216
theorem hcGraphH_check_chunk1232 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1232,by change a.val+1232<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1232
theorem hcGraphH_range1200 (i : Fin HCGraphHCount) (hlo : 1200≤i.val) (hhi : i.val<1248) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1200 : i.val<1216
  · have hh : i.val-1200<16 := by omega
    have he : (⟨(i.val-1200)+1200,by change (i.val-1200)+1200<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1200+1200=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1200 ⟨i.val-1200,hh⟩)
  ·
    by_cases hh1216 : i.val<1232
    · have hh : i.val-1216<16 := by omega
      have he : (⟨(i.val-1216)+1216,by change (i.val-1216)+1216<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1216+1216=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1216 ⟨i.val-1216,hh⟩)
    ·
      have hh : i.val-1232<16 := by omega
      have he : (⟨(i.val-1232)+1232,by change (i.val-1232)+1232<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1232+1232=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1232 ⟨i.val-1232,hh⟩)
#print axioms hcGraphH_range1200
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
