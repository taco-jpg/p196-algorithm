import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk720 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+720,by change a.val+720<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk720
theorem hcGraphH_check_chunk736 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+736,by change a.val+736<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk736
theorem hcGraphH_check_chunk752 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+752,by change a.val+752<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk752
theorem hcGraphH_range720 (i : Fin HCGraphHCount) (hlo : 720≤i.val) (hhi : i.val<768) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh720 : i.val<736
  · have hh : i.val-720<16 := by omega
    have he : (⟨(i.val-720)+720,by change (i.val-720)+720<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-720+720=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk720 ⟨i.val-720,hh⟩)
  ·
    by_cases hh736 : i.val<752
    · have hh : i.val-736<16 := by omega
      have he : (⟨(i.val-736)+736,by change (i.val-736)+736<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-736+736=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk736 ⟨i.val-736,hh⟩)
    ·
      have hh : i.val-752<16 := by omega
      have he : (⟨(i.val-752)+752,by change (i.val-752)+752<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-752+752=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk752 ⟨i.val-752,hh⟩)
#print axioms hcGraphH_range720
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
