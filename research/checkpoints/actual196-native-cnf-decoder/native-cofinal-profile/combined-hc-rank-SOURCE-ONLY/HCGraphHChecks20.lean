import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk912 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+912,by change a.val+912<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk912
theorem hcGraphH_check_chunk928 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+928,by change a.val+928<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk928
theorem hcGraphH_check_chunk944 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+944,by change a.val+944<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk944
theorem hcGraphH_range912 (i : Fin HCGraphHCount) (hlo : 912≤i.val) (hhi : i.val<960) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh912 : i.val<928
  · have hh : i.val-912<16 := by omega
    have he : (⟨(i.val-912)+912,by change (i.val-912)+912<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-912+912=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk912 ⟨i.val-912,hh⟩)
  ·
    by_cases hh928 : i.val<944
    · have hh : i.val-928<16 := by omega
      have he : (⟨(i.val-928)+928,by change (i.val-928)+928<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-928+928=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk928 ⟨i.val-928,hh⟩)
    ·
      have hh : i.val-944<16 := by omega
      have he : (⟨(i.val-944)+944,by change (i.val-944)+944<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-944+944=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk944 ⟨i.val-944,hh⟩)
#print axioms hcGraphH_range912
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
