import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk336 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+336,by change a.val+336<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk336
theorem hcGraphH_check_chunk352 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+352,by change a.val+352<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk352
theorem hcGraphH_check_chunk368 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+368,by change a.val+368<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk368
theorem hcGraphH_range336 (i : Fin HCGraphHCount) (hlo : 336≤i.val) (hhi : i.val<384) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh336 : i.val<352
  · have hh : i.val-336<16 := by omega
    have he : (⟨(i.val-336)+336,by change (i.val-336)+336<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-336+336=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk336 ⟨i.val-336,hh⟩)
  ·
    by_cases hh352 : i.val<368
    · have hh : i.val-352<16 := by omega
      have he : (⟨(i.val-352)+352,by change (i.val-352)+352<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-352+352=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk352 ⟨i.val-352,hh⟩)
    ·
      have hh : i.val-368<16 := by omega
      have he : (⟨(i.val-368)+368,by change (i.val-368)+368<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-368+368=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk368 ⟨i.val-368,hh⟩)
#print axioms hcGraphH_range336
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
