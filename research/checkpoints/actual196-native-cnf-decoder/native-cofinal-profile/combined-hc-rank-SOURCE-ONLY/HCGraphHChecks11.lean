import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk480 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+480,by change a.val+480<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk480
theorem hcGraphH_check_chunk496 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+496,by change a.val+496<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk496
theorem hcGraphH_check_chunk512 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+512,by change a.val+512<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk512
theorem hcGraphH_range480 (i : Fin HCGraphHCount) (hlo : 480≤i.val) (hhi : i.val<528) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh480 : i.val<496
  · have hh : i.val-480<16 := by omega
    have he : (⟨(i.val-480)+480,by change (i.val-480)+480<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-480+480=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk480 ⟨i.val-480,hh⟩)
  ·
    by_cases hh496 : i.val<512
    · have hh : i.val-496<16 := by omega
      have he : (⟨(i.val-496)+496,by change (i.val-496)+496<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-496+496=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk496 ⟨i.val-496,hh⟩)
    ·
      have hh : i.val-512<16 := by omega
      have he : (⟨(i.val-512)+512,by change (i.val-512)+512<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-512+512=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk512 ⟨i.val-512,hh⟩)
#print axioms hcGraphH_range480
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
