import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk240 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+240,by change a.val+240<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk240
theorem hcGraphH_check_chunk256 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+256,by change a.val+256<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk256
theorem hcGraphH_check_chunk272 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+272,by change a.val+272<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk272
theorem hcGraphH_range240 (i : Fin HCGraphHCount) (hlo : 240≤i.val) (hhi : i.val<288) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh240 : i.val<256
  · have hh : i.val-240<16 := by omega
    have he : (⟨(i.val-240)+240,by change (i.val-240)+240<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-240+240=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk240 ⟨i.val-240,hh⟩)
  ·
    by_cases hh256 : i.val<272
    · have hh : i.val-256<16 := by omega
      have he : (⟨(i.val-256)+256,by change (i.val-256)+256<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-256+256=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk256 ⟨i.val-256,hh⟩)
    ·
      have hh : i.val-272<16 := by omega
      have he : (⟨(i.val-272)+272,by change (i.val-272)+272<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-272+272=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk272 ⟨i.val-272,hh⟩)
#print axioms hcGraphH_range240
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
