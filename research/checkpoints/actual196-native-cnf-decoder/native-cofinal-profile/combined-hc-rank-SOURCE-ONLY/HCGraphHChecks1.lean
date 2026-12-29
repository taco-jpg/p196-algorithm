import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk0 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+0,by change a.val+0<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk0
theorem hcGraphH_check_chunk16 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+16,by change a.val+16<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk16
theorem hcGraphH_check_chunk32 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+32,by change a.val+32<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk32
theorem hcGraphH_range0 (i : Fin HCGraphHCount) (hlo : 0≤i.val) (hhi : i.val<48) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh0 : i.val<16
  · have hh : i.val-0<16 := by omega
    have he : (⟨(i.val-0)+0,by change (i.val-0)+0<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk0 ⟨i.val-0,hh⟩)
  ·
    by_cases hh16 : i.val<32
    · have hh : i.val-16<16 := by omega
      have he : (⟨(i.val-16)+16,by change (i.val-16)+16<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-16+16=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk16 ⟨i.val-16,hh⟩)
    ·
      have hh : i.val-32<16 := by omega
      have he : (⟨(i.val-32)+32,by change (i.val-32)+32<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-32+32=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk32 ⟨i.val-32,hh⟩)
#print axioms hcGraphH_range0
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
