import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk48 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+48,by change a.val+48<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk48
theorem hcGraphH_check_chunk64 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+64,by change a.val+64<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk64
theorem hcGraphH_check_chunk80 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+80,by change a.val+80<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk80
theorem hcGraphH_range48 (i : Fin HCGraphHCount) (hlo : 48≤i.val) (hhi : i.val<96) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh48 : i.val<64
  · have hh : i.val-48<16 := by omega
    have he : (⟨(i.val-48)+48,by change (i.val-48)+48<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-48+48=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk48 ⟨i.val-48,hh⟩)
  ·
    by_cases hh64 : i.val<80
    · have hh : i.val-64<16 := by omega
      have he : (⟨(i.val-64)+64,by change (i.val-64)+64<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-64+64=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk64 ⟨i.val-64,hh⟩)
    ·
      have hh : i.val-80<16 := by omega
      have he : (⟨(i.val-80)+80,by change (i.val-80)+80<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-80+80=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk80 ⟨i.val-80,hh⟩)
#print axioms hcGraphH_range48
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
