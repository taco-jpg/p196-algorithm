import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk576 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+576,by change a.val+576<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk576
theorem hcGraphH_check_chunk592 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+592,by change a.val+592<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk592
theorem hcGraphH_check_chunk608 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+608,by change a.val+608<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk608
theorem hcGraphH_range576 (i : Fin HCGraphHCount) (hlo : 576≤i.val) (hhi : i.val<624) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh576 : i.val<592
  · have hh : i.val-576<16 := by omega
    have he : (⟨(i.val-576)+576,by change (i.val-576)+576<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-576+576=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk576 ⟨i.val-576,hh⟩)
  ·
    by_cases hh592 : i.val<608
    · have hh : i.val-592<16 := by omega
      have he : (⟨(i.val-592)+592,by change (i.val-592)+592<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-592+592=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk592 ⟨i.val-592,hh⟩)
    ·
      have hh : i.val-608<16 := by omega
      have he : (⟨(i.val-608)+608,by change (i.val-608)+608<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-608+608=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk608 ⟨i.val-608,hh⟩)
#print axioms hcGraphH_range576
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
