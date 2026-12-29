import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1056 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1056,by change a.val+1056<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1056
theorem hcGraphH_check_chunk1072 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1072,by change a.val+1072<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1072
theorem hcGraphH_check_chunk1088 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1088,by change a.val+1088<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1088
theorem hcGraphH_range1056 (i : Fin HCGraphHCount) (hlo : 1056≤i.val) (hhi : i.val<1104) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1056 : i.val<1072
  · have hh : i.val-1056<16 := by omega
    have he : (⟨(i.val-1056)+1056,by change (i.val-1056)+1056<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1056+1056=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1056 ⟨i.val-1056,hh⟩)
  ·
    by_cases hh1072 : i.val<1088
    · have hh : i.val-1072<16 := by omega
      have he : (⟨(i.val-1072)+1072,by change (i.val-1072)+1072<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1072+1072=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1072 ⟨i.val-1072,hh⟩)
    ·
      have hh : i.val-1088<16 := by omega
      have he : (⟨(i.val-1088)+1088,by change (i.val-1088)+1088<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1088+1088=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1088 ⟨i.val-1088,hh⟩)
#print axioms hcGraphH_range1056
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
