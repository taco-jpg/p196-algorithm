import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1104 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1104,by change a.val+1104<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1104
theorem hcGraphH_check_chunk1120 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1120,by change a.val+1120<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1120
theorem hcGraphH_check_chunk1136 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1136,by change a.val+1136<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1136
theorem hcGraphH_range1104 (i : Fin HCGraphHCount) (hlo : 1104≤i.val) (hhi : i.val<1152) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1104 : i.val<1120
  · have hh : i.val-1104<16 := by omega
    have he : (⟨(i.val-1104)+1104,by change (i.val-1104)+1104<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1104+1104=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1104 ⟨i.val-1104,hh⟩)
  ·
    by_cases hh1120 : i.val<1136
    · have hh : i.val-1120<16 := by omega
      have he : (⟨(i.val-1120)+1120,by change (i.val-1120)+1120<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1120+1120=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1120 ⟨i.val-1120,hh⟩)
    ·
      have hh : i.val-1136<16 := by omega
      have he : (⟨(i.val-1136)+1136,by change (i.val-1136)+1136<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1136+1136=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1136 ⟨i.val-1136,hh⟩)
#print axioms hcGraphH_range1104
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
