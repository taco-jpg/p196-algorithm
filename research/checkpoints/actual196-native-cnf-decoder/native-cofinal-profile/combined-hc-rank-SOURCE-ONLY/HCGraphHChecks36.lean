import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1680 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1680,by change a.val+1680<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1680
theorem hcGraphH_check_chunk1696 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1696,by change a.val+1696<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1696
theorem hcGraphH_check_chunk1712 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1712,by change a.val+1712<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1712
theorem hcGraphH_range1680 (i : Fin HCGraphHCount) (hlo : 1680≤i.val) (hhi : i.val<1728) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1680 : i.val<1696
  · have hh : i.val-1680<16 := by omega
    have he : (⟨(i.val-1680)+1680,by change (i.val-1680)+1680<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1680+1680=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1680 ⟨i.val-1680,hh⟩)
  ·
    by_cases hh1696 : i.val<1712
    · have hh : i.val-1696<16 := by omega
      have he : (⟨(i.val-1696)+1696,by change (i.val-1696)+1696<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1696+1696=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1696 ⟨i.val-1696,hh⟩)
    ·
      have hh : i.val-1712<16 := by omega
      have he : (⟨(i.val-1712)+1712,by change (i.val-1712)+1712<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1712+1712=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1712 ⟨i.val-1712,hh⟩)
#print axioms hcGraphH_range1680
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
