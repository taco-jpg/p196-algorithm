import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk1632 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1632,by change a.val+1632<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1632
theorem hcGraphH_check_chunk1648 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1648,by change a.val+1648<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1648
theorem hcGraphH_check_chunk1664 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+1664,by change a.val+1664<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk1664
theorem hcGraphH_range1632 (i : Fin HCGraphHCount) (hlo : 1632≤i.val) (hhi : i.val<1680) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh1632 : i.val<1648
  · have hh : i.val-1632<16 := by omega
    have he : (⟨(i.val-1632)+1632,by change (i.val-1632)+1632<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1632+1632=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk1632 ⟨i.val-1632,hh⟩)
  ·
    by_cases hh1648 : i.val<1664
    · have hh : i.val-1648<16 := by omega
      have he : (⟨(i.val-1648)+1648,by change (i.val-1648)+1648<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1648+1648=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1648 ⟨i.val-1648,hh⟩)
    ·
      have hh : i.val-1664<16 := by omega
      have he : (⟨(i.val-1664)+1664,by change (i.val-1664)+1664<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-1664+1664=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk1664 ⟨i.val-1664,hh⟩)
#print axioms hcGraphH_range1632
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
