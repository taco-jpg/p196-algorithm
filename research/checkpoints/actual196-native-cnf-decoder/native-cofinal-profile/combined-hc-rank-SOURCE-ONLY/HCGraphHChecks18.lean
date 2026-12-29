import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk816 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+816,by change a.val+816<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk816
theorem hcGraphH_check_chunk832 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+832,by change a.val+832<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk832
theorem hcGraphH_check_chunk848 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+848,by change a.val+848<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk848
theorem hcGraphH_range816 (i : Fin HCGraphHCount) (hlo : 816≤i.val) (hhi : i.val<864) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh816 : i.val<832
  · have hh : i.val-816<16 := by omega
    have he : (⟨(i.val-816)+816,by change (i.val-816)+816<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-816+816=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk816 ⟨i.val-816,hh⟩)
  ·
    by_cases hh832 : i.val<848
    · have hh : i.val-832<16 := by omega
      have he : (⟨(i.val-832)+832,by change (i.val-832)+832<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-832+832=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk832 ⟨i.val-832,hh⟩)
    ·
      have hh : i.val-848<16 := by omega
      have he : (⟨(i.val-848)+848,by change (i.val-848)+848<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-848+848=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk848 ⟨i.val-848,hh⟩)
#print axioms hcGraphH_range816
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
