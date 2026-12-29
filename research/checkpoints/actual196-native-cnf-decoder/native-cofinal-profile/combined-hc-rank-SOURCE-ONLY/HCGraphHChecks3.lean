import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk96 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+96,by change a.val+96<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk96
theorem hcGraphH_check_chunk112 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+112,by change a.val+112<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk112
theorem hcGraphH_check_chunk128 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+128,by change a.val+128<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk128
theorem hcGraphH_range96 (i : Fin HCGraphHCount) (hlo : 96≤i.val) (hhi : i.val<144) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh96 : i.val<112
  · have hh : i.val-96<16 := by omega
    have he : (⟨(i.val-96)+96,by change (i.val-96)+96<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-96+96=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk96 ⟨i.val-96,hh⟩)
  ·
    by_cases hh112 : i.val<128
    · have hh : i.val-112<16 := by omega
      have he : (⟨(i.val-112)+112,by change (i.val-112)+112<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-112+112=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk112 ⟨i.val-112,hh⟩)
    ·
      have hh : i.val-128<16 := by omega
      have he : (⟨(i.val-128)+128,by change (i.val-128)+128<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-128+128=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk128 ⟨i.val-128,hh⟩)
#print axioms hcGraphH_range96
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
