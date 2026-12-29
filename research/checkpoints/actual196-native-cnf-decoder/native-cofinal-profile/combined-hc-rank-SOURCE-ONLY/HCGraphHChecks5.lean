import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk192 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+192,by change a.val+192<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk192
theorem hcGraphH_check_chunk208 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+208,by change a.val+208<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk208
theorem hcGraphH_check_chunk224 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+224,by change a.val+224<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk224
theorem hcGraphH_range192 (i : Fin HCGraphHCount) (hlo : 192≤i.val) (hhi : i.val<240) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh192 : i.val<208
  · have hh : i.val-192<16 := by omega
    have he : (⟨(i.val-192)+192,by change (i.val-192)+192<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-192+192=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk192 ⟨i.val-192,hh⟩)
  ·
    by_cases hh208 : i.val<224
    · have hh : i.val-208<16 := by omega
      have he : (⟨(i.val-208)+208,by change (i.val-208)+208<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-208+208=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk208 ⟨i.val-208,hh⟩)
    ·
      have hh : i.val-224<16 := by omega
      have he : (⟨(i.val-224)+224,by change (i.val-224)+224<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-224+224=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk224 ⟨i.val-224,hh⟩)
#print axioms hcGraphH_range192
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
