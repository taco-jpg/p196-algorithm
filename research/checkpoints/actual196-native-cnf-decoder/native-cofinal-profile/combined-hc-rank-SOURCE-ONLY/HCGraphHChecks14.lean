import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk624 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+624,by change a.val+624<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk624
theorem hcGraphH_check_chunk640 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+640,by change a.val+640<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk640
theorem hcGraphH_check_chunk656 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+656,by change a.val+656<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk656
theorem hcGraphH_range624 (i : Fin HCGraphHCount) (hlo : 624≤i.val) (hhi : i.val<672) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh624 : i.val<640
  · have hh : i.val-624<16 := by omega
    have he : (⟨(i.val-624)+624,by change (i.val-624)+624<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-624+624=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk624 ⟨i.val-624,hh⟩)
  ·
    by_cases hh640 : i.val<656
    · have hh : i.val-640<16 := by omega
      have he : (⟨(i.val-640)+640,by change (i.val-640)+640<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-640+640=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk640 ⟨i.val-640,hh⟩)
    ·
      have hh : i.val-656<16 := by omega
      have he : (⟨(i.val-656)+656,by change (i.val-656)+656<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-656+656=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk656 ⟨i.val-656,hh⟩)
#print axioms hcGraphH_range624
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
