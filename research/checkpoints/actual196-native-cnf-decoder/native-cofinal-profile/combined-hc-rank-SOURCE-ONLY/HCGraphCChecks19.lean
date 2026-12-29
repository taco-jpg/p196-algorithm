import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk864 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+864,by change a.val+864<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk864
theorem hcGraphC_check_chunk880 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+880,by change a.val+880<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk880
theorem hcGraphC_check_chunk896 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+896,by change a.val+896<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk896
theorem hcGraphC_range864 (i : Fin HCGraphCCount) (hlo : 864≤i.val) (hhi : i.val<912) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh864 : i.val<880
  · have hh : i.val-864<16 := by omega
    have he : (⟨(i.val-864)+864,by change (i.val-864)+864<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-864+864=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk864 ⟨i.val-864,hh⟩)
  ·
    by_cases hh880 : i.val<896
    · have hh : i.val-880<16 := by omega
      have he : (⟨(i.val-880)+880,by change (i.val-880)+880<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-880+880=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk880 ⟨i.val-880,hh⟩)
    ·
      have hh : i.val-896<16 := by omega
      have he : (⟨(i.val-896)+896,by change (i.val-896)+896<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-896+896=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk896 ⟨i.val-896,hh⟩)
#print axioms hcGraphC_range864
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
