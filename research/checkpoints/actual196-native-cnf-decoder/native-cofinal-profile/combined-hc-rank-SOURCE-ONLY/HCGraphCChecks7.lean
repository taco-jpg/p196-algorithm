import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk288 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+288,by change a.val+288<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk288
theorem hcGraphC_check_chunk304 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+304,by change a.val+304<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk304
theorem hcGraphC_check_chunk320 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+320,by change a.val+320<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk320
theorem hcGraphC_range288 (i : Fin HCGraphCCount) (hlo : 288≤i.val) (hhi : i.val<336) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh288 : i.val<304
  · have hh : i.val-288<16 := by omega
    have he : (⟨(i.val-288)+288,by change (i.val-288)+288<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-288+288=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk288 ⟨i.val-288,hh⟩)
  ·
    by_cases hh304 : i.val<320
    · have hh : i.val-304<16 := by omega
      have he : (⟨(i.val-304)+304,by change (i.val-304)+304<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-304+304=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk304 ⟨i.val-304,hh⟩)
    ·
      have hh : i.val-320<16 := by omega
      have he : (⟨(i.val-320)+320,by change (i.val-320)+320<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-320+320=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk320 ⟨i.val-320,hh⟩)
#print axioms hcGraphC_range288
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
