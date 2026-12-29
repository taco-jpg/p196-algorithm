import HCGraphCData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphC_check_chunk768 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+768,by change a.val+768<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk768
theorem hcGraphC_check_chunk784 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+784,by change a.val+784<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk784
theorem hcGraphC_check_chunk800 : ∀ (a : Fin 16), let i : Fin HCGraphCCount := ⟨a.val+800,by change a.val+800<2331; have := a.isLt; omega⟩; hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by decide +kernel
#print axioms hcGraphC_check_chunk800
theorem hcGraphC_range768 (i : Fin HCGraphCCount) (hlo : 768≤i.val) (hhi : i.val<816) : hcGraphCReachCheck i ∧ hcGraphCPredCheck i ∧ hcGraphCMaskGate i := by
  by_cases hh768 : i.val<784
  · have hh : i.val-768<16 := by omega
    have he : (⟨(i.val-768)+768,by change (i.val-768)+768<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-768+768=i.val; omega)
    simpa only [he] using (hcGraphC_check_chunk768 ⟨i.val-768,hh⟩)
  ·
    by_cases hh784 : i.val<800
    · have hh : i.val-784<16 := by omega
      have he : (⟨(i.val-784)+784,by change (i.val-784)+784<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-784+784=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk784 ⟨i.val-784,hh⟩)
    ·
      have hh : i.val-800<16 := by omega
      have he : (⟨(i.val-800)+800,by change (i.val-800)+800<2331; omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by change i.val-800+800=i.val; omega)
      simpa only [he] using (hcGraphC_check_chunk800 ⟨i.val-800,hh⟩)
#print axioms hcGraphC_range768
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
