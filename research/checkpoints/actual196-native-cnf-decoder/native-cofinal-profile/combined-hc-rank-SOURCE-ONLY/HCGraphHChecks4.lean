import HCGraphHData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hcGraphH_check_chunk144 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+144,by change a.val+144<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk144
theorem hcGraphH_check_chunk160 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+160,by change a.val+160<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk160
theorem hcGraphH_check_chunk176 : ∀ (a : Fin 16), let i : Fin HCGraphHCount := ⟨a.val+176,by change a.val+176<1873; have := a.isLt; omega⟩; hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by decide +kernel
#print axioms hcGraphH_check_chunk176
theorem hcGraphH_range144 (i : Fin HCGraphHCount) (hlo : 144≤i.val) (hhi : i.val<192) : hcGraphHReachCheck i ∧ hcGraphHPredCheck i ∧ hcGraphHMaskGate i := by
  by_cases hh144 : i.val<160
  · have hh : i.val-144<16 := by omega
    have he : (⟨(i.val-144)+144,by change (i.val-144)+144<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-144+144=i.val; omega)
    simpa only [he] using (hcGraphH_check_chunk144 ⟨i.val-144,hh⟩)
  ·
    by_cases hh160 : i.val<176
    · have hh : i.val-160<16 := by omega
      have he : (⟨(i.val-160)+160,by change (i.val-160)+160<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-160+160=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk160 ⟨i.val-160,hh⟩)
    ·
      have hh : i.val-176<16 := by omega
      have he : (⟨(i.val-176)+176,by change (i.val-176)+176<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by change i.val-176+176=i.val; omega)
      simpa only [he] using (hcGraphH_check_chunk176 ⟨i.val-176,hh⟩)
#print axioms hcGraphH_range144
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
