import HCPhaseCReachCheck1
import HCPhaseCReachCheck2
import HCPhaseCReachCheck3
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseC_reach_all : ∀ i : Fin HCPhaseCReachCount, HCPhaseCRawReachOK i := by
  intro i
  have hi : i.val<329 := i.isLt
  by_cases h0 : i.val<128
  · have h := hcPhaseC_reach_check1 ⟨i.val-0,by omega⟩
    have he : (⟨i.val-0+0,by omega⟩ : Fin HCPhaseCReachCount)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at h
  ·
    by_cases h1 : i.val<256
    · have h := hcPhaseC_reach_check2 ⟨i.val-128,by omega⟩
      have he : (⟨i.val-128+128,by omega⟩ : Fin HCPhaseCReachCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at h
    ·
      have h := hcPhaseC_reach_check3 ⟨i.val-256,by omega⟩
      have he : (⟨i.val-256+256,by omega⟩ : Fin HCPhaseCReachCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at h
#print axioms hcPhaseC_reach_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
