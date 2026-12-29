import HCPhaseHReachCheck1
import HCPhaseHReachCheck2
import HCPhaseHReachCheck3
import HCPhaseHReachCheck4
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseH_reach_all : ∀ i : Fin HCPhaseHReachCount, HCPhaseHRawReachOK i := by
  intro i
  have hi : i.val<411 := i.isLt
  by_cases h0 : i.val<128
  · have h := hcPhaseH_reach_check1 ⟨i.val-0,by omega⟩
    have he : (⟨i.val-0+0,by omega⟩ : Fin HCPhaseHReachCount)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at h
  ·
    by_cases h1 : i.val<256
    · have h := hcPhaseH_reach_check2 ⟨i.val-128,by omega⟩
      have he : (⟨i.val-128+128,by omega⟩ : Fin HCPhaseHReachCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at h
    ·
      by_cases h2 : i.val<384
      · have h := hcPhaseH_reach_check3 ⟨i.val-256,by omega⟩
        have he : (⟨i.val-256+256,by omega⟩ : Fin HCPhaseHReachCount)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at h
      ·
        have h := hcPhaseH_reach_check4 ⟨i.val-384,by omega⟩
        have he : (⟨i.val-384+384,by omega⟩ : Fin HCPhaseHReachCount)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at h
#print axioms hcPhaseH_reach_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
