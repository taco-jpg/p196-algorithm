import HCPhaseHArcBench
import HCPhaseHArcCheck1
import HCPhaseHArcCheck2
import HCPhaseHArcCheck3
import HCPhaseHArcCheck4
import HCPhaseHArcCheck5
import HCPhaseHArcCheck6
import HCPhaseHArcCheck7
import HCPhaseHArcCheck8
import HCPhaseHArcCheck9
import HCPhaseHArcCheck10
import HCPhaseHArcCheck11
import HCPhaseHArcCheck12
import HCPhaseHArcCheck13
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseH_arc_all : ∀ i : Fin HCPhaseHArcCount, HCPhaseHNewArcOK i := by
  intro i
  have hi : i.val<810 := i.isLt
  by_cases h0 : i.val<32
  · have h := hcPhaseH_arc_benchmark ⟨i.val-0,by omega⟩
    have he : (⟨i.val-0+0,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
    rwa [he] at h
  ·
    by_cases h1 : i.val<96
    · have h := hcPhaseH_arc_chunk32 ⟨i.val-32,by omega⟩
      have he : (⟨i.val-32+32,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
      rwa [he] at h
    ·
      by_cases h2 : i.val<160
      · have h := hcPhaseH_arc_chunk96 ⟨i.val-96,by omega⟩
        have he : (⟨i.val-96+96,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
        rwa [he] at h
      ·
        by_cases h3 : i.val<224
        · have h := hcPhaseH_arc_chunk160 ⟨i.val-160,by omega⟩
          have he : (⟨i.val-160+160,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
          rwa [he] at h
        ·
          by_cases h4 : i.val<288
          · have h := hcPhaseH_arc_chunk224 ⟨i.val-224,by omega⟩
            have he : (⟨i.val-224+224,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
            rwa [he] at h
          ·
            by_cases h5 : i.val<352
            · have h := hcPhaseH_arc_chunk288 ⟨i.val-288,by omega⟩
              have he : (⟨i.val-288+288,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
              rwa [he] at h
            ·
              by_cases h6 : i.val<416
              · have h := hcPhaseH_arc_chunk352 ⟨i.val-352,by omega⟩
                have he : (⟨i.val-352+352,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
                rwa [he] at h
              ·
                by_cases h7 : i.val<480
                · have h := hcPhaseH_arc_chunk416 ⟨i.val-416,by omega⟩
                  have he : (⟨i.val-416+416,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
                  rwa [he] at h
                ·
                  by_cases h8 : i.val<544
                  · have h := hcPhaseH_arc_chunk480 ⟨i.val-480,by omega⟩
                    have he : (⟨i.val-480+480,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
                    rwa [he] at h
                  ·
                    by_cases h9 : i.val<608
                    · have h := hcPhaseH_arc_chunk544 ⟨i.val-544,by omega⟩
                      have he : (⟨i.val-544+544,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
                      rwa [he] at h
                    ·
                      by_cases h10 : i.val<672
                      · have h := hcPhaseH_arc_chunk608 ⟨i.val-608,by omega⟩
                        have he : (⟨i.val-608+608,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
                        rwa [he] at h
                      ·
                        by_cases h11 : i.val<736
                        · have h := hcPhaseH_arc_chunk672 ⟨i.val-672,by omega⟩
                          have he : (⟨i.val-672+672,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
                          rwa [he] at h
                        ·
                          by_cases h12 : i.val<800
                          · have h := hcPhaseH_arc_chunk736 ⟨i.val-736,by omega⟩
                            have he : (⟨i.val-736+736,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
                            rwa [he] at h
                          ·
                            have h := hcPhaseH_arc_chunk800 ⟨i.val-800,by omega⟩
                            have he : (⟨i.val-800+800,by omega⟩ : Fin HCPhaseHArcCount)=i := Fin.ext (by dsimp; omega)
                            rwa [he] at h
#print axioms hcPhaseH_arc_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
