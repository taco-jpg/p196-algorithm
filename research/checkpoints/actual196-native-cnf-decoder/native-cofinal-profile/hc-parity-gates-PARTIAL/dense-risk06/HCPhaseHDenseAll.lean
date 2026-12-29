import HCPhaseHDenseCheck1
import HCPhaseHDenseCheck2
import HCPhaseHDenseCheck3
import HCPhaseHDenseCheck4
import HCPhaseHDenseCheck5
import HCPhaseHDenseCheck6
import HCPhaseHDenseCheck7
import HCPhaseHDenseCheck8
import HCPhaseHDenseCheck9
import HCPhaseHDenseCheck10
import HCPhaseHDenseCheck11
import HCPhaseHDenseCheck12
import HCPhaseHDenseCheck13
import HCPhaseHDenseCheck14
import HCPhaseHDenseCheck15
import HCPhaseHDenseCheck16
import HCPhaseHDenseCheck17
import HCPhaseHDenseCheck18
import HCPhaseHDenseCheck19
import HCPhaseHDenseCheck20
import HCPhaseHDenseCheck21
import HCPhaseHDenseCheck22
import HCPhaseHDenseCheck23
import HCPhaseHDenseCheck24
import HCPhaseHDenseCheck25
import HCPhaseHDenseCheck26
import HCPhaseHDenseCheck27
import HCPhaseHDenseCheck28
import HCPhaseHDenseCheck29
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcPhaseH_dense_all : ∀ i : Fin HCPhaseHDenseCount, HCPhaseHRawDenseOK i := by
  intro i
  have hi : i.val<3605 := i.isLt
  by_cases h0 : i.val<128
  · have h := hcPhaseH_dense_check1 ⟨i.val-0,by omega⟩
    have he : (⟨i.val-0+0,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at h
  ·
    by_cases h1 : i.val<256
    · have h := hcPhaseH_dense_check2 ⟨i.val-128,by omega⟩
      have he : (⟨i.val-128+128,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at h
    ·
      by_cases h2 : i.val<384
      · have h := hcPhaseH_dense_check3 ⟨i.val-256,by omega⟩
        have he : (⟨i.val-256+256,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at h
      ·
        by_cases h3 : i.val<512
        · have h := hcPhaseH_dense_check4 ⟨i.val-384,by omega⟩
          have he : (⟨i.val-384+384,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
          rwa [he] at h
        ·
          by_cases h4 : i.val<640
          · have h := hcPhaseH_dense_check5 ⟨i.val-512,by omega⟩
            have he : (⟨i.val-512+512,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
            rwa [he] at h
          ·
            by_cases h5 : i.val<768
            · have h := hcPhaseH_dense_check6 ⟨i.val-640,by omega⟩
              have he : (⟨i.val-640+640,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
              rwa [he] at h
            ·
              by_cases h6 : i.val<896
              · have h := hcPhaseH_dense_check7 ⟨i.val-768,by omega⟩
                have he : (⟨i.val-768+768,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                rwa [he] at h
              ·
                by_cases h7 : i.val<1024
                · have h := hcPhaseH_dense_check8 ⟨i.val-896,by omega⟩
                  have he : (⟨i.val-896+896,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                  rwa [he] at h
                ·
                  by_cases h8 : i.val<1152
                  · have h := hcPhaseH_dense_check9 ⟨i.val-1024,by omega⟩
                    have he : (⟨i.val-1024+1024,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                    rwa [he] at h
                  ·
                    by_cases h9 : i.val<1280
                    · have h := hcPhaseH_dense_check10 ⟨i.val-1152,by omega⟩
                      have he : (⟨i.val-1152+1152,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                      rwa [he] at h
                    ·
                      by_cases h10 : i.val<1408
                      · have h := hcPhaseH_dense_check11 ⟨i.val-1280,by omega⟩
                        have he : (⟨i.val-1280+1280,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                        rwa [he] at h
                      ·
                        by_cases h11 : i.val<1536
                        · have h := hcPhaseH_dense_check12 ⟨i.val-1408,by omega⟩
                          have he : (⟨i.val-1408+1408,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                          rwa [he] at h
                        ·
                          by_cases h12 : i.val<1664
                          · have h := hcPhaseH_dense_check13 ⟨i.val-1536,by omega⟩
                            have he : (⟨i.val-1536+1536,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                            rwa [he] at h
                          ·
                            by_cases h13 : i.val<1792
                            · have h := hcPhaseH_dense_check14 ⟨i.val-1664,by omega⟩
                              have he : (⟨i.val-1664+1664,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                              rwa [he] at h
                            ·
                              by_cases h14 : i.val<1920
                              · have h := hcPhaseH_dense_check15 ⟨i.val-1792,by omega⟩
                                have he : (⟨i.val-1792+1792,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                rwa [he] at h
                              ·
                                by_cases h15 : i.val<2048
                                · have h := hcPhaseH_dense_check16 ⟨i.val-1920,by omega⟩
                                  have he : (⟨i.val-1920+1920,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                  rwa [he] at h
                                ·
                                  by_cases h16 : i.val<2176
                                  · have h := hcPhaseH_dense_check17 ⟨i.val-2048,by omega⟩
                                    have he : (⟨i.val-2048+2048,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                    rwa [he] at h
                                  ·
                                    by_cases h17 : i.val<2304
                                    · have h := hcPhaseH_dense_check18 ⟨i.val-2176,by omega⟩
                                      have he : (⟨i.val-2176+2176,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                      rwa [he] at h
                                    ·
                                      by_cases h18 : i.val<2432
                                      · have h := hcPhaseH_dense_check19 ⟨i.val-2304,by omega⟩
                                        have he : (⟨i.val-2304+2304,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                        rwa [he] at h
                                      ·
                                        by_cases h19 : i.val<2560
                                        · have h := hcPhaseH_dense_check20 ⟨i.val-2432,by omega⟩
                                          have he : (⟨i.val-2432+2432,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                          rwa [he] at h
                                        ·
                                          by_cases h20 : i.val<2688
                                          · have h := hcPhaseH_dense_check21 ⟨i.val-2560,by omega⟩
                                            have he : (⟨i.val-2560+2560,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                            rwa [he] at h
                                          ·
                                            by_cases h21 : i.val<2816
                                            · have h := hcPhaseH_dense_check22 ⟨i.val-2688,by omega⟩
                                              have he : (⟨i.val-2688+2688,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                              rwa [he] at h
                                            ·
                                              by_cases h22 : i.val<2944
                                              · have h := hcPhaseH_dense_check23 ⟨i.val-2816,by omega⟩
                                                have he : (⟨i.val-2816+2816,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                                rwa [he] at h
                                              ·
                                                by_cases h23 : i.val<3072
                                                · have h := hcPhaseH_dense_check24 ⟨i.val-2944,by omega⟩
                                                  have he : (⟨i.val-2944+2944,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                                  rwa [he] at h
                                                ·
                                                  by_cases h24 : i.val<3200
                                                  · have h := hcPhaseH_dense_check25 ⟨i.val-3072,by omega⟩
                                                    have he : (⟨i.val-3072+3072,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                                    rwa [he] at h
                                                  ·
                                                    by_cases h25 : i.val<3328
                                                    · have h := hcPhaseH_dense_check26 ⟨i.val-3200,by omega⟩
                                                      have he : (⟨i.val-3200+3200,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                                      rwa [he] at h
                                                    ·
                                                      by_cases h26 : i.val<3456
                                                      · have h := hcPhaseH_dense_check27 ⟨i.val-3328,by omega⟩
                                                        have he : (⟨i.val-3328+3328,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                                        rwa [he] at h
                                                      ·
                                                        by_cases h27 : i.val<3584
                                                        · have h := hcPhaseH_dense_check28 ⟨i.val-3456,by omega⟩
                                                          have he : (⟨i.val-3456+3456,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                                          rwa [he] at h
                                                        ·
                                                          have h := hcPhaseH_dense_check29 ⟨i.val-3584,by omega⟩
                                                          have he : (⟨i.val-3584+3584,by omega⟩ : Fin HCPhaseHDenseCount)=i := Fin.ext (by dsimp <;> omega)
                                                          rwa [he] at h
#print axioms hcPhaseH_dense_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
