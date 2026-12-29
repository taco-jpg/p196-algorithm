import HCParitySupportCCheck1
import HCParitySupportCCheck2
import HCParitySupportCCheck3
import HCParitySupportCCheck4
import HCParitySupportCCheck5
import HCParitySupportCCheck6
import HCParitySupportCCheck7
import HCParitySupportCCheck8
import HCParitySupportCCheck9
import HCParitySupportCCheck10
import HCParitySupportCCheck11
import HCParitySupportCCheck12
import HCParitySupportCCheck13
import HCParitySupportCCheck14
import HCParitySupportCCheck15
import HCParitySupportCCheck16
import HCParitySupportCCheck17
import HCParitySupportCCheck18
import HCParitySupportCCheck19
import HCParitySupportCCheck20
import HCParitySupportCCheck21
import HCParitySupportCCheck22
import HCParitySupportCCheck23
import HCParitySupportCCheck24
import HCParitySupportCCheck25
import HCParitySupportCCheck26
import HCParitySupportCCheck27
import HCParitySupportCCheck28
import HCParitySupportCCheck29
import HCParitySupportC64Bench
import HCParitySupportCCheck31
import HCParitySupportCCheck32
import HCParitySupportCCheck33
import HCParitySupportCCheck34
import HCParitySupportCCheck35
import HCParitySupportCCheck36
import HCParitySupportCCheck37
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupportcAll : ∀ i : Fin HCGraphCCount, ∀ r:Fin 2, HCParitySupportCGate i r := by
  intro i r
  have hi : i.val<2331 := i.isLt
  by_cases h0 : i.val<64
  · have h := hcParitysupportcCheck1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+0,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at h
  ·
    by_cases h1 : i.val<128
    · have h := hcParitysupportcCheck2 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+64,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at h
    ·
      by_cases h2 : i.val<192
      · have h := hcParitysupportcCheck3 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+128,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at h
      ·
        by_cases h3 : i.val<256
        · have h := hcParitysupportcCheck4 ⟨i.val-192,by omega⟩ r
          have he : (⟨i.val-192+192,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
          rwa [he] at h
        ·
          by_cases h4 : i.val<320
          · have h := hcParitysupportcCheck5 ⟨i.val-256,by omega⟩ r
            have he : (⟨i.val-256+256,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
            rwa [he] at h
          ·
            by_cases h5 : i.val<384
            · have h := hcParitysupportcCheck6 ⟨i.val-320,by omega⟩ r
              have he : (⟨i.val-320+320,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
              rwa [he] at h
            ·
              by_cases h6 : i.val<448
              · have h := hcParitysupportcCheck7 ⟨i.val-384,by omega⟩ r
                have he : (⟨i.val-384+384,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                rwa [he] at h
              ·
                by_cases h7 : i.val<512
                · have h := hcParitysupportcCheck8 ⟨i.val-448,by omega⟩ r
                  have he : (⟨i.val-448+448,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                  rwa [he] at h
                ·
                  by_cases h8 : i.val<576
                  · have h := hcParitysupportcCheck9 ⟨i.val-512,by omega⟩ r
                    have he : (⟨i.val-512+512,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                    rwa [he] at h
                  ·
                    by_cases h9 : i.val<640
                    · have h := hcParitysupportcCheck10 ⟨i.val-576,by omega⟩ r
                      have he : (⟨i.val-576+576,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                      rwa [he] at h
                    ·
                      by_cases h10 : i.val<704
                      · have h := hcParitysupportcCheck11 ⟨i.val-640,by omega⟩ r
                        have he : (⟨i.val-640+640,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                        rwa [he] at h
                      ·
                        by_cases h11 : i.val<768
                        · have h := hcParitysupportcCheck12 ⟨i.val-704,by omega⟩ r
                          have he : (⟨i.val-704+704,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                          rwa [he] at h
                        ·
                          by_cases h12 : i.val<832
                          · have h := hcParitysupportcCheck13 ⟨i.val-768,by omega⟩ r
                            have he : (⟨i.val-768+768,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                            rwa [he] at h
                          ·
                            by_cases h13 : i.val<896
                            · have h := hcParitysupportcCheck14 ⟨i.val-832,by omega⟩ r
                              have he : (⟨i.val-832+832,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                              rwa [he] at h
                            ·
                              by_cases h14 : i.val<960
                              · have h := hcParitysupportcCheck15 ⟨i.val-896,by omega⟩ r
                                have he : (⟨i.val-896+896,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                rwa [he] at h
                              ·
                                by_cases h15 : i.val<1024
                                · have h := hcParitysupportcCheck16 ⟨i.val-960,by omega⟩ r
                                  have he : (⟨i.val-960+960,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                  rwa [he] at h
                                ·
                                  by_cases h16 : i.val<1088
                                  · have h := hcParitysupportcCheck17 ⟨i.val-1024,by omega⟩ r
                                    have he : (⟨i.val-1024+1024,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                    rwa [he] at h
                                  ·
                                    by_cases h17 : i.val<1152
                                    · have h := hcParitysupportcCheck18 ⟨i.val-1088,by omega⟩ r
                                      have he : (⟨i.val-1088+1088,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                      rwa [he] at h
                                    ·
                                      by_cases h18 : i.val<1216
                                      · have h := hcParitysupportcCheck19 ⟨i.val-1152,by omega⟩ r
                                        have he : (⟨i.val-1152+1152,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                        rwa [he] at h
                                      ·
                                        by_cases h19 : i.val<1280
                                        · have h := hcParitysupportcCheck20 ⟨i.val-1216,by omega⟩ r
                                          have he : (⟨i.val-1216+1216,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                          rwa [he] at h
                                        ·
                                          by_cases h20 : i.val<1344
                                          · have h := hcParitysupportcCheck21 ⟨i.val-1280,by omega⟩ r
                                            have he : (⟨i.val-1280+1280,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                            rwa [he] at h
                                          ·
                                            by_cases h21 : i.val<1408
                                            · have h := hcParitysupportcCheck22 ⟨i.val-1344,by omega⟩ r
                                              have he : (⟨i.val-1344+1344,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                              rwa [he] at h
                                            ·
                                              by_cases h22 : i.val<1472
                                              · have h := hcParitysupportcCheck23 ⟨i.val-1408,by omega⟩ r
                                                have he : (⟨i.val-1408+1408,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                rwa [he] at h
                                              ·
                                                by_cases h23 : i.val<1536
                                                · have h := hcParitysupportcCheck24 ⟨i.val-1472,by omega⟩ r
                                                  have he : (⟨i.val-1472+1472,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                  rwa [he] at h
                                                ·
                                                  by_cases h24 : i.val<1600
                                                  · have h := hcParitysupportcCheck25 ⟨i.val-1536,by omega⟩ r
                                                    have he : (⟨i.val-1536+1536,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                    rwa [he] at h
                                                  ·
                                                    by_cases h25 : i.val<1664
                                                    · have h := hcParitysupportcCheck26 ⟨i.val-1600,by omega⟩ r
                                                      have he : (⟨i.val-1600+1600,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                      rwa [he] at h
                                                    ·
                                                      by_cases h26 : i.val<1728
                                                      · have h := hcParitysupportcCheck27 ⟨i.val-1664,by omega⟩ r
                                                        have he : (⟨i.val-1664+1664,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                        rwa [he] at h
                                                      ·
                                                        by_cases h27 : i.val<1792
                                                        · have h := hcParitysupportcCheck28 ⟨i.val-1728,by omega⟩ r
                                                          have he : (⟨i.val-1728+1728,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                          rwa [he] at h
                                                        ·
                                                          by_cases h28 : i.val<1856
                                                          · have h := hcParitysupportcCheck29 ⟨i.val-1792,by omega⟩ r
                                                            have he : (⟨i.val-1792+1792,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                            rwa [he] at h
                                                          ·
                                                            by_cases h29 : i.val<1920
                                                            · have h := hcParitySupportC64_bench ⟨i.val-1856,by omega⟩ r
                                                              have he : (⟨i.val-1856+1856,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                              rwa [he] at h
                                                            ·
                                                              by_cases h30 : i.val<1984
                                                              · have h := hcParitysupportcCheck31 ⟨i.val-1920,by omega⟩ r
                                                                have he : (⟨i.val-1920+1920,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                                rwa [he] at h
                                                              ·
                                                                by_cases h31 : i.val<2048
                                                                · have h := hcParitysupportcCheck32 ⟨i.val-1984,by omega⟩ r
                                                                  have he : (⟨i.val-1984+1984,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                                  rwa [he] at h
                                                                ·
                                                                  by_cases h32 : i.val<2112
                                                                  · have h := hcParitysupportcCheck33 ⟨i.val-2048,by omega⟩ r
                                                                    have he : (⟨i.val-2048+2048,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                                    rwa [he] at h
                                                                  ·
                                                                    by_cases h33 : i.val<2176
                                                                    · have h := hcParitysupportcCheck34 ⟨i.val-2112,by omega⟩ r
                                                                      have he : (⟨i.val-2112+2112,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                                      rwa [he] at h
                                                                    ·
                                                                      by_cases h34 : i.val<2240
                                                                      · have h := hcParitysupportcCheck35 ⟨i.val-2176,by omega⟩ r
                                                                        have he : (⟨i.val-2176+2176,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                                        rwa [he] at h
                                                                      ·
                                                                        by_cases h35 : i.val<2304
                                                                        · have h := hcParitysupportcCheck36 ⟨i.val-2240,by omega⟩ r
                                                                          have he : (⟨i.val-2240+2240,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                                          rwa [he] at h
                                                                        ·
                                                                          have h := hcParitysupportcCheck37 ⟨i.val-2304,by omega⟩ r
                                                                          have he : (⟨i.val-2304+2304,by omega⟩ : Fin HCGraphCCount)=i := Fin.ext (by dsimp <;> omega)
                                                                          rwa [he] at h
#print axioms hcParitysupportcAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
