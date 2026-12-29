import HCParitySupportHCheck1
import HCParitySupportHCheck2
import HCParitySupportHCheck3
import HCParitySupportHCheck4
import HCParitySupportHCheck5
import HCParitySupportHCheck6
import HCParitySupportHCheck7
import HCParitySupportHCheck8
import HCParitySupportHCheck9
import HCParitySupportHCheck10
import HCParitySupportHCheck11
import HCParitySupportHCheck12
import HCParitySupportHCheck13
import HCParitySupportHCheck14
import HCParitySupportHCheck15
import HCParitySupportHCheck16
import HCParitySupportHCheck17
import HCParitySupportHCheck18
import HCParitySupportHCheck19
import HCParitySupportHCheck20
import HCParitySupportHCheck21
import HCParitySupportHCheck22
import HCParitySupportHCheck23
import HCParitySupportHCheck24
import HCParitySupportHCheck25
import HCParitySupportH64Bench
import HCParitySupportHCheck27
import HCParitySupportHCheck28
import HCParitySupportHCheck29
import HCParitySupportHCheck30
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthAll : ∀ i : Fin HCGraphHCount, ∀ r:Fin 2, HCParityHJointGate i r := by
  intro i r
  have hi : i.val<1873 := i.isLt
  by_cases h0 : i.val<64
  · have h := hcParitysupporthCheck1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+0,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at h
  ·
    by_cases h1 : i.val<128
    · have h := hcParitysupporthCheck2 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+64,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at h
    ·
      by_cases h2 : i.val<192
      · have h := hcParitysupporthCheck3 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+128,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at h
      ·
        by_cases h3 : i.val<256
        · have h := hcParitysupporthCheck4 ⟨i.val-192,by omega⟩ r
          have he : (⟨i.val-192+192,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
          rwa [he] at h
        ·
          by_cases h4 : i.val<320
          · have h := hcParitysupporthCheck5 ⟨i.val-256,by omega⟩ r
            have he : (⟨i.val-256+256,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
            rwa [he] at h
          ·
            by_cases h5 : i.val<384
            · have h := hcParitysupporthCheck6 ⟨i.val-320,by omega⟩ r
              have he : (⟨i.val-320+320,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
              rwa [he] at h
            ·
              by_cases h6 : i.val<448
              · have h := hcParitysupporthCheck7 ⟨i.val-384,by omega⟩ r
                have he : (⟨i.val-384+384,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                rwa [he] at h
              ·
                by_cases h7 : i.val<512
                · have h := hcParitysupporthCheck8 ⟨i.val-448,by omega⟩ r
                  have he : (⟨i.val-448+448,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                  rwa [he] at h
                ·
                  by_cases h8 : i.val<576
                  · have h := hcParitysupporthCheck9 ⟨i.val-512,by omega⟩ r
                    have he : (⟨i.val-512+512,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                    rwa [he] at h
                  ·
                    by_cases h9 : i.val<640
                    · have h := hcParitysupporthCheck10 ⟨i.val-576,by omega⟩ r
                      have he : (⟨i.val-576+576,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                      rwa [he] at h
                    ·
                      by_cases h10 : i.val<704
                      · have h := hcParitysupporthCheck11 ⟨i.val-640,by omega⟩ r
                        have he : (⟨i.val-640+640,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                        rwa [he] at h
                      ·
                        by_cases h11 : i.val<768
                        · have h := hcParitysupporthCheck12 ⟨i.val-704,by omega⟩ r
                          have he : (⟨i.val-704+704,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                          rwa [he] at h
                        ·
                          by_cases h12 : i.val<832
                          · have h := hcParitysupporthCheck13 ⟨i.val-768,by omega⟩ r
                            have he : (⟨i.val-768+768,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                            rwa [he] at h
                          ·
                            by_cases h13 : i.val<896
                            · have h := hcParitysupporthCheck14 ⟨i.val-832,by omega⟩ r
                              have he : (⟨i.val-832+832,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                              rwa [he] at h
                            ·
                              by_cases h14 : i.val<960
                              · have h := hcParitysupporthCheck15 ⟨i.val-896,by omega⟩ r
                                have he : (⟨i.val-896+896,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                rwa [he] at h
                              ·
                                by_cases h15 : i.val<1024
                                · have h := hcParitysupporthCheck16 ⟨i.val-960,by omega⟩ r
                                  have he : (⟨i.val-960+960,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                  rwa [he] at h
                                ·
                                  by_cases h16 : i.val<1088
                                  · have h := hcParitysupporthCheck17 ⟨i.val-1024,by omega⟩ r
                                    have he : (⟨i.val-1024+1024,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                    rwa [he] at h
                                  ·
                                    by_cases h17 : i.val<1152
                                    · have h := hcParitysupporthCheck18 ⟨i.val-1088,by omega⟩ r
                                      have he : (⟨i.val-1088+1088,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                      rwa [he] at h
                                    ·
                                      by_cases h18 : i.val<1216
                                      · have h := hcParitysupporthCheck19 ⟨i.val-1152,by omega⟩ r
                                        have he : (⟨i.val-1152+1152,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                        rwa [he] at h
                                      ·
                                        by_cases h19 : i.val<1280
                                        · have h := hcParitysupporthCheck20 ⟨i.val-1216,by omega⟩ r
                                          have he : (⟨i.val-1216+1216,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                          rwa [he] at h
                                        ·
                                          by_cases h20 : i.val<1344
                                          · have h := hcParitysupporthCheck21 ⟨i.val-1280,by omega⟩ r
                                            have he : (⟨i.val-1280+1280,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                            rwa [he] at h
                                          ·
                                            by_cases h21 : i.val<1408
                                            · have h := hcParitysupporthCheck22 ⟨i.val-1344,by omega⟩ r
                                              have he : (⟨i.val-1344+1344,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                              rwa [he] at h
                                            ·
                                              by_cases h22 : i.val<1472
                                              · have h := hcParitysupporthCheck23 ⟨i.val-1408,by omega⟩ r
                                                have he : (⟨i.val-1408+1408,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                rwa [he] at h
                                              ·
                                                by_cases h23 : i.val<1536
                                                · have h := hcParitysupporthCheck24 ⟨i.val-1472,by omega⟩ r
                                                  have he : (⟨i.val-1472+1472,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                  rwa [he] at h
                                                ·
                                                  by_cases h24 : i.val<1568
                                                  · have h := hcParitysupporthCheck25 ⟨i.val-1536,by omega⟩ r
                                                    have he : (⟨i.val-1536+1536,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                    rwa [he] at h
                                                  ·
                                                    by_cases h25 : i.val<1632
                                                    · have h := hcParitySupportH64_bench ⟨i.val-1568,by omega⟩ r
                                                      have he : (⟨i.val-1568+1568,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                      rwa [he] at h
                                                    ·
                                                      by_cases h26 : i.val<1696
                                                      · have h := hcParitysupporthCheck27 ⟨i.val-1632,by omega⟩ r
                                                        have he : (⟨i.val-1632+1632,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                        rwa [he] at h
                                                      ·
                                                        by_cases h27 : i.val<1760
                                                        · have h := hcParitysupporthCheck28 ⟨i.val-1696,by omega⟩ r
                                                          have he : (⟨i.val-1696+1696,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                          rwa [he] at h
                                                        ·
                                                          by_cases h28 : i.val<1824
                                                          · have h := hcParitysupporthCheck29 ⟨i.val-1760,by omega⟩ r
                                                            have he : (⟨i.val-1760+1760,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                            rwa [he] at h
                                                          ·
                                                            have h := hcParitysupporthCheck30 ⟨i.val-1824,by omega⟩ r
                                                            have he : (⟨i.val-1824+1824,by omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                            rwa [he] at h
#print axioms hcParitysupporthAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
