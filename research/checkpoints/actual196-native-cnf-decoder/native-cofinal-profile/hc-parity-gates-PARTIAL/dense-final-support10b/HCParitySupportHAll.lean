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
import HCParitySupportHCheck11A
import HCParitySupportHCheck11B
import HCParitySupportHCheck12A
import HCParitySupportHCheck12B
import HCParitySupportHCheck13A
import HCParitySupportHCheck13B
import HCParitySupportHCheck14A
import HCParitySupportHCheck14B
import HCParitySupportHCheck15A
import HCParitySupportHCheck15B
import HCParitySupportHCheck16A
import HCParitySupportHCheck16B
import HCParitySupportHCheck17A
import HCParitySupportHCheck17B
import HCParitySupportHCheck18A
import HCParitySupportHCheck18B
import HCParitySupportHCheck19A
import HCParitySupportHCheck19B
import HCParitySupportHCheck20A
import HCParitySupportHCheck20B
import HCParitySupportHCheck21A
import HCParitySupportHCheck21B
import HCParitySupportHCheck22A
import HCParitySupportHCheck22B
import HCParitySupportHCheck23A
import HCParitySupportHCheck23B
import HCParitySupportHCheck24A
import HCParitySupportHCheck24B
import HCParitySupportHCheck25
import HCParitySupportH64Bench
import HCParitySupportHCheck27A
import HCParitySupportHCheck27B
import HCParitySupportHCheck28A
import HCParitySupportHCheck28B
import HCParitySupportHCheck29A
import HCParitySupportHCheck29B
import HCParitySupportHCheck30A
import HCParitySupportHCheck30B
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 9000000
theorem hcParitysupporthAll : ∀ i : Fin HCGraphHCount, ∀ r : Fin 2, HCParityHJointGate i r := by
  intro i r
  have hi : i.val<1873 := i.isLt
  by_cases h0 : i.val<64
  · have ht := hcParitysupporthCheck1 ⟨i.val-0,by omega⟩ r
    have he : (⟨i.val-0+0,by change i.val-0+0<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
    rwa [he] at ht
  ·
    by_cases h1 : i.val<128
    · have ht := hcParitysupporthCheck2 ⟨i.val-64,by omega⟩ r
      have he : (⟨i.val-64+64,by change i.val-64+64<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
      rwa [he] at ht
    ·
      by_cases h2 : i.val<192
      · have ht := hcParitysupporthCheck3 ⟨i.val-128,by omega⟩ r
        have he : (⟨i.val-128+128,by change i.val-128+128<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
        rwa [he] at ht
      ·
        by_cases h3 : i.val<256
        · have ht := hcParitysupporthCheck4 ⟨i.val-192,by omega⟩ r
          have he : (⟨i.val-192+192,by change i.val-192+192<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
          rwa [he] at ht
        ·
          by_cases h4 : i.val<320
          · have ht := hcParitysupporthCheck5 ⟨i.val-256,by omega⟩ r
            have he : (⟨i.val-256+256,by change i.val-256+256<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
            rwa [he] at ht
          ·
            by_cases h5 : i.val<384
            · have ht := hcParitysupporthCheck6 ⟨i.val-320,by omega⟩ r
              have he : (⟨i.val-320+320,by change i.val-320+320<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
              rwa [he] at ht
            ·
              by_cases h6 : i.val<448
              · have ht := hcParitysupporthCheck7 ⟨i.val-384,by omega⟩ r
                have he : (⟨i.val-384+384,by change i.val-384+384<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                rwa [he] at ht
              ·
                by_cases h7 : i.val<512
                · have ht := hcParitysupporthCheck8 ⟨i.val-448,by omega⟩ r
                  have he : (⟨i.val-448+448,by change i.val-448+448<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                  rwa [he] at ht
                ·
                  by_cases h8 : i.val<576
                  · have ht := hcParitysupporthCheck9 ⟨i.val-512,by omega⟩ r
                    have he : (⟨i.val-512+512,by change i.val-512+512<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                    rwa [he] at ht
                  ·
                    by_cases h9 : i.val<640
                    · have ht := hcParitysupporthCheck10 ⟨i.val-576,by omega⟩ r
                      have he : (⟨i.val-576+576,by change i.val-576+576<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                      rwa [he] at ht
                    ·
                      by_cases h10 : i.val<672
                      · have ht := hcParitysupporthCheck11A ⟨i.val-640,by omega⟩ r
                        have he : (⟨i.val-640+640,by change i.val-640+640<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                        rwa [he] at ht
                      ·
                        by_cases h11 : i.val<704
                        · have ht := hcParitysupporthCheck11B ⟨i.val-672,by omega⟩ r
                          have he : (⟨i.val-672+672,by change i.val-672+672<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                          rwa [he] at ht
                        ·
                          by_cases h12 : i.val<736
                          · have ht := hcParitysupporthCheck12A ⟨i.val-704,by omega⟩ r
                            have he : (⟨i.val-704+704,by change i.val-704+704<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                            rwa [he] at ht
                          ·
                            by_cases h13 : i.val<768
                            · have ht := hcParitysupporthCheck12B ⟨i.val-736,by omega⟩ r
                              have he : (⟨i.val-736+736,by change i.val-736+736<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                              rwa [he] at ht
                            ·
                              by_cases h14 : i.val<800
                              · have ht := hcParitysupporthCheck13A ⟨i.val-768,by omega⟩ r
                                have he : (⟨i.val-768+768,by change i.val-768+768<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                rwa [he] at ht
                              ·
                                by_cases h15 : i.val<832
                                · have ht := hcParitysupporthCheck13B ⟨i.val-800,by omega⟩ r
                                  have he : (⟨i.val-800+800,by change i.val-800+800<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                  rwa [he] at ht
                                ·
                                  by_cases h16 : i.val<864
                                  · have ht := hcParitysupporthCheck14A ⟨i.val-832,by omega⟩ r
                                    have he : (⟨i.val-832+832,by change i.val-832+832<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                    rwa [he] at ht
                                  ·
                                    by_cases h17 : i.val<896
                                    · have ht := hcParitysupporthCheck14B ⟨i.val-864,by omega⟩ r
                                      have he : (⟨i.val-864+864,by change i.val-864+864<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                      rwa [he] at ht
                                    ·
                                      by_cases h18 : i.val<928
                                      · have ht := hcParitysupporthCheck15A ⟨i.val-896,by omega⟩ r
                                        have he : (⟨i.val-896+896,by change i.val-896+896<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                        rwa [he] at ht
                                      ·
                                        by_cases h19 : i.val<960
                                        · have ht := hcParitysupporthCheck15B ⟨i.val-928,by omega⟩ r
                                          have he : (⟨i.val-928+928,by change i.val-928+928<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                          rwa [he] at ht
                                        ·
                                          by_cases h20 : i.val<992
                                          · have ht := hcParitysupporthCheck16A ⟨i.val-960,by omega⟩ r
                                            have he : (⟨i.val-960+960,by change i.val-960+960<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                            rwa [he] at ht
                                          ·
                                            by_cases h21 : i.val<1024
                                            · have ht := hcParitysupporthCheck16B ⟨i.val-992,by omega⟩ r
                                              have he : (⟨i.val-992+992,by change i.val-992+992<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                              rwa [he] at ht
                                            ·
                                              by_cases h22 : i.val<1056
                                              · have ht := hcParitysupporthCheck17A ⟨i.val-1024,by omega⟩ r
                                                have he : (⟨i.val-1024+1024,by change i.val-1024+1024<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                rwa [he] at ht
                                              ·
                                                by_cases h23 : i.val<1088
                                                · have ht := hcParitysupporthCheck17B ⟨i.val-1056,by omega⟩ r
                                                  have he : (⟨i.val-1056+1056,by change i.val-1056+1056<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                  rwa [he] at ht
                                                ·
                                                  by_cases h24 : i.val<1120
                                                  · have ht := hcParitysupporthCheck18A ⟨i.val-1088,by omega⟩ r
                                                    have he : (⟨i.val-1088+1088,by change i.val-1088+1088<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                    rwa [he] at ht
                                                  ·
                                                    by_cases h25 : i.val<1152
                                                    · have ht := hcParitysupporthCheck18B ⟨i.val-1120,by omega⟩ r
                                                      have he : (⟨i.val-1120+1120,by change i.val-1120+1120<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                      rwa [he] at ht
                                                    ·
                                                      by_cases h26 : i.val<1184
                                                      · have ht := hcParitysupporthCheck19A ⟨i.val-1152,by omega⟩ r
                                                        have he : (⟨i.val-1152+1152,by change i.val-1152+1152<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                        rwa [he] at ht
                                                      ·
                                                        by_cases h27 : i.val<1216
                                                        · have ht := hcParitysupporthCheck19B ⟨i.val-1184,by omega⟩ r
                                                          have he : (⟨i.val-1184+1184,by change i.val-1184+1184<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                          rwa [he] at ht
                                                        ·
                                                          by_cases h28 : i.val<1248
                                                          · have ht := hcParitysupporthCheck20A ⟨i.val-1216,by omega⟩ r
                                                            have he : (⟨i.val-1216+1216,by change i.val-1216+1216<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                            rwa [he] at ht
                                                          ·
                                                            by_cases h29 : i.val<1280
                                                            · have ht := hcParitysupporthCheck20B ⟨i.val-1248,by omega⟩ r
                                                              have he : (⟨i.val-1248+1248,by change i.val-1248+1248<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                              rwa [he] at ht
                                                            ·
                                                              by_cases h30 : i.val<1312
                                                              · have ht := hcParitysupporthCheck21A ⟨i.val-1280,by omega⟩ r
                                                                have he : (⟨i.val-1280+1280,by change i.val-1280+1280<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                rwa [he] at ht
                                                              ·
                                                                by_cases h31 : i.val<1344
                                                                · have ht := hcParitysupporthCheck21B ⟨i.val-1312,by omega⟩ r
                                                                  have he : (⟨i.val-1312+1312,by change i.val-1312+1312<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                  rwa [he] at ht
                                                                ·
                                                                  by_cases h32 : i.val<1376
                                                                  · have ht := hcParitysupporthCheck22A ⟨i.val-1344,by omega⟩ r
                                                                    have he : (⟨i.val-1344+1344,by change i.val-1344+1344<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                    rwa [he] at ht
                                                                  ·
                                                                    by_cases h33 : i.val<1408
                                                                    · have ht := hcParitysupporthCheck22B ⟨i.val-1376,by omega⟩ r
                                                                      have he : (⟨i.val-1376+1376,by change i.val-1376+1376<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                      rwa [he] at ht
                                                                    ·
                                                                      by_cases h34 : i.val<1440
                                                                      · have ht := hcParitysupporthCheck23A ⟨i.val-1408,by omega⟩ r
                                                                        have he : (⟨i.val-1408+1408,by change i.val-1408+1408<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                        rwa [he] at ht
                                                                      ·
                                                                        by_cases h35 : i.val<1472
                                                                        · have ht := hcParitysupporthCheck23B ⟨i.val-1440,by omega⟩ r
                                                                          have he : (⟨i.val-1440+1440,by change i.val-1440+1440<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                          rwa [he] at ht
                                                                        ·
                                                                          by_cases h36 : i.val<1504
                                                                          · have ht := hcParitysupporthCheck24A ⟨i.val-1472,by omega⟩ r
                                                                            have he : (⟨i.val-1472+1472,by change i.val-1472+1472<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                            rwa [he] at ht
                                                                          ·
                                                                            by_cases h37 : i.val<1536
                                                                            · have ht := hcParitysupporthCheck24B ⟨i.val-1504,by omega⟩ r
                                                                              have he : (⟨i.val-1504+1504,by change i.val-1504+1504<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                              rwa [he] at ht
                                                                            ·
                                                                              by_cases h38 : i.val<1568
                                                                              · have ht := hcParitysupporthCheck25 ⟨i.val-1536,by omega⟩ r
                                                                                have he : (⟨i.val-1536+1536,by change i.val-1536+1536<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                rwa [he] at ht
                                                                              ·
                                                                                by_cases h39 : i.val<1632
                                                                                · have ht := hcParitySupportH64_bench ⟨i.val-1568,by omega⟩ r
                                                                                  have he : (⟨i.val-1568+1568,by change i.val-1568+1568<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                  rwa [he] at ht
                                                                                ·
                                                                                  by_cases h40 : i.val<1664
                                                                                  · have ht := hcParitysupporthCheck27A ⟨i.val-1632,by omega⟩ r
                                                                                    have he : (⟨i.val-1632+1632,by change i.val-1632+1632<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                    rwa [he] at ht
                                                                                  ·
                                                                                    by_cases h41 : i.val<1696
                                                                                    · have ht := hcParitysupporthCheck27B ⟨i.val-1664,by omega⟩ r
                                                                                      have he : (⟨i.val-1664+1664,by change i.val-1664+1664<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                      rwa [he] at ht
                                                                                    ·
                                                                                      by_cases h42 : i.val<1728
                                                                                      · have ht := hcParitysupporthCheck28A ⟨i.val-1696,by omega⟩ r
                                                                                        have he : (⟨i.val-1696+1696,by change i.val-1696+1696<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                        rwa [he] at ht
                                                                                      ·
                                                                                        by_cases h43 : i.val<1760
                                                                                        · have ht := hcParitysupporthCheck28B ⟨i.val-1728,by omega⟩ r
                                                                                          have he : (⟨i.val-1728+1728,by change i.val-1728+1728<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                          rwa [he] at ht
                                                                                        ·
                                                                                          by_cases h44 : i.val<1792
                                                                                          · have ht := hcParitysupporthCheck29A ⟨i.val-1760,by omega⟩ r
                                                                                            have he : (⟨i.val-1760+1760,by change i.val-1760+1760<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                            rwa [he] at ht
                                                                                          ·
                                                                                            by_cases h45 : i.val<1824
                                                                                            · have ht := hcParitysupporthCheck29B ⟨i.val-1792,by omega⟩ r
                                                                                              have he : (⟨i.val-1792+1792,by change i.val-1792+1792<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                              rwa [he] at ht
                                                                                            ·
                                                                                              by_cases h46 : i.val<1856
                                                                                              · have ht := hcParitysupporthCheck30A ⟨i.val-1824,by omega⟩ r
                                                                                                have he : (⟨i.val-1824+1824,by change i.val-1824+1824<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                                rwa [he] at ht
                                                                                              ·
                                                                                                have ht := hcParitysupporthCheck30B ⟨i.val-1856,by omega⟩ r
                                                                                                have he : (⟨i.val-1856+1856,by change i.val-1856+1856<1873; omega⟩ : Fin HCGraphHCount)=i := Fin.ext (by dsimp <;> omega)
                                                                                                rwa [he] at ht
#print axioms hcParitysupporthAll
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
