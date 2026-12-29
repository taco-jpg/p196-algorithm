import HybridMixedChecks1
import HybridMixedChecks2
import HybridMixedChecks3
import HybridMixedChecks4
import HybridMixedChecks5
import HybridMixedChecks6
import HybridMixedChecks7
import HybridMixedChecks8
import HybridMixedChecks9
import HybridMixedChecks10
import HybridMixedChecks11
import HybridMixedChecks12
import HybridMixedChecks13
import HybridMixedChecks14
import HybridMixedChecks15
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hybridMixed_check : ∀ (i : Fin HybridMixedCount), hybridMixedReachCheck i ∧ hybridMixedPredCheck i := by
  intro i
  have hbound : i.val<1387 := i.isLt
  by_cases hh0 : i.val<24
  · have hh : i.val-0<24 := by omega
    have he : (⟨(i.val-0)+0,by change (i.val-0)+0<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (hybridMixed_check_chunk0 ⟨i.val-0,hh⟩)
  ·
    by_cases hh24 : i.val<48
    · have hh : i.val-24<24 := by omega
      have he : (⟨(i.val-24)+24,by change (i.val-24)+24<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-24+24=i.val; omega)
      simpa only [he] using (hybridMixed_check_chunk24 ⟨i.val-24,hh⟩)
    ·
      by_cases hh48 : i.val<72
      · have hh : i.val-48<24 := by omega
        have he : (⟨(i.val-48)+48,by change (i.val-48)+48<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-48+48=i.val; omega)
        simpa only [he] using (hybridMixed_check_chunk48 ⟨i.val-48,hh⟩)
      ·
        by_cases hh72 : i.val<96
        · have hh : i.val-72<24 := by omega
          have he : (⟨(i.val-72)+72,by change (i.val-72)+72<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-72+72=i.val; omega)
          simpa only [he] using (hybridMixed_check_chunk72 ⟨i.val-72,hh⟩)
        ·
          by_cases hh96 : i.val<120
          · have hh : i.val-96<24 := by omega
            have he : (⟨(i.val-96)+96,by change (i.val-96)+96<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-96+96=i.val; omega)
            simpa only [he] using (hybridMixed_check_chunk96 ⟨i.val-96,hh⟩)
          ·
            by_cases hh120 : i.val<144
            · have hh : i.val-120<24 := by omega
              have he : (⟨(i.val-120)+120,by change (i.val-120)+120<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-120+120=i.val; omega)
              simpa only [he] using (hybridMixed_check_chunk120 ⟨i.val-120,hh⟩)
            ·
              by_cases hh144 : i.val<168
              · have hh : i.val-144<24 := by omega
                have he : (⟨(i.val-144)+144,by change (i.val-144)+144<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                simpa only [he] using (hybridMixed_check_chunk144 ⟨i.val-144,hh⟩)
              ·
                by_cases hh168 : i.val<192
                · have hh : i.val-168<24 := by omega
                  have he : (⟨(i.val-168)+168,by change (i.val-168)+168<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                  simpa only [he] using (hybridMixed_check_chunk168 ⟨i.val-168,hh⟩)
                ·
                  by_cases hh192 : i.val<216
                  · have hh : i.val-192<24 := by omega
                    have he : (⟨(i.val-192)+192,by change (i.val-192)+192<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                    simpa only [he] using (hybridMixed_check_chunk192 ⟨i.val-192,hh⟩)
                  ·
                    by_cases hh216 : i.val<240
                    · have hh : i.val-216<24 := by omega
                      have he : (⟨(i.val-216)+216,by change (i.val-216)+216<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                      simpa only [he] using (hybridMixed_check_chunk216 ⟨i.val-216,hh⟩)
                    ·
                      by_cases hh240 : i.val<264
                      · have hh : i.val-240<24 := by omega
                        have he : (⟨(i.val-240)+240,by change (i.val-240)+240<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                        simpa only [he] using (hybridMixed_check_chunk240 ⟨i.val-240,hh⟩)
                      ·
                        by_cases hh264 : i.val<288
                        · have hh : i.val-264<24 := by omega
                          have he : (⟨(i.val-264)+264,by change (i.val-264)+264<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-264+264=i.val; omega)
                          simpa only [he] using (hybridMixed_check_chunk264 ⟨i.val-264,hh⟩)
                        ·
                          by_cases hh288 : i.val<312
                          · have hh : i.val-288<24 := by omega
                            have he : (⟨(i.val-288)+288,by change (i.val-288)+288<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-288+288=i.val; omega)
                            simpa only [he] using (hybridMixed_check_chunk288 ⟨i.val-288,hh⟩)
                          ·
                            by_cases hh312 : i.val<336
                            · have hh : i.val-312<24 := by omega
                              have he : (⟨(i.val-312)+312,by change (i.val-312)+312<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-312+312=i.val; omega)
                              simpa only [he] using (hybridMixed_check_chunk312 ⟨i.val-312,hh⟩)
                            ·
                              by_cases hh336 : i.val<360
                              · have hh : i.val-336<24 := by omega
                                have he : (⟨(i.val-336)+336,by change (i.val-336)+336<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-336+336=i.val; omega)
                                simpa only [he] using (hybridMixed_check_chunk336 ⟨i.val-336,hh⟩)
                              ·
                                by_cases hh360 : i.val<384
                                · have hh : i.val-360<24 := by omega
                                  have he : (⟨(i.val-360)+360,by change (i.val-360)+360<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-360+360=i.val; omega)
                                  simpa only [he] using (hybridMixed_check_chunk360 ⟨i.val-360,hh⟩)
                                ·
                                  by_cases hh384 : i.val<408
                                  · have hh : i.val-384<24 := by omega
                                    have he : (⟨(i.val-384)+384,by change (i.val-384)+384<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-384+384=i.val; omega)
                                    simpa only [he] using (hybridMixed_check_chunk384 ⟨i.val-384,hh⟩)
                                  ·
                                    by_cases hh408 : i.val<432
                                    · have hh : i.val-408<24 := by omega
                                      have he : (⟨(i.val-408)+408,by change (i.val-408)+408<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-408+408=i.val; omega)
                                      simpa only [he] using (hybridMixed_check_chunk408 ⟨i.val-408,hh⟩)
                                    ·
                                      by_cases hh432 : i.val<456
                                      · have hh : i.val-432<24 := by omega
                                        have he : (⟨(i.val-432)+432,by change (i.val-432)+432<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-432+432=i.val; omega)
                                        simpa only [he] using (hybridMixed_check_chunk432 ⟨i.val-432,hh⟩)
                                      ·
                                        by_cases hh456 : i.val<480
                                        · have hh : i.val-456<24 := by omega
                                          have he : (⟨(i.val-456)+456,by change (i.val-456)+456<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-456+456=i.val; omega)
                                          simpa only [he] using (hybridMixed_check_chunk456 ⟨i.val-456,hh⟩)
                                        ·
                                          by_cases hh480 : i.val<504
                                          · have hh : i.val-480<24 := by omega
                                            have he : (⟨(i.val-480)+480,by change (i.val-480)+480<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-480+480=i.val; omega)
                                            simpa only [he] using (hybridMixed_check_chunk480 ⟨i.val-480,hh⟩)
                                          ·
                                            by_cases hh504 : i.val<528
                                            · have hh : i.val-504<24 := by omega
                                              have he : (⟨(i.val-504)+504,by change (i.val-504)+504<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-504+504=i.val; omega)
                                              simpa only [he] using (hybridMixed_check_chunk504 ⟨i.val-504,hh⟩)
                                            ·
                                              by_cases hh528 : i.val<552
                                              · have hh : i.val-528<24 := by omega
                                                have he : (⟨(i.val-528)+528,by change (i.val-528)+528<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-528+528=i.val; omega)
                                                simpa only [he] using (hybridMixed_check_chunk528 ⟨i.val-528,hh⟩)
                                              ·
                                                by_cases hh552 : i.val<576
                                                · have hh : i.val-552<24 := by omega
                                                  have he : (⟨(i.val-552)+552,by change (i.val-552)+552<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-552+552=i.val; omega)
                                                  simpa only [he] using (hybridMixed_check_chunk552 ⟨i.val-552,hh⟩)
                                                ·
                                                  by_cases hh576 : i.val<600
                                                  · have hh : i.val-576<24 := by omega
                                                    have he : (⟨(i.val-576)+576,by change (i.val-576)+576<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-576+576=i.val; omega)
                                                    simpa only [he] using (hybridMixed_check_chunk576 ⟨i.val-576,hh⟩)
                                                  ·
                                                    by_cases hh600 : i.val<624
                                                    · have hh : i.val-600<24 := by omega
                                                      have he : (⟨(i.val-600)+600,by change (i.val-600)+600<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-600+600=i.val; omega)
                                                      simpa only [he] using (hybridMixed_check_chunk600 ⟨i.val-600,hh⟩)
                                                    ·
                                                      by_cases hh624 : i.val<648
                                                      · have hh : i.val-624<24 := by omega
                                                        have he : (⟨(i.val-624)+624,by change (i.val-624)+624<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-624+624=i.val; omega)
                                                        simpa only [he] using (hybridMixed_check_chunk624 ⟨i.val-624,hh⟩)
                                                      ·
                                                        by_cases hh648 : i.val<672
                                                        · have hh : i.val-648<24 := by omega
                                                          have he : (⟨(i.val-648)+648,by change (i.val-648)+648<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-648+648=i.val; omega)
                                                          simpa only [he] using (hybridMixed_check_chunk648 ⟨i.val-648,hh⟩)
                                                        ·
                                                          by_cases hh672 : i.val<696
                                                          · have hh : i.val-672<24 := by omega
                                                            have he : (⟨(i.val-672)+672,by change (i.val-672)+672<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-672+672=i.val; omega)
                                                            simpa only [he] using (hybridMixed_check_chunk672 ⟨i.val-672,hh⟩)
                                                          ·
                                                            by_cases hh696 : i.val<720
                                                            · have hh : i.val-696<24 := by omega
                                                              have he : (⟨(i.val-696)+696,by change (i.val-696)+696<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-696+696=i.val; omega)
                                                              simpa only [he] using (hybridMixed_check_chunk696 ⟨i.val-696,hh⟩)
                                                            ·
                                                              by_cases hh720 : i.val<744
                                                              · have hh : i.val-720<24 := by omega
                                                                have he : (⟨(i.val-720)+720,by change (i.val-720)+720<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-720+720=i.val; omega)
                                                                simpa only [he] using (hybridMixed_check_chunk720 ⟨i.val-720,hh⟩)
                                                              ·
                                                                by_cases hh744 : i.val<768
                                                                · have hh : i.val-744<24 := by omega
                                                                  have he : (⟨(i.val-744)+744,by change (i.val-744)+744<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-744+744=i.val; omega)
                                                                  simpa only [he] using (hybridMixed_check_chunk744 ⟨i.val-744,hh⟩)
                                                                ·
                                                                  by_cases hh768 : i.val<792
                                                                  · have hh : i.val-768<24 := by omega
                                                                    have he : (⟨(i.val-768)+768,by change (i.val-768)+768<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-768+768=i.val; omega)
                                                                    simpa only [he] using (hybridMixed_check_chunk768 ⟨i.val-768,hh⟩)
                                                                  ·
                                                                    by_cases hh792 : i.val<816
                                                                    · have hh : i.val-792<24 := by omega
                                                                      have he : (⟨(i.val-792)+792,by change (i.val-792)+792<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-792+792=i.val; omega)
                                                                      simpa only [he] using (hybridMixed_check_chunk792 ⟨i.val-792,hh⟩)
                                                                    ·
                                                                      by_cases hh816 : i.val<840
                                                                      · have hh : i.val-816<24 := by omega
                                                                        have he : (⟨(i.val-816)+816,by change (i.val-816)+816<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-816+816=i.val; omega)
                                                                        simpa only [he] using (hybridMixed_check_chunk816 ⟨i.val-816,hh⟩)
                                                                      ·
                                                                        by_cases hh840 : i.val<864
                                                                        · have hh : i.val-840<24 := by omega
                                                                          have he : (⟨(i.val-840)+840,by change (i.val-840)+840<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-840+840=i.val; omega)
                                                                          simpa only [he] using (hybridMixed_check_chunk840 ⟨i.val-840,hh⟩)
                                                                        ·
                                                                          by_cases hh864 : i.val<888
                                                                          · have hh : i.val-864<24 := by omega
                                                                            have he : (⟨(i.val-864)+864,by change (i.val-864)+864<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-864+864=i.val; omega)
                                                                            simpa only [he] using (hybridMixed_check_chunk864 ⟨i.val-864,hh⟩)
                                                                          ·
                                                                            by_cases hh888 : i.val<912
                                                                            · have hh : i.val-888<24 := by omega
                                                                              have he : (⟨(i.val-888)+888,by change (i.val-888)+888<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-888+888=i.val; omega)
                                                                              simpa only [he] using (hybridMixed_check_chunk888 ⟨i.val-888,hh⟩)
                                                                            ·
                                                                              by_cases hh912 : i.val<936
                                                                              · have hh : i.val-912<24 := by omega
                                                                                have he : (⟨(i.val-912)+912,by change (i.val-912)+912<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-912+912=i.val; omega)
                                                                                simpa only [he] using (hybridMixed_check_chunk912 ⟨i.val-912,hh⟩)
                                                                              ·
                                                                                by_cases hh936 : i.val<960
                                                                                · have hh : i.val-936<24 := by omega
                                                                                  have he : (⟨(i.val-936)+936,by change (i.val-936)+936<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-936+936=i.val; omega)
                                                                                  simpa only [he] using (hybridMixed_check_chunk936 ⟨i.val-936,hh⟩)
                                                                                ·
                                                                                  by_cases hh960 : i.val<984
                                                                                  · have hh : i.val-960<24 := by omega
                                                                                    have he : (⟨(i.val-960)+960,by change (i.val-960)+960<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-960+960=i.val; omega)
                                                                                    simpa only [he] using (hybridMixed_check_chunk960 ⟨i.val-960,hh⟩)
                                                                                  ·
                                                                                    by_cases hh984 : i.val<1008
                                                                                    · have hh : i.val-984<24 := by omega
                                                                                      have he : (⟨(i.val-984)+984,by change (i.val-984)+984<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-984+984=i.val; omega)
                                                                                      simpa only [he] using (hybridMixed_check_chunk984 ⟨i.val-984,hh⟩)
                                                                                    ·
                                                                                      by_cases hh1008 : i.val<1032
                                                                                      · have hh : i.val-1008<24 := by omega
                                                                                        have he : (⟨(i.val-1008)+1008,by change (i.val-1008)+1008<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1008+1008=i.val; omega)
                                                                                        simpa only [he] using (hybridMixed_check_chunk1008 ⟨i.val-1008,hh⟩)
                                                                                      ·
                                                                                        by_cases hh1032 : i.val<1056
                                                                                        · have hh : i.val-1032<24 := by omega
                                                                                          have he : (⟨(i.val-1032)+1032,by change (i.val-1032)+1032<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1032+1032=i.val; omega)
                                                                                          simpa only [he] using (hybridMixed_check_chunk1032 ⟨i.val-1032,hh⟩)
                                                                                        ·
                                                                                          by_cases hh1056 : i.val<1080
                                                                                          · have hh : i.val-1056<24 := by omega
                                                                                            have he : (⟨(i.val-1056)+1056,by change (i.val-1056)+1056<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1056+1056=i.val; omega)
                                                                                            simpa only [he] using (hybridMixed_check_chunk1056 ⟨i.val-1056,hh⟩)
                                                                                          ·
                                                                                            by_cases hh1080 : i.val<1104
                                                                                            · have hh : i.val-1080<24 := by omega
                                                                                              have he : (⟨(i.val-1080)+1080,by change (i.val-1080)+1080<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1080+1080=i.val; omega)
                                                                                              simpa only [he] using (hybridMixed_check_chunk1080 ⟨i.val-1080,hh⟩)
                                                                                            ·
                                                                                              by_cases hh1104 : i.val<1128
                                                                                              · have hh : i.val-1104<24 := by omega
                                                                                                have he : (⟨(i.val-1104)+1104,by change (i.val-1104)+1104<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1104+1104=i.val; omega)
                                                                                                simpa only [he] using (hybridMixed_check_chunk1104 ⟨i.val-1104,hh⟩)
                                                                                              ·
                                                                                                by_cases hh1128 : i.val<1152
                                                                                                · have hh : i.val-1128<24 := by omega
                                                                                                  have he : (⟨(i.val-1128)+1128,by change (i.val-1128)+1128<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1128+1128=i.val; omega)
                                                                                                  simpa only [he] using (hybridMixed_check_chunk1128 ⟨i.val-1128,hh⟩)
                                                                                                ·
                                                                                                  by_cases hh1152 : i.val<1176
                                                                                                  · have hh : i.val-1152<24 := by omega
                                                                                                    have he : (⟨(i.val-1152)+1152,by change (i.val-1152)+1152<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1152+1152=i.val; omega)
                                                                                                    simpa only [he] using (hybridMixed_check_chunk1152 ⟨i.val-1152,hh⟩)
                                                                                                  ·
                                                                                                    by_cases hh1176 : i.val<1200
                                                                                                    · have hh : i.val-1176<24 := by omega
                                                                                                      have he : (⟨(i.val-1176)+1176,by change (i.val-1176)+1176<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1176+1176=i.val; omega)
                                                                                                      simpa only [he] using (hybridMixed_check_chunk1176 ⟨i.val-1176,hh⟩)
                                                                                                    ·
                                                                                                      by_cases hh1200 : i.val<1224
                                                                                                      · have hh : i.val-1200<24 := by omega
                                                                                                        have he : (⟨(i.val-1200)+1200,by change (i.val-1200)+1200<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1200+1200=i.val; omega)
                                                                                                        simpa only [he] using (hybridMixed_check_chunk1200 ⟨i.val-1200,hh⟩)
                                                                                                      ·
                                                                                                        by_cases hh1224 : i.val<1248
                                                                                                        · have hh : i.val-1224<24 := by omega
                                                                                                          have he : (⟨(i.val-1224)+1224,by change (i.val-1224)+1224<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1224+1224=i.val; omega)
                                                                                                          simpa only [he] using (hybridMixed_check_chunk1224 ⟨i.val-1224,hh⟩)
                                                                                                        ·
                                                                                                          by_cases hh1248 : i.val<1272
                                                                                                          · have hh : i.val-1248<24 := by omega
                                                                                                            have he : (⟨(i.val-1248)+1248,by change (i.val-1248)+1248<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1248+1248=i.val; omega)
                                                                                                            simpa only [he] using (hybridMixed_check_chunk1248 ⟨i.val-1248,hh⟩)
                                                                                                          ·
                                                                                                            by_cases hh1272 : i.val<1296
                                                                                                            · have hh : i.val-1272<24 := by omega
                                                                                                              have he : (⟨(i.val-1272)+1272,by change (i.val-1272)+1272<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1272+1272=i.val; omega)
                                                                                                              simpa only [he] using (hybridMixed_check_chunk1272 ⟨i.val-1272,hh⟩)
                                                                                                            ·
                                                                                                              by_cases hh1296 : i.val<1320
                                                                                                              · have hh : i.val-1296<24 := by omega
                                                                                                                have he : (⟨(i.val-1296)+1296,by change (i.val-1296)+1296<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1296+1296=i.val; omega)
                                                                                                                simpa only [he] using (hybridMixed_check_chunk1296 ⟨i.val-1296,hh⟩)
                                                                                                              ·
                                                                                                                by_cases hh1320 : i.val<1344
                                                                                                                · have hh : i.val-1320<24 := by omega
                                                                                                                  have he : (⟨(i.val-1320)+1320,by change (i.val-1320)+1320<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1320+1320=i.val; omega)
                                                                                                                  simpa only [he] using (hybridMixed_check_chunk1320 ⟨i.val-1320,hh⟩)
                                                                                                                ·
                                                                                                                  by_cases hh1344 : i.val<1368
                                                                                                                  · have hh : i.val-1344<24 := by omega
                                                                                                                    have he : (⟨(i.val-1344)+1344,by change (i.val-1344)+1344<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1344+1344=i.val; omega)
                                                                                                                    simpa only [he] using (hybridMixed_check_chunk1344 ⟨i.val-1344,hh⟩)
                                                                                                                  ·
                                                                                                                    have hh : i.val-1368<19 := by omega
                                                                                                                    have he : (⟨(i.val-1368)+1368,by change (i.val-1368)+1368<1387; omega⟩ : Fin HybridMixedCount)=i := Fin.ext (by change i.val-1368+1368=i.val; omega)
                                                                                                                    simpa only [he] using (hybridMixed_check_chunk1368 ⟨i.val-1368,hh⟩)
#print axioms hybridMixed_check
def hybridMixedCert : MixedGraphCert fullProfile compact HybridMixedCount where
  pos := by decide
  node := hybridMixedNode
  parent := hybridMixedParent
  mark := hybridMixedMarked
  pred := hybridMixedPred
  origin := hybridMixed_origin
  reach i := (hybridMixed_check i).1
  cofinal i := (hybridMixed_check i).2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
