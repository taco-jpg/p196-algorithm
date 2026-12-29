import Center2GraphMixedChecks1
import Center2GraphMixedChecks2
import Center2GraphMixedChecks3
import Center2GraphMixedChecks4
import Center2GraphMixedChecks5
import Center2GraphMixedChecks6
import Center2GraphMixedChecks7
import Center2GraphMixedChecks8
import Center2GraphMixedChecks9
import Center2GraphMixedChecks10
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphMixed_check : ∀ (i : Fin Center2GraphMixedCount), center2GraphMixedReachCheck i ∧ center2GraphMixedPredCheck i := by
  intro i
  have hbound : i.val<920 := i.isLt
  by_cases hh0 : i.val<24
  · have hh : i.val-0<24 := by omega
    have he : (⟨(i.val-0)+0,by change (i.val-0)+0<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (center2GraphMixed_check_chunk0 ⟨i.val-0,hh⟩)
  ·
    by_cases hh24 : i.val<48
    · have hh : i.val-24<24 := by omega
      have he : (⟨(i.val-24)+24,by change (i.val-24)+24<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-24+24=i.val; omega)
      simpa only [he] using (center2GraphMixed_check_chunk24 ⟨i.val-24,hh⟩)
    ·
      by_cases hh48 : i.val<72
      · have hh : i.val-48<24 := by omega
        have he : (⟨(i.val-48)+48,by change (i.val-48)+48<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-48+48=i.val; omega)
        simpa only [he] using (center2GraphMixed_check_chunk48 ⟨i.val-48,hh⟩)
      ·
        by_cases hh72 : i.val<96
        · have hh : i.val-72<24 := by omega
          have he : (⟨(i.val-72)+72,by change (i.val-72)+72<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-72+72=i.val; omega)
          simpa only [he] using (center2GraphMixed_check_chunk72 ⟨i.val-72,hh⟩)
        ·
          by_cases hh96 : i.val<120
          · have hh : i.val-96<24 := by omega
            have he : (⟨(i.val-96)+96,by change (i.val-96)+96<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-96+96=i.val; omega)
            simpa only [he] using (center2GraphMixed_check_chunk96 ⟨i.val-96,hh⟩)
          ·
            by_cases hh120 : i.val<144
            · have hh : i.val-120<24 := by omega
              have he : (⟨(i.val-120)+120,by change (i.val-120)+120<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-120+120=i.val; omega)
              simpa only [he] using (center2GraphMixed_check_chunk120 ⟨i.val-120,hh⟩)
            ·
              by_cases hh144 : i.val<168
              · have hh : i.val-144<24 := by omega
                have he : (⟨(i.val-144)+144,by change (i.val-144)+144<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                simpa only [he] using (center2GraphMixed_check_chunk144 ⟨i.val-144,hh⟩)
              ·
                by_cases hh168 : i.val<192
                · have hh : i.val-168<24 := by omega
                  have he : (⟨(i.val-168)+168,by change (i.val-168)+168<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                  simpa only [he] using (center2GraphMixed_check_chunk168 ⟨i.val-168,hh⟩)
                ·
                  by_cases hh192 : i.val<216
                  · have hh : i.val-192<24 := by omega
                    have he : (⟨(i.val-192)+192,by change (i.val-192)+192<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                    simpa only [he] using (center2GraphMixed_check_chunk192 ⟨i.val-192,hh⟩)
                  ·
                    by_cases hh216 : i.val<240
                    · have hh : i.val-216<24 := by omega
                      have he : (⟨(i.val-216)+216,by change (i.val-216)+216<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                      simpa only [he] using (center2GraphMixed_check_chunk216 ⟨i.val-216,hh⟩)
                    ·
                      by_cases hh240 : i.val<264
                      · have hh : i.val-240<24 := by omega
                        have he : (⟨(i.val-240)+240,by change (i.val-240)+240<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                        simpa only [he] using (center2GraphMixed_check_chunk240 ⟨i.val-240,hh⟩)
                      ·
                        by_cases hh264 : i.val<288
                        · have hh : i.val-264<24 := by omega
                          have he : (⟨(i.val-264)+264,by change (i.val-264)+264<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-264+264=i.val; omega)
                          simpa only [he] using (center2GraphMixed_check_chunk264 ⟨i.val-264,hh⟩)
                        ·
                          by_cases hh288 : i.val<312
                          · have hh : i.val-288<24 := by omega
                            have he : (⟨(i.val-288)+288,by change (i.val-288)+288<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-288+288=i.val; omega)
                            simpa only [he] using (center2GraphMixed_check_chunk288 ⟨i.val-288,hh⟩)
                          ·
                            by_cases hh312 : i.val<336
                            · have hh : i.val-312<24 := by omega
                              have he : (⟨(i.val-312)+312,by change (i.val-312)+312<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-312+312=i.val; omega)
                              simpa only [he] using (center2GraphMixed_check_chunk312 ⟨i.val-312,hh⟩)
                            ·
                              by_cases hh336 : i.val<360
                              · have hh : i.val-336<24 := by omega
                                have he : (⟨(i.val-336)+336,by change (i.val-336)+336<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-336+336=i.val; omega)
                                simpa only [he] using (center2GraphMixed_check_chunk336 ⟨i.val-336,hh⟩)
                              ·
                                by_cases hh360 : i.val<384
                                · have hh : i.val-360<24 := by omega
                                  have he : (⟨(i.val-360)+360,by change (i.val-360)+360<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-360+360=i.val; omega)
                                  simpa only [he] using (center2GraphMixed_check_chunk360 ⟨i.val-360,hh⟩)
                                ·
                                  by_cases hh384 : i.val<408
                                  · have hh : i.val-384<24 := by omega
                                    have he : (⟨(i.val-384)+384,by change (i.val-384)+384<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-384+384=i.val; omega)
                                    simpa only [he] using (center2GraphMixed_check_chunk384 ⟨i.val-384,hh⟩)
                                  ·
                                    by_cases hh408 : i.val<432
                                    · have hh : i.val-408<24 := by omega
                                      have he : (⟨(i.val-408)+408,by change (i.val-408)+408<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-408+408=i.val; omega)
                                      simpa only [he] using (center2GraphMixed_check_chunk408 ⟨i.val-408,hh⟩)
                                    ·
                                      by_cases hh432 : i.val<456
                                      · have hh : i.val-432<24 := by omega
                                        have he : (⟨(i.val-432)+432,by change (i.val-432)+432<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-432+432=i.val; omega)
                                        simpa only [he] using (center2GraphMixed_check_chunk432 ⟨i.val-432,hh⟩)
                                      ·
                                        by_cases hh456 : i.val<480
                                        · have hh : i.val-456<24 := by omega
                                          have he : (⟨(i.val-456)+456,by change (i.val-456)+456<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-456+456=i.val; omega)
                                          simpa only [he] using (center2GraphMixed_check_chunk456 ⟨i.val-456,hh⟩)
                                        ·
                                          by_cases hh480 : i.val<504
                                          · have hh : i.val-480<24 := by omega
                                            have he : (⟨(i.val-480)+480,by change (i.val-480)+480<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-480+480=i.val; omega)
                                            simpa only [he] using (center2GraphMixed_check_chunk480 ⟨i.val-480,hh⟩)
                                          ·
                                            by_cases hh504 : i.val<528
                                            · have hh : i.val-504<24 := by omega
                                              have he : (⟨(i.val-504)+504,by change (i.val-504)+504<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-504+504=i.val; omega)
                                              simpa only [he] using (center2GraphMixed_check_chunk504 ⟨i.val-504,hh⟩)
                                            ·
                                              by_cases hh528 : i.val<552
                                              · have hh : i.val-528<24 := by omega
                                                have he : (⟨(i.val-528)+528,by change (i.val-528)+528<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-528+528=i.val; omega)
                                                simpa only [he] using (center2GraphMixed_check_chunk528 ⟨i.val-528,hh⟩)
                                              ·
                                                by_cases hh552 : i.val<576
                                                · have hh : i.val-552<24 := by omega
                                                  have he : (⟨(i.val-552)+552,by change (i.val-552)+552<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-552+552=i.val; omega)
                                                  simpa only [he] using (center2GraphMixed_check_chunk552 ⟨i.val-552,hh⟩)
                                                ·
                                                  by_cases hh576 : i.val<600
                                                  · have hh : i.val-576<24 := by omega
                                                    have he : (⟨(i.val-576)+576,by change (i.val-576)+576<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-576+576=i.val; omega)
                                                    simpa only [he] using (center2GraphMixed_check_chunk576 ⟨i.val-576,hh⟩)
                                                  ·
                                                    by_cases hh600 : i.val<624
                                                    · have hh : i.val-600<24 := by omega
                                                      have he : (⟨(i.val-600)+600,by change (i.val-600)+600<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-600+600=i.val; omega)
                                                      simpa only [he] using (center2GraphMixed_check_chunk600 ⟨i.val-600,hh⟩)
                                                    ·
                                                      by_cases hh624 : i.val<648
                                                      · have hh : i.val-624<24 := by omega
                                                        have he : (⟨(i.val-624)+624,by change (i.val-624)+624<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-624+624=i.val; omega)
                                                        simpa only [he] using (center2GraphMixed_check_chunk624 ⟨i.val-624,hh⟩)
                                                      ·
                                                        by_cases hh648 : i.val<672
                                                        · have hh : i.val-648<24 := by omega
                                                          have he : (⟨(i.val-648)+648,by change (i.val-648)+648<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-648+648=i.val; omega)
                                                          simpa only [he] using (center2GraphMixed_check_chunk648 ⟨i.val-648,hh⟩)
                                                        ·
                                                          by_cases hh672 : i.val<696
                                                          · have hh : i.val-672<24 := by omega
                                                            have he : (⟨(i.val-672)+672,by change (i.val-672)+672<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-672+672=i.val; omega)
                                                            simpa only [he] using (center2GraphMixed_check_chunk672 ⟨i.val-672,hh⟩)
                                                          ·
                                                            by_cases hh696 : i.val<720
                                                            · have hh : i.val-696<24 := by omega
                                                              have he : (⟨(i.val-696)+696,by change (i.val-696)+696<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-696+696=i.val; omega)
                                                              simpa only [he] using (center2GraphMixed_check_chunk696 ⟨i.val-696,hh⟩)
                                                            ·
                                                              by_cases hh720 : i.val<744
                                                              · have hh : i.val-720<24 := by omega
                                                                have he : (⟨(i.val-720)+720,by change (i.val-720)+720<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-720+720=i.val; omega)
                                                                simpa only [he] using (center2GraphMixed_check_chunk720 ⟨i.val-720,hh⟩)
                                                              ·
                                                                by_cases hh744 : i.val<768
                                                                · have hh : i.val-744<24 := by omega
                                                                  have he : (⟨(i.val-744)+744,by change (i.val-744)+744<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-744+744=i.val; omega)
                                                                  simpa only [he] using (center2GraphMixed_check_chunk744 ⟨i.val-744,hh⟩)
                                                                ·
                                                                  by_cases hh768 : i.val<792
                                                                  · have hh : i.val-768<24 := by omega
                                                                    have he : (⟨(i.val-768)+768,by change (i.val-768)+768<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-768+768=i.val; omega)
                                                                    simpa only [he] using (center2GraphMixed_check_chunk768 ⟨i.val-768,hh⟩)
                                                                  ·
                                                                    by_cases hh792 : i.val<816
                                                                    · have hh : i.val-792<24 := by omega
                                                                      have he : (⟨(i.val-792)+792,by change (i.val-792)+792<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-792+792=i.val; omega)
                                                                      simpa only [he] using (center2GraphMixed_check_chunk792 ⟨i.val-792,hh⟩)
                                                                    ·
                                                                      by_cases hh816 : i.val<840
                                                                      · have hh : i.val-816<24 := by omega
                                                                        have he : (⟨(i.val-816)+816,by change (i.val-816)+816<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-816+816=i.val; omega)
                                                                        simpa only [he] using (center2GraphMixed_check_chunk816 ⟨i.val-816,hh⟩)
                                                                      ·
                                                                        by_cases hh840 : i.val<864
                                                                        · have hh : i.val-840<24 := by omega
                                                                          have he : (⟨(i.val-840)+840,by change (i.val-840)+840<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-840+840=i.val; omega)
                                                                          simpa only [he] using (center2GraphMixed_check_chunk840 ⟨i.val-840,hh⟩)
                                                                        ·
                                                                          by_cases hh864 : i.val<888
                                                                          · have hh : i.val-864<24 := by omega
                                                                            have he : (⟨(i.val-864)+864,by change (i.val-864)+864<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-864+864=i.val; omega)
                                                                            simpa only [he] using (center2GraphMixed_check_chunk864 ⟨i.val-864,hh⟩)
                                                                          ·
                                                                            by_cases hh888 : i.val<912
                                                                            · have hh : i.val-888<24 := by omega
                                                                              have he : (⟨(i.val-888)+888,by change (i.val-888)+888<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-888+888=i.val; omega)
                                                                              simpa only [he] using (center2GraphMixed_check_chunk888 ⟨i.val-888,hh⟩)
                                                                            ·
                                                                              have hh : i.val-912<8 := by omega
                                                                              have he : (⟨(i.val-912)+912,by change (i.val-912)+912<920; omega⟩ : Fin Center2GraphMixedCount)=i := Fin.ext (by change i.val-912+912=i.val; omega)
                                                                              simpa only [he] using (center2GraphMixed_check_chunk912 ⟨i.val-912,hh⟩)
#print axioms center2GraphMixed_check
def center2GraphMixedCert : MixedGraphCert center2Profile compact Center2GraphMixedCount where
  pos := by decide
  node := center2GraphMixedNode
  parent := center2GraphMixedParent
  mark := center2GraphMixedMarked
  pred := center2GraphMixedPred
  origin := center2GraphMixed_origin
  reach i := (center2GraphMixed_check i).1
  cofinal i := (center2GraphMixed_check i).2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
