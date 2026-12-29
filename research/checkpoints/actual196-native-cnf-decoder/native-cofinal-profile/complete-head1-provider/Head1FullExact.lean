import Head1FullRawExactChecks1
import Head1FullRawExactChecks2
import Head1FullRawExactChecks3
import Head1FullRawExactChecks4
import Head1FullRawExactChecks5
import Head1FullRawExactChecks6
import Head1FullRawExactChecks7
import Head1FullRawExactChecks8
import Head1FullMapStepChecks1
import Head1FullMapStepChecks2
import Head1FullMapStepChecks3
import Head1FullFinalExactChecks1
import Head1FullFinalExactChecks2
import Head1FullFinalExactChecks3
import Head1FullFinalExactChecks4
import Head1FullFinalExactChecks5
import Head1FullFinalExactChecks6
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_raw_exact : ∀ (i : Fin 245) (q : Fin 19), fullHeadRawRows (fullHeadRaw.step i q.val)=canonicalHeadMove (fullHeadRawRows i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<8
  · have hh : i.val-0<8 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (full_raw_exact_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh8 : i.val<16
    · have hh : i.val-8<8 := by omega
      have he : (⟨(i.val-8)+8,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-8+8=i.val; omega)
      simpa only [he] using (full_raw_exact_chunk8 ⟨i.val-8,hh⟩ q)
    ·
      by_cases hh16 : i.val<24
      · have hh : i.val-16<8 := by omega
        have he : (⟨(i.val-16)+16,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-16+16=i.val; omega)
        simpa only [he] using (full_raw_exact_chunk16 ⟨i.val-16,hh⟩ q)
      ·
        by_cases hh24 : i.val<32
        · have hh : i.val-24<8 := by omega
          have he : (⟨(i.val-24)+24,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-24+24=i.val; omega)
          simpa only [he] using (full_raw_exact_chunk24 ⟨i.val-24,hh⟩ q)
        ·
          by_cases hh32 : i.val<40
          · have hh : i.val-32<8 := by omega
            have he : (⟨(i.val-32)+32,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-32+32=i.val; omega)
            simpa only [he] using (full_raw_exact_chunk32 ⟨i.val-32,hh⟩ q)
          ·
            by_cases hh40 : i.val<48
            · have hh : i.val-40<8 := by omega
              have he : (⟨(i.val-40)+40,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-40+40=i.val; omega)
              simpa only [he] using (full_raw_exact_chunk40 ⟨i.val-40,hh⟩ q)
            ·
              by_cases hh48 : i.val<56
              · have hh : i.val-48<8 := by omega
                have he : (⟨(i.val-48)+48,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-48+48=i.val; omega)
                simpa only [he] using (full_raw_exact_chunk48 ⟨i.val-48,hh⟩ q)
              ·
                by_cases hh56 : i.val<64
                · have hh : i.val-56<8 := by omega
                  have he : (⟨(i.val-56)+56,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-56+56=i.val; omega)
                  simpa only [he] using (full_raw_exact_chunk56 ⟨i.val-56,hh⟩ q)
                ·
                  by_cases hh64 : i.val<72
                  · have hh : i.val-64<8 := by omega
                    have he : (⟨(i.val-64)+64,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-64+64=i.val; omega)
                    simpa only [he] using (full_raw_exact_chunk64 ⟨i.val-64,hh⟩ q)
                  ·
                    by_cases hh72 : i.val<80
                    · have hh : i.val-72<8 := by omega
                      have he : (⟨(i.val-72)+72,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-72+72=i.val; omega)
                      simpa only [he] using (full_raw_exact_chunk72 ⟨i.val-72,hh⟩ q)
                    ·
                      by_cases hh80 : i.val<88
                      · have hh : i.val-80<8 := by omega
                        have he : (⟨(i.val-80)+80,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-80+80=i.val; omega)
                        simpa only [he] using (full_raw_exact_chunk80 ⟨i.val-80,hh⟩ q)
                      ·
                        by_cases hh88 : i.val<96
                        · have hh : i.val-88<8 := by omega
                          have he : (⟨(i.val-88)+88,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-88+88=i.val; omega)
                          simpa only [he] using (full_raw_exact_chunk88 ⟨i.val-88,hh⟩ q)
                        ·
                          by_cases hh96 : i.val<104
                          · have hh : i.val-96<8 := by omega
                            have he : (⟨(i.val-96)+96,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-96+96=i.val; omega)
                            simpa only [he] using (full_raw_exact_chunk96 ⟨i.val-96,hh⟩ q)
                          ·
                            by_cases hh104 : i.val<112
                            · have hh : i.val-104<8 := by omega
                              have he : (⟨(i.val-104)+104,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-104+104=i.val; omega)
                              simpa only [he] using (full_raw_exact_chunk104 ⟨i.val-104,hh⟩ q)
                            ·
                              by_cases hh112 : i.val<120
                              · have hh : i.val-112<8 := by omega
                                have he : (⟨(i.val-112)+112,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-112+112=i.val; omega)
                                simpa only [he] using (full_raw_exact_chunk112 ⟨i.val-112,hh⟩ q)
                              ·
                                by_cases hh120 : i.val<128
                                · have hh : i.val-120<8 := by omega
                                  have he : (⟨(i.val-120)+120,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                                  simpa only [he] using (full_raw_exact_chunk120 ⟨i.val-120,hh⟩ q)
                                ·
                                  by_cases hh128 : i.val<136
                                  · have hh : i.val-128<8 := by omega
                                    have he : (⟨(i.val-128)+128,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-128+128=i.val; omega)
                                    simpa only [he] using (full_raw_exact_chunk128 ⟨i.val-128,hh⟩ q)
                                  ·
                                    by_cases hh136 : i.val<144
                                    · have hh : i.val-136<8 := by omega
                                      have he : (⟨(i.val-136)+136,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-136+136=i.val; omega)
                                      simpa only [he] using (full_raw_exact_chunk136 ⟨i.val-136,hh⟩ q)
                                    ·
                                      by_cases hh144 : i.val<152
                                      · have hh : i.val-144<8 := by omega
                                        have he : (⟨(i.val-144)+144,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                                        simpa only [he] using (full_raw_exact_chunk144 ⟨i.val-144,hh⟩ q)
                                      ·
                                        by_cases hh152 : i.val<160
                                        · have hh : i.val-152<8 := by omega
                                          have he : (⟨(i.val-152)+152,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-152+152=i.val; omega)
                                          simpa only [he] using (full_raw_exact_chunk152 ⟨i.val-152,hh⟩ q)
                                        ·
                                          by_cases hh160 : i.val<168
                                          · have hh : i.val-160<8 := by omega
                                            have he : (⟨(i.val-160)+160,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                                            simpa only [he] using (full_raw_exact_chunk160 ⟨i.val-160,hh⟩ q)
                                          ·
                                            by_cases hh168 : i.val<176
                                            · have hh : i.val-168<8 := by omega
                                              have he : (⟨(i.val-168)+168,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                                              simpa only [he] using (full_raw_exact_chunk168 ⟨i.val-168,hh⟩ q)
                                            ·
                                              by_cases hh176 : i.val<184
                                              · have hh : i.val-176<8 := by omega
                                                have he : (⟨(i.val-176)+176,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-176+176=i.val; omega)
                                                simpa only [he] using (full_raw_exact_chunk176 ⟨i.val-176,hh⟩ q)
                                              ·
                                                by_cases hh184 : i.val<192
                                                · have hh : i.val-184<8 := by omega
                                                  have he : (⟨(i.val-184)+184,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-184+184=i.val; omega)
                                                  simpa only [he] using (full_raw_exact_chunk184 ⟨i.val-184,hh⟩ q)
                                                ·
                                                  by_cases hh192 : i.val<200
                                                  · have hh : i.val-192<8 := by omega
                                                    have he : (⟨(i.val-192)+192,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                                                    simpa only [he] using (full_raw_exact_chunk192 ⟨i.val-192,hh⟩ q)
                                                  ·
                                                    by_cases hh200 : i.val<208
                                                    · have hh : i.val-200<8 := by omega
                                                      have he : (⟨(i.val-200)+200,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                                                      simpa only [he] using (full_raw_exact_chunk200 ⟨i.val-200,hh⟩ q)
                                                    ·
                                                      by_cases hh208 : i.val<216
                                                      · have hh : i.val-208<8 := by omega
                                                        have he : (⟨(i.val-208)+208,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-208+208=i.val; omega)
                                                        simpa only [he] using (full_raw_exact_chunk208 ⟨i.val-208,hh⟩ q)
                                                      ·
                                                        by_cases hh216 : i.val<224
                                                        · have hh : i.val-216<8 := by omega
                                                          have he : (⟨(i.val-216)+216,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                                                          simpa only [he] using (full_raw_exact_chunk216 ⟨i.val-216,hh⟩ q)
                                                        ·
                                                          by_cases hh224 : i.val<232
                                                          · have hh : i.val-224<8 := by omega
                                                            have he : (⟨(i.val-224)+224,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-224+224=i.val; omega)
                                                            simpa only [he] using (full_raw_exact_chunk224 ⟨i.val-224,hh⟩ q)
                                                          ·
                                                            by_cases hh232 : i.val<240
                                                            · have hh : i.val-232<8 := by omega
                                                              have he : (⟨(i.val-232)+232,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-232+232=i.val; omega)
                                                              simpa only [he] using (full_raw_exact_chunk232 ⟨i.val-232,hh⟩ q)
                                                            ·
                                                              have hh : i.val-240<5 := by omega
                                                              have he : (⟨(i.val-240)+240,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                                                              simpa only [he] using (full_raw_exact_chunk240 ⟨i.val-240,hh⟩ q)
#print axioms full_raw_exact
theorem full_map_step : ∀ (i : Fin 245) (q : Fin 19), fullHeadMap (fullHeadRaw.step i q.val)=fullHead29.step (fullHeadMap i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<20
  · have hh : i.val-0<20 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (full_map_step_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh20 : i.val<40
    · have hh : i.val-20<20 := by omega
      have he : (⟨(i.val-20)+20,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-20+20=i.val; omega)
      simpa only [he] using (full_map_step_chunk20 ⟨i.val-20,hh⟩ q)
    ·
      by_cases hh40 : i.val<60
      · have hh : i.val-40<20 := by omega
        have he : (⟨(i.val-40)+40,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-40+40=i.val; omega)
        simpa only [he] using (full_map_step_chunk40 ⟨i.val-40,hh⟩ q)
      ·
        by_cases hh60 : i.val<80
        · have hh : i.val-60<20 := by omega
          have he : (⟨(i.val-60)+60,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-60+60=i.val; omega)
          simpa only [he] using (full_map_step_chunk60 ⟨i.val-60,hh⟩ q)
        ·
          by_cases hh80 : i.val<100
          · have hh : i.val-80<20 := by omega
            have he : (⟨(i.val-80)+80,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-80+80=i.val; omega)
            simpa only [he] using (full_map_step_chunk80 ⟨i.val-80,hh⟩ q)
          ·
            by_cases hh100 : i.val<120
            · have hh : i.val-100<20 := by omega
              have he : (⟨(i.val-100)+100,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-100+100=i.val; omega)
              simpa only [he] using (full_map_step_chunk100 ⟨i.val-100,hh⟩ q)
            ·
              by_cases hh120 : i.val<140
              · have hh : i.val-120<20 := by omega
                have he : (⟨(i.val-120)+120,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                simpa only [he] using (full_map_step_chunk120 ⟨i.val-120,hh⟩ q)
              ·
                by_cases hh140 : i.val<160
                · have hh : i.val-140<20 := by omega
                  have he : (⟨(i.val-140)+140,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-140+140=i.val; omega)
                  simpa only [he] using (full_map_step_chunk140 ⟨i.val-140,hh⟩ q)
                ·
                  by_cases hh160 : i.val<180
                  · have hh : i.val-160<20 := by omega
                    have he : (⟨(i.val-160)+160,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                    simpa only [he] using (full_map_step_chunk160 ⟨i.val-160,hh⟩ q)
                  ·
                    by_cases hh180 : i.val<200
                    · have hh : i.val-180<20 := by omega
                      have he : (⟨(i.val-180)+180,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                      simpa only [he] using (full_map_step_chunk180 ⟨i.val-180,hh⟩ q)
                    ·
                      by_cases hh200 : i.val<220
                      · have hh : i.val-200<20 := by omega
                        have he : (⟨(i.val-200)+200,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                        simpa only [he] using (full_map_step_chunk200 ⟨i.val-200,hh⟩ q)
                      ·
                        by_cases hh220 : i.val<240
                        · have hh : i.val-220<20 := by omega
                          have he : (⟨(i.val-220)+220,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-220+220=i.val; omega)
                          simpa only [he] using (full_map_step_chunk220 ⟨i.val-220,hh⟩ q)
                        ·
                          have hh : i.val-240<5 := by omega
                          have he : (⟨(i.val-240)+240,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                          simpa only [he] using (full_map_step_chunk240 ⟨i.val-240,hh⟩ q)
#print axioms full_map_step
theorem full_final_exact : ∀ (i : Fin 245) (q : Fin 11), canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<12
  · have hh : i.val-0<12 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (full_final_exact_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh12 : i.val<24
    · have hh : i.val-12<12 := by omega
      have he : (⟨(i.val-12)+12,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-12+12=i.val; omega)
      simpa only [he] using (full_final_exact_chunk12 ⟨i.val-12,hh⟩ q)
    ·
      by_cases hh24 : i.val<36
      · have hh : i.val-24<12 := by omega
        have he : (⟨(i.val-24)+24,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-24+24=i.val; omega)
        simpa only [he] using (full_final_exact_chunk24 ⟨i.val-24,hh⟩ q)
      ·
        by_cases hh36 : i.val<48
        · have hh : i.val-36<12 := by omega
          have he : (⟨(i.val-36)+36,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-36+36=i.val; omega)
          simpa only [he] using (full_final_exact_chunk36 ⟨i.val-36,hh⟩ q)
        ·
          by_cases hh48 : i.val<60
          · have hh : i.val-48<12 := by omega
            have he : (⟨(i.val-48)+48,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-48+48=i.val; omega)
            simpa only [he] using (full_final_exact_chunk48 ⟨i.val-48,hh⟩ q)
          ·
            by_cases hh60 : i.val<72
            · have hh : i.val-60<12 := by omega
              have he : (⟨(i.val-60)+60,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-60+60=i.val; omega)
              simpa only [he] using (full_final_exact_chunk60 ⟨i.val-60,hh⟩ q)
            ·
              by_cases hh72 : i.val<84
              · have hh : i.val-72<12 := by omega
                have he : (⟨(i.val-72)+72,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-72+72=i.val; omega)
                simpa only [he] using (full_final_exact_chunk72 ⟨i.val-72,hh⟩ q)
              ·
                by_cases hh84 : i.val<96
                · have hh : i.val-84<12 := by omega
                  have he : (⟨(i.val-84)+84,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-84+84=i.val; omega)
                  simpa only [he] using (full_final_exact_chunk84 ⟨i.val-84,hh⟩ q)
                ·
                  by_cases hh96 : i.val<108
                  · have hh : i.val-96<12 := by omega
                    have he : (⟨(i.val-96)+96,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-96+96=i.val; omega)
                    simpa only [he] using (full_final_exact_chunk96 ⟨i.val-96,hh⟩ q)
                  ·
                    by_cases hh108 : i.val<120
                    · have hh : i.val-108<12 := by omega
                      have he : (⟨(i.val-108)+108,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-108+108=i.val; omega)
                      simpa only [he] using (full_final_exact_chunk108 ⟨i.val-108,hh⟩ q)
                    ·
                      by_cases hh120 : i.val<132
                      · have hh : i.val-120<12 := by omega
                        have he : (⟨(i.val-120)+120,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                        simpa only [he] using (full_final_exact_chunk120 ⟨i.val-120,hh⟩ q)
                      ·
                        by_cases hh132 : i.val<144
                        · have hh : i.val-132<12 := by omega
                          have he : (⟨(i.val-132)+132,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-132+132=i.val; omega)
                          simpa only [he] using (full_final_exact_chunk132 ⟨i.val-132,hh⟩ q)
                        ·
                          by_cases hh144 : i.val<156
                          · have hh : i.val-144<12 := by omega
                            have he : (⟨(i.val-144)+144,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                            simpa only [he] using (full_final_exact_chunk144 ⟨i.val-144,hh⟩ q)
                          ·
                            by_cases hh156 : i.val<168
                            · have hh : i.val-156<12 := by omega
                              have he : (⟨(i.val-156)+156,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-156+156=i.val; omega)
                              simpa only [he] using (full_final_exact_chunk156 ⟨i.val-156,hh⟩ q)
                            ·
                              by_cases hh168 : i.val<180
                              · have hh : i.val-168<12 := by omega
                                have he : (⟨(i.val-168)+168,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                                simpa only [he] using (full_final_exact_chunk168 ⟨i.val-168,hh⟩ q)
                              ·
                                by_cases hh180 : i.val<192
                                · have hh : i.val-180<12 := by omega
                                  have he : (⟨(i.val-180)+180,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                                  simpa only [he] using (full_final_exact_chunk180 ⟨i.val-180,hh⟩ q)
                                ·
                                  by_cases hh192 : i.val<204
                                  · have hh : i.val-192<12 := by omega
                                    have he : (⟨(i.val-192)+192,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                                    simpa only [he] using (full_final_exact_chunk192 ⟨i.val-192,hh⟩ q)
                                  ·
                                    by_cases hh204 : i.val<216
                                    · have hh : i.val-204<12 := by omega
                                      have he : (⟨(i.val-204)+204,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-204+204=i.val; omega)
                                      simpa only [he] using (full_final_exact_chunk204 ⟨i.val-204,hh⟩ q)
                                    ·
                                      by_cases hh216 : i.val<228
                                      · have hh : i.val-216<12 := by omega
                                        have he : (⟨(i.val-216)+216,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                                        simpa only [he] using (full_final_exact_chunk216 ⟨i.val-216,hh⟩ q)
                                      ·
                                        by_cases hh228 : i.val<240
                                        · have hh : i.val-228<12 := by omega
                                          have he : (⟨(i.val-228)+228,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-228+228=i.val; omega)
                                          simpa only [he] using (full_final_exact_chunk228 ⟨i.val-228,hh⟩ q)
                                        ·
                                          have hh : i.val-240<5 := by omega
                                          have he : (⟨(i.val-240)+240,by omega⟩ : Fin 245)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                                          simpa only [he] using (full_final_exact_chunk240 ⟨i.val-240,hh⟩ q)
#print axioms full_final_exact
def fullHeadCert : Head1Rows fullHeadRaw where
  rows := fullHeadRawRows
  initial := full_raw_init
  exact a q := by
    by_cases hq : q<19
    · exact full_raw_exact a ⟨q,hq⟩
    · change fullHeadRawRows (arrStep (by decide : 0<245) fullHeadRawTr 1 a q)=canonicalHeadMove (fullHeadRawRows a) q
      simp only [arrStep,if_neg hq,full_raw_empty]
      have hn : (fullHeadRawRows a).flatMap (fun b => rowMove headObs b q)=[] := by
        apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowMove,hq]
      rw [canonicalHeadMove,hn]; rfl

def fullHeadQuotient : SelectorQuotient fullHeadRaw fullHead29 where
  map := fullHeadMap
  initial := full_map_init
  step a q := by
    by_cases hq : q<19
    · exact full_map_step a ⟨q,hq⟩
    · change fullHeadMap (arrStep (by decide : 0<245) fullHeadRawTr 1 a q)=arrStep (by decide : 0<29) fullHeadTr 1 (fullHeadMap a) q
      simp only [arrStep,if_neg hq,full_map_empty]
  final _ _ := rfl

theorem full_head_finish_all (a : Fin 245) (c : Option Nat) :
    canonicalHeadFinish (fullHeadRawRows a) c=fullHeadSignature (fullHeadMap a) c := by
  by_cases hc : CenterValid c
  · have H := full_final_exact a ⟨centerCode c,centerCode_lt c hc⟩
    simpa only [slot_code c hc] using H
  · unfold fullHeadSignature
    rw [if_neg hc]
    have hn : (fullHeadRawRows a).flatMap (fun b => rowFinish headObs b c)=[] := by
      apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowFinish,hc]
    rw [canonicalHeadFinish,hn]; rfl

theorem full_head1_exact (w : Word) (h : Option Nat) :
    h∈fullHeadSignature (fullHead29.run fullHead29.start w.pairs) w.center ↔ h∈Heads obs1 w := by
  have H := head1_rows_finish fullHeadRaw fullHeadCert w h
  change h∈canonicalHeadFinish (fullHeadRawRows (fullHeadRaw.run fullHeadRaw.start w.pairs)) w.center ↔ h∈Heads obs1 w at H
  rw [full_head_finish_all] at H
  have hmap : fullHeadMap (fullHeadRaw.run fullHeadRaw.start w.pairs)=fullHead29.run fullHead29.start w.pairs := by
    change fullHeadQuotient.map (fullHeadRaw.run fullHeadRaw.start w.pairs)=fullHead29.run fullHead29.start w.pairs
    rw [quotient_run fullHeadRaw fullHead29 fullHeadQuotient,fullHeadQuotient.initial]
  rw [hmap] at H
  exact H

theorem full_head1_residual {xs ys : List Nat}
    (h : fullHead29.run fullHead29.start xs=fullHead29.run fullHead29.start ys) : HeadResidual obs1 xs ys := by
  intro tail c z
  rw [←full_head1_exact ⟨xs++tail,c⟩,←full_head1_exact ⟨ys++tail,c⟩]
  change z∈fullHeadSignature (fullHead29.run fullHead29.start (xs++tail)) c ↔ z∈fullHeadSignature (fullHead29.run fullHead29.start (ys++tail)) c
  rw [DFA.run_append,DFA.run_append,h]

theorem full_head1_nonempty (u v : Word) (hl : Link u v) :
    fullHeadSignature (fullHead29.run fullHead29.start u.pairs) u.center ≠ [] := by
  have h := (full_head1_exact u v.pairs.head?).2 ((first_head_exact u _).2 ⟨v,hl,rfl⟩)
  intro he
  rw [he] at h
  simp at h

#print axioms full_head_finish_all
#print axioms full_head1_exact
#print axioms full_head1_residual
#print axioms full_head1_nonempty
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
