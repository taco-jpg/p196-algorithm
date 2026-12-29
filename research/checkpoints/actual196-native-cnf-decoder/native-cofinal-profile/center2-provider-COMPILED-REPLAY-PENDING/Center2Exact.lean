import Center2RawExactChecks1
import Center2RawExactChecks2
import Center2RawExactChecks3
import Center2RawExactChecks4
import Center2RawExactChecks5
import Center2RawExactChecks6
import Center2RawExactChecks7
import Center2RawExactChecks8
import Center2RawExactChecks9
import Center2RawExactChecks10
import Center2RawExactChecks11
import Center2RawExactChecks12
import Center2RawExactChecks13
import Center2RawExactChecks14
import Center2RawExactChecks15
import Center2MapStepChecks1
import Center2MapStepChecks2Part1
import Center2MapStepChecks2Part2
import Center2MapStepFive120
import Center2MapStepFive125
import Center2MapStepFive130
import Center2MapStepFive135
import Center2MapStepFive140
import Center2MapStepFive145
import Center2MapStepFive150
import Center2MapStepFive155
import Center2MapStepFive160
import Center2MapStepFive165
import Center2MapStepFive170
import Center2MapStepFive175
import Center2MapStepFive180
import Center2MapStepFive185
import Center2MapStepFive190
import Center2MapStepFive195
import Center2MapStepFive200
import Center2MapStepFive205
import Center2MapStepFive210
import Center2MapStepFive215
import Center2MapStepFive220
import Center2MapStepFive225
import Center2MapStepFive230
import Center2MapStepFive235
import Center2MapStepFive240
import Center2MapStepFive245
import Center2MapStepFive250
import Center2MapStepFive255
import Center2MapStepFive260
import Center2MapStepFive265
import Center2MapStepFive270
import Center2MapStepFive275
import Center2MapStepFive280
import Center2MapStepFive285
import Center2MapStepFive290
import Center2MapStepFive295
import Center2MapStepFive300
import Center2MapStepFive305
import Center2MapStepFive310
import Center2MapStepFive315
import Center2MapStepFive320
import Center2MapStepFive325
import Center2MapStepFive330
import Center2MapStepFive335
import Center2MapStepFive340
import Center2FinalExactChecks1
import Center2FinalExactChecks2
import Center2FinalExactChecks3
import Center2FinalExactChecks4
import Center2FinalExactChecks5
import Center2FinalExactChecks6
import Center2FinalExactChecks7
import Center2FinalExactChecks8
import Center2FinalExactChecks9
import Center2FinalExactChecks10
import Center2FinalExactChecks11
import Center2FinalExactChecks12
import Center2FinalExactChecks13
import Center2FinalExactChecks14
import Center2FinalExactChecks15
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem c2_raw_exact : ∀ (i : Fin 344) (q : Fin 19), c2Rows (c2Raw.step i q.val)=canonicalCenterMove centerObs1 (c2Rows i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<8
  · have hh : i.val-0<8 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (c2_raw_exact_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh8 : i.val<16
    · have hh : i.val-8<8 := by omega
      have he : (⟨(i.val-8)+8,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-8+8=i.val; omega)
      simpa only [he] using (c2_raw_exact_chunk8 ⟨i.val-8,hh⟩ q)
    ·
      by_cases hh16 : i.val<24
      · have hh : i.val-16<8 := by omega
        have he : (⟨(i.val-16)+16,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-16+16=i.val; omega)
        simpa only [he] using (c2_raw_exact_chunk16 ⟨i.val-16,hh⟩ q)
      ·
        by_cases hh24 : i.val<32
        · have hh : i.val-24<8 := by omega
          have he : (⟨(i.val-24)+24,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-24+24=i.val; omega)
          simpa only [he] using (c2_raw_exact_chunk24 ⟨i.val-24,hh⟩ q)
        ·
          by_cases hh32 : i.val<40
          · have hh : i.val-32<8 := by omega
            have he : (⟨(i.val-32)+32,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-32+32=i.val; omega)
            simpa only [he] using (c2_raw_exact_chunk32 ⟨i.val-32,hh⟩ q)
          ·
            by_cases hh40 : i.val<48
            · have hh : i.val-40<8 := by omega
              have he : (⟨(i.val-40)+40,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-40+40=i.val; omega)
              simpa only [he] using (c2_raw_exact_chunk40 ⟨i.val-40,hh⟩ q)
            ·
              by_cases hh48 : i.val<56
              · have hh : i.val-48<8 := by omega
                have he : (⟨(i.val-48)+48,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-48+48=i.val; omega)
                simpa only [he] using (c2_raw_exact_chunk48 ⟨i.val-48,hh⟩ q)
              ·
                by_cases hh56 : i.val<64
                · have hh : i.val-56<8 := by omega
                  have he : (⟨(i.val-56)+56,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-56+56=i.val; omega)
                  simpa only [he] using (c2_raw_exact_chunk56 ⟨i.val-56,hh⟩ q)
                ·
                  by_cases hh64 : i.val<72
                  · have hh : i.val-64<8 := by omega
                    have he : (⟨(i.val-64)+64,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-64+64=i.val; omega)
                    simpa only [he] using (c2_raw_exact_chunk64 ⟨i.val-64,hh⟩ q)
                  ·
                    by_cases hh72 : i.val<80
                    · have hh : i.val-72<8 := by omega
                      have he : (⟨(i.val-72)+72,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-72+72=i.val; omega)
                      simpa only [he] using (c2_raw_exact_chunk72 ⟨i.val-72,hh⟩ q)
                    ·
                      by_cases hh80 : i.val<88
                      · have hh : i.val-80<8 := by omega
                        have he : (⟨(i.val-80)+80,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-80+80=i.val; omega)
                        simpa only [he] using (c2_raw_exact_chunk80 ⟨i.val-80,hh⟩ q)
                      ·
                        by_cases hh88 : i.val<96
                        · have hh : i.val-88<8 := by omega
                          have he : (⟨(i.val-88)+88,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-88+88=i.val; omega)
                          simpa only [he] using (c2_raw_exact_chunk88 ⟨i.val-88,hh⟩ q)
                        ·
                          by_cases hh96 : i.val<104
                          · have hh : i.val-96<8 := by omega
                            have he : (⟨(i.val-96)+96,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-96+96=i.val; omega)
                            simpa only [he] using (c2_raw_exact_chunk96 ⟨i.val-96,hh⟩ q)
                          ·
                            by_cases hh104 : i.val<112
                            · have hh : i.val-104<8 := by omega
                              have he : (⟨(i.val-104)+104,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-104+104=i.val; omega)
                              simpa only [he] using (c2_raw_exact_chunk104 ⟨i.val-104,hh⟩ q)
                            ·
                              by_cases hh112 : i.val<120
                              · have hh : i.val-112<8 := by omega
                                have he : (⟨(i.val-112)+112,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-112+112=i.val; omega)
                                simpa only [he] using (c2_raw_exact_chunk112 ⟨i.val-112,hh⟩ q)
                              ·
                                by_cases hh120 : i.val<128
                                · have hh : i.val-120<8 := by omega
                                  have he : (⟨(i.val-120)+120,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                                  simpa only [he] using (c2_raw_exact_chunk120 ⟨i.val-120,hh⟩ q)
                                ·
                                  by_cases hh128 : i.val<136
                                  · have hh : i.val-128<8 := by omega
                                    have he : (⟨(i.val-128)+128,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-128+128=i.val; omega)
                                    simpa only [he] using (c2_raw_exact_chunk128 ⟨i.val-128,hh⟩ q)
                                  ·
                                    by_cases hh136 : i.val<144
                                    · have hh : i.val-136<8 := by omega
                                      have he : (⟨(i.val-136)+136,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-136+136=i.val; omega)
                                      simpa only [he] using (c2_raw_exact_chunk136 ⟨i.val-136,hh⟩ q)
                                    ·
                                      by_cases hh144 : i.val<152
                                      · have hh : i.val-144<8 := by omega
                                        have he : (⟨(i.val-144)+144,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                                        simpa only [he] using (c2_raw_exact_chunk144 ⟨i.val-144,hh⟩ q)
                                      ·
                                        by_cases hh152 : i.val<160
                                        · have hh : i.val-152<8 := by omega
                                          have he : (⟨(i.val-152)+152,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-152+152=i.val; omega)
                                          simpa only [he] using (c2_raw_exact_chunk152 ⟨i.val-152,hh⟩ q)
                                        ·
                                          by_cases hh160 : i.val<168
                                          · have hh : i.val-160<8 := by omega
                                            have he : (⟨(i.val-160)+160,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                                            simpa only [he] using (c2_raw_exact_chunk160 ⟨i.val-160,hh⟩ q)
                                          ·
                                            by_cases hh168 : i.val<176
                                            · have hh : i.val-168<8 := by omega
                                              have he : (⟨(i.val-168)+168,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                                              simpa only [he] using (c2_raw_exact_chunk168 ⟨i.val-168,hh⟩ q)
                                            ·
                                              by_cases hh176 : i.val<184
                                              · have hh : i.val-176<8 := by omega
                                                have he : (⟨(i.val-176)+176,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-176+176=i.val; omega)
                                                simpa only [he] using (c2_raw_exact_chunk176 ⟨i.val-176,hh⟩ q)
                                              ·
                                                by_cases hh184 : i.val<192
                                                · have hh : i.val-184<8 := by omega
                                                  have he : (⟨(i.val-184)+184,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-184+184=i.val; omega)
                                                  simpa only [he] using (c2_raw_exact_chunk184 ⟨i.val-184,hh⟩ q)
                                                ·
                                                  by_cases hh192 : i.val<200
                                                  · have hh : i.val-192<8 := by omega
                                                    have he : (⟨(i.val-192)+192,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                                                    simpa only [he] using (c2_raw_exact_chunk192 ⟨i.val-192,hh⟩ q)
                                                  ·
                                                    by_cases hh200 : i.val<208
                                                    · have hh : i.val-200<8 := by omega
                                                      have he : (⟨(i.val-200)+200,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                                                      simpa only [he] using (c2_raw_exact_chunk200 ⟨i.val-200,hh⟩ q)
                                                    ·
                                                      by_cases hh208 : i.val<216
                                                      · have hh : i.val-208<8 := by omega
                                                        have he : (⟨(i.val-208)+208,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-208+208=i.val; omega)
                                                        simpa only [he] using (c2_raw_exact_chunk208 ⟨i.val-208,hh⟩ q)
                                                      ·
                                                        by_cases hh216 : i.val<224
                                                        · have hh : i.val-216<8 := by omega
                                                          have he : (⟨(i.val-216)+216,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                                                          simpa only [he] using (c2_raw_exact_chunk216 ⟨i.val-216,hh⟩ q)
                                                        ·
                                                          by_cases hh224 : i.val<232
                                                          · have hh : i.val-224<8 := by omega
                                                            have he : (⟨(i.val-224)+224,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-224+224=i.val; omega)
                                                            simpa only [he] using (c2_raw_exact_chunk224 ⟨i.val-224,hh⟩ q)
                                                          ·
                                                            by_cases hh232 : i.val<240
                                                            · have hh : i.val-232<8 := by omega
                                                              have he : (⟨(i.val-232)+232,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-232+232=i.val; omega)
                                                              simpa only [he] using (c2_raw_exact_chunk232 ⟨i.val-232,hh⟩ q)
                                                            ·
                                                              by_cases hh240 : i.val<248
                                                              · have hh : i.val-240<8 := by omega
                                                                have he : (⟨(i.val-240)+240,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                                                                simpa only [he] using (c2_raw_exact_chunk240 ⟨i.val-240,hh⟩ q)
                                                              ·
                                                                by_cases hh248 : i.val<256
                                                                · have hh : i.val-248<8 := by omega
                                                                  have he : (⟨(i.val-248)+248,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-248+248=i.val; omega)
                                                                  simpa only [he] using (c2_raw_exact_chunk248 ⟨i.val-248,hh⟩ q)
                                                                ·
                                                                  by_cases hh256 : i.val<264
                                                                  · have hh : i.val-256<8 := by omega
                                                                    have he : (⟨(i.val-256)+256,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-256+256=i.val; omega)
                                                                    simpa only [he] using (c2_raw_exact_chunk256 ⟨i.val-256,hh⟩ q)
                                                                  ·
                                                                    by_cases hh264 : i.val<272
                                                                    · have hh : i.val-264<8 := by omega
                                                                      have he : (⟨(i.val-264)+264,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-264+264=i.val; omega)
                                                                      simpa only [he] using (c2_raw_exact_chunk264 ⟨i.val-264,hh⟩ q)
                                                                    ·
                                                                      by_cases hh272 : i.val<280
                                                                      · have hh : i.val-272<8 := by omega
                                                                        have he : (⟨(i.val-272)+272,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-272+272=i.val; omega)
                                                                        simpa only [he] using (c2_raw_exact_chunk272 ⟨i.val-272,hh⟩ q)
                                                                      ·
                                                                        by_cases hh280 : i.val<288
                                                                        · have hh : i.val-280<8 := by omega
                                                                          have he : (⟨(i.val-280)+280,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-280+280=i.val; omega)
                                                                          simpa only [he] using (c2_raw_exact_chunk280 ⟨i.val-280,hh⟩ q)
                                                                        ·
                                                                          by_cases hh288 : i.val<296
                                                                          · have hh : i.val-288<8 := by omega
                                                                            have he : (⟨(i.val-288)+288,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-288+288=i.val; omega)
                                                                            simpa only [he] using (c2_raw_exact_chunk288 ⟨i.val-288,hh⟩ q)
                                                                          ·
                                                                            by_cases hh296 : i.val<304
                                                                            · have hh : i.val-296<8 := by omega
                                                                              have he : (⟨(i.val-296)+296,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-296+296=i.val; omega)
                                                                              simpa only [he] using (c2_raw_exact_chunk296 ⟨i.val-296,hh⟩ q)
                                                                            ·
                                                                              by_cases hh304 : i.val<312
                                                                              · have hh : i.val-304<8 := by omega
                                                                                have he : (⟨(i.val-304)+304,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-304+304=i.val; omega)
                                                                                simpa only [he] using (c2_raw_exact_chunk304 ⟨i.val-304,hh⟩ q)
                                                                              ·
                                                                                by_cases hh312 : i.val<320
                                                                                · have hh : i.val-312<8 := by omega
                                                                                  have he : (⟨(i.val-312)+312,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-312+312=i.val; omega)
                                                                                  simpa only [he] using (c2_raw_exact_chunk312 ⟨i.val-312,hh⟩ q)
                                                                                ·
                                                                                  by_cases hh320 : i.val<328
                                                                                  · have hh : i.val-320<8 := by omega
                                                                                    have he : (⟨(i.val-320)+320,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-320+320=i.val; omega)
                                                                                    simpa only [he] using (c2_raw_exact_chunk320 ⟨i.val-320,hh⟩ q)
                                                                                  ·
                                                                                    by_cases hh328 : i.val<336
                                                                                    · have hh : i.val-328<8 := by omega
                                                                                      have he : (⟨(i.val-328)+328,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-328+328=i.val; omega)
                                                                                      simpa only [he] using (c2_raw_exact_chunk328 ⟨i.val-328,hh⟩ q)
                                                                                    ·
                                                                                      have hh : i.val-336<8 := by omega
                                                                                      have he : (⟨(i.val-336)+336,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-336+336=i.val; omega)
                                                                                      simpa only [he] using (c2_raw_exact_chunk336 ⟨i.val-336,hh⟩ q)
#print axioms c2_raw_exact
theorem c2_map_step : ∀ (i : Fin 344) (q : Fin 19), c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<20
  · have hh : i.val-0<20 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (c2_map_step_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh20 : i.val<40
    · have hh : i.val-20<20 := by omega
      have he : (⟨(i.val-20)+20,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-20+20=i.val; omega)
      simpa only [he] using (c2_map_step_chunk20 ⟨i.val-20,hh⟩ q)
    ·
      by_cases hh40 : i.val<60
      · have hh : i.val-40<20 := by omega
        have he : (⟨(i.val-40)+40,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-40+40=i.val; omega)
        simpa only [he] using (c2_map_step_chunk40 ⟨i.val-40,hh⟩ q)
      ·
        by_cases hh60 : i.val<80
        · have hh : i.val-60<20 := by omega
          have he : (⟨(i.val-60)+60,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-60+60=i.val; omega)
          simpa only [he] using (c2_map_step_chunk60 ⟨i.val-60,hh⟩ q)
        ·
          by_cases hh80 : i.val<100
          · have hh : i.val-80<20 := by omega
            have he : (⟨(i.val-80)+80,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-80+80=i.val; omega)
            simpa only [he] using (c2_map_step_chunk80 ⟨i.val-80,hh⟩ q)
          ·
            by_cases hh100 : i.val<120
            · have hh : i.val-100<20 := by omega
              have he : (⟨(i.val-100)+100,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-100+100=i.val; omega)
              simpa only [he] using (c2_map_step_chunk100 ⟨i.val-100,hh⟩ q)
            ·
              by_cases hh120 : i.val<125
              · have hh : i.val-120<5 := by omega
                have he : (⟨(i.val-120)+120,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                simpa only [he] using (c2_map_step_chunk120 ⟨i.val-120,hh⟩ q)
              ·
                by_cases hh125 : i.val<130
                · have hh : i.val-125<5 := by omega
                  have he : (⟨(i.val-125)+125,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-125+125=i.val; omega)
                  simpa only [he] using (c2_map_step_chunk125 ⟨i.val-125,hh⟩ q)
                ·
                  by_cases hh130 : i.val<135
                  · have hh : i.val-130<5 := by omega
                    have he : (⟨(i.val-130)+130,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-130+130=i.val; omega)
                    simpa only [he] using (c2_map_step_chunk130 ⟨i.val-130,hh⟩ q)
                  ·
                    by_cases hh135 : i.val<140
                    · have hh : i.val-135<5 := by omega
                      have he : (⟨(i.val-135)+135,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-135+135=i.val; omega)
                      simpa only [he] using (c2_map_step_chunk135 ⟨i.val-135,hh⟩ q)
                    ·
                      by_cases hh140 : i.val<145
                      · have hh : i.val-140<5 := by omega
                        have he : (⟨(i.val-140)+140,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-140+140=i.val; omega)
                        simpa only [he] using (c2_map_step_chunk140 ⟨i.val-140,hh⟩ q)
                      ·
                        by_cases hh145 : i.val<150
                        · have hh : i.val-145<5 := by omega
                          have he : (⟨(i.val-145)+145,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-145+145=i.val; omega)
                          simpa only [he] using (c2_map_step_chunk145 ⟨i.val-145,hh⟩ q)
                        ·
                          by_cases hh150 : i.val<155
                          · have hh : i.val-150<5 := by omega
                            have he : (⟨(i.val-150)+150,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-150+150=i.val; omega)
                            simpa only [he] using (c2_map_step_chunk150 ⟨i.val-150,hh⟩ q)
                          ·
                            by_cases hh155 : i.val<160
                            · have hh : i.val-155<5 := by omega
                              have he : (⟨(i.val-155)+155,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-155+155=i.val; omega)
                              simpa only [he] using (c2_map_step_chunk155 ⟨i.val-155,hh⟩ q)
                            ·
                              by_cases hh160 : i.val<165
                              · have hh : i.val-160<5 := by omega
                                have he : (⟨(i.val-160)+160,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                                simpa only [he] using (c2_map_step_chunk160 ⟨i.val-160,hh⟩ q)
                              ·
                                by_cases hh165 : i.val<170
                                · have hh : i.val-165<5 := by omega
                                  have he : (⟨(i.val-165)+165,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-165+165=i.val; omega)
                                  simpa only [he] using (c2_map_step_chunk165 ⟨i.val-165,hh⟩ q)
                                ·
                                  by_cases hh170 : i.val<175
                                  · have hh : i.val-170<5 := by omega
                                    have he : (⟨(i.val-170)+170,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-170+170=i.val; omega)
                                    simpa only [he] using (c2_map_step_chunk170 ⟨i.val-170,hh⟩ q)
                                  ·
                                    by_cases hh175 : i.val<180
                                    · have hh : i.val-175<5 := by omega
                                      have he : (⟨(i.val-175)+175,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-175+175=i.val; omega)
                                      simpa only [he] using (c2_map_step_chunk175 ⟨i.val-175,hh⟩ q)
                                    ·
                                      by_cases hh180 : i.val<185
                                      · have hh : i.val-180<5 := by omega
                                        have he : (⟨(i.val-180)+180,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                                        simpa only [he] using (c2_map_step_chunk180 ⟨i.val-180,hh⟩ q)
                                      ·
                                        by_cases hh185 : i.val<190
                                        · have hh : i.val-185<5 := by omega
                                          have he : (⟨(i.val-185)+185,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-185+185=i.val; omega)
                                          simpa only [he] using (c2_map_step_chunk185 ⟨i.val-185,hh⟩ q)
                                        ·
                                          by_cases hh190 : i.val<195
                                          · have hh : i.val-190<5 := by omega
                                            have he : (⟨(i.val-190)+190,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-190+190=i.val; omega)
                                            simpa only [he] using (c2_map_step_chunk190 ⟨i.val-190,hh⟩ q)
                                          ·
                                            by_cases hh195 : i.val<200
                                            · have hh : i.val-195<5 := by omega
                                              have he : (⟨(i.val-195)+195,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-195+195=i.val; omega)
                                              simpa only [he] using (c2_map_step_chunk195 ⟨i.val-195,hh⟩ q)
                                            ·
                                              by_cases hh200 : i.val<205
                                              · have hh : i.val-200<5 := by omega
                                                have he : (⟨(i.val-200)+200,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                                                simpa only [he] using (c2_map_step_chunk200 ⟨i.val-200,hh⟩ q)
                                              ·
                                                by_cases hh205 : i.val<210
                                                · have hh : i.val-205<5 := by omega
                                                  have he : (⟨(i.val-205)+205,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-205+205=i.val; omega)
                                                  simpa only [he] using (c2_map_step_chunk205 ⟨i.val-205,hh⟩ q)
                                                ·
                                                  by_cases hh210 : i.val<215
                                                  · have hh : i.val-210<5 := by omega
                                                    have he : (⟨(i.val-210)+210,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-210+210=i.val; omega)
                                                    simpa only [he] using (c2_map_step_chunk210 ⟨i.val-210,hh⟩ q)
                                                  ·
                                                    by_cases hh215 : i.val<220
                                                    · have hh : i.val-215<5 := by omega
                                                      have he : (⟨(i.val-215)+215,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-215+215=i.val; omega)
                                                      simpa only [he] using (c2_map_step_chunk215 ⟨i.val-215,hh⟩ q)
                                                    ·
                                                      by_cases hh220 : i.val<225
                                                      · have hh : i.val-220<5 := by omega
                                                        have he : (⟨(i.val-220)+220,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-220+220=i.val; omega)
                                                        simpa only [he] using (c2_map_step_chunk220 ⟨i.val-220,hh⟩ q)
                                                      ·
                                                        by_cases hh225 : i.val<230
                                                        · have hh : i.val-225<5 := by omega
                                                          have he : (⟨(i.val-225)+225,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-225+225=i.val; omega)
                                                          simpa only [he] using (c2_map_step_chunk225 ⟨i.val-225,hh⟩ q)
                                                        ·
                                                          by_cases hh230 : i.val<235
                                                          · have hh : i.val-230<5 := by omega
                                                            have he : (⟨(i.val-230)+230,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-230+230=i.val; omega)
                                                            simpa only [he] using (c2_map_step_chunk230 ⟨i.val-230,hh⟩ q)
                                                          ·
                                                            by_cases hh235 : i.val<240
                                                            · have hh : i.val-235<5 := by omega
                                                              have he : (⟨(i.val-235)+235,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-235+235=i.val; omega)
                                                              simpa only [he] using (c2_map_step_chunk235 ⟨i.val-235,hh⟩ q)
                                                            ·
                                                              by_cases hh240 : i.val<245
                                                              · have hh : i.val-240<5 := by omega
                                                                have he : (⟨(i.val-240)+240,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                                                                simpa only [he] using (c2_map_step_chunk240 ⟨i.val-240,hh⟩ q)
                                                              ·
                                                                by_cases hh245 : i.val<250
                                                                · have hh : i.val-245<5 := by omega
                                                                  have he : (⟨(i.val-245)+245,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-245+245=i.val; omega)
                                                                  simpa only [he] using (c2_map_step_chunk245 ⟨i.val-245,hh⟩ q)
                                                                ·
                                                                  by_cases hh250 : i.val<255
                                                                  · have hh : i.val-250<5 := by omega
                                                                    have he : (⟨(i.val-250)+250,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-250+250=i.val; omega)
                                                                    simpa only [he] using (c2_map_step_chunk250 ⟨i.val-250,hh⟩ q)
                                                                  ·
                                                                    by_cases hh255 : i.val<260
                                                                    · have hh : i.val-255<5 := by omega
                                                                      have he : (⟨(i.val-255)+255,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-255+255=i.val; omega)
                                                                      simpa only [he] using (c2_map_step_chunk255 ⟨i.val-255,hh⟩ q)
                                                                    ·
                                                                      by_cases hh260 : i.val<265
                                                                      · have hh : i.val-260<5 := by omega
                                                                        have he : (⟨(i.val-260)+260,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-260+260=i.val; omega)
                                                                        simpa only [he] using (c2_map_step_chunk260 ⟨i.val-260,hh⟩ q)
                                                                      ·
                                                                        by_cases hh265 : i.val<270
                                                                        · have hh : i.val-265<5 := by omega
                                                                          have he : (⟨(i.val-265)+265,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-265+265=i.val; omega)
                                                                          simpa only [he] using (c2_map_step_chunk265 ⟨i.val-265,hh⟩ q)
                                                                        ·
                                                                          by_cases hh270 : i.val<275
                                                                          · have hh : i.val-270<5 := by omega
                                                                            have he : (⟨(i.val-270)+270,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-270+270=i.val; omega)
                                                                            simpa only [he] using (c2_map_step_chunk270 ⟨i.val-270,hh⟩ q)
                                                                          ·
                                                                            by_cases hh275 : i.val<280
                                                                            · have hh : i.val-275<5 := by omega
                                                                              have he : (⟨(i.val-275)+275,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-275+275=i.val; omega)
                                                                              simpa only [he] using (c2_map_step_chunk275 ⟨i.val-275,hh⟩ q)
                                                                            ·
                                                                              by_cases hh280 : i.val<285
                                                                              · have hh : i.val-280<5 := by omega
                                                                                have he : (⟨(i.val-280)+280,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-280+280=i.val; omega)
                                                                                simpa only [he] using (c2_map_step_chunk280 ⟨i.val-280,hh⟩ q)
                                                                              ·
                                                                                by_cases hh285 : i.val<290
                                                                                · have hh : i.val-285<5 := by omega
                                                                                  have he : (⟨(i.val-285)+285,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-285+285=i.val; omega)
                                                                                  simpa only [he] using (c2_map_step_chunk285 ⟨i.val-285,hh⟩ q)
                                                                                ·
                                                                                  by_cases hh290 : i.val<295
                                                                                  · have hh : i.val-290<5 := by omega
                                                                                    have he : (⟨(i.val-290)+290,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-290+290=i.val; omega)
                                                                                    simpa only [he] using (c2_map_step_chunk290 ⟨i.val-290,hh⟩ q)
                                                                                  ·
                                                                                    by_cases hh295 : i.val<300
                                                                                    · have hh : i.val-295<5 := by omega
                                                                                      have he : (⟨(i.val-295)+295,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-295+295=i.val; omega)
                                                                                      simpa only [he] using (c2_map_step_chunk295 ⟨i.val-295,hh⟩ q)
                                                                                    ·
                                                                                      by_cases hh300 : i.val<305
                                                                                      · have hh : i.val-300<5 := by omega
                                                                                        have he : (⟨(i.val-300)+300,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-300+300=i.val; omega)
                                                                                        simpa only [he] using (c2_map_step_chunk300 ⟨i.val-300,hh⟩ q)
                                                                                      ·
                                                                                        by_cases hh305 : i.val<310
                                                                                        · have hh : i.val-305<5 := by omega
                                                                                          have he : (⟨(i.val-305)+305,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-305+305=i.val; omega)
                                                                                          simpa only [he] using (c2_map_step_chunk305 ⟨i.val-305,hh⟩ q)
                                                                                        ·
                                                                                          by_cases hh310 : i.val<315
                                                                                          · have hh : i.val-310<5 := by omega
                                                                                            have he : (⟨(i.val-310)+310,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-310+310=i.val; omega)
                                                                                            simpa only [he] using (c2_map_step_chunk310 ⟨i.val-310,hh⟩ q)
                                                                                          ·
                                                                                            by_cases hh315 : i.val<320
                                                                                            · have hh : i.val-315<5 := by omega
                                                                                              have he : (⟨(i.val-315)+315,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-315+315=i.val; omega)
                                                                                              simpa only [he] using (c2_map_step_chunk315 ⟨i.val-315,hh⟩ q)
                                                                                            ·
                                                                                              by_cases hh320 : i.val<325
                                                                                              · have hh : i.val-320<5 := by omega
                                                                                                have he : (⟨(i.val-320)+320,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-320+320=i.val; omega)
                                                                                                simpa only [he] using (c2_map_step_chunk320 ⟨i.val-320,hh⟩ q)
                                                                                              ·
                                                                                                by_cases hh325 : i.val<330
                                                                                                · have hh : i.val-325<5 := by omega
                                                                                                  have he : (⟨(i.val-325)+325,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-325+325=i.val; omega)
                                                                                                  simpa only [he] using (c2_map_step_chunk325 ⟨i.val-325,hh⟩ q)
                                                                                                ·
                                                                                                  by_cases hh330 : i.val<335
                                                                                                  · have hh : i.val-330<5 := by omega
                                                                                                    have he : (⟨(i.val-330)+330,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-330+330=i.val; omega)
                                                                                                    simpa only [he] using (c2_map_step_chunk330 ⟨i.val-330,hh⟩ q)
                                                                                                  ·
                                                                                                    by_cases hh335 : i.val<340
                                                                                                    · have hh : i.val-335<5 := by omega
                                                                                                      have he : (⟨(i.val-335)+335,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-335+335=i.val; omega)
                                                                                                      simpa only [he] using (c2_map_step_chunk335 ⟨i.val-335,hh⟩ q)
                                                                                                    ·
                                                                                                      have hh : i.val-340<4 := by omega
                                                                                                      have he : (⟨(i.val-340)+340,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-340+340=i.val; omega)
                                                                                                      simpa only [he] using (c2_map_step_chunk340 ⟨i.val-340,hh⟩ q)
#print axioms c2_map_step
theorem c2_final_exact : ∀ (i : Fin 344) (q : Fin 11), canonicalCenterFinish centerObs1 (c2Rows i) (slotCenter q.val)=c2Signature (c2Map i) (slotCenter q.val) := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<8
  · have hh : i.val-0<8 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (c2_final_exact_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh8 : i.val<16
    · have hh : i.val-8<8 := by omega
      have he : (⟨(i.val-8)+8,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-8+8=i.val; omega)
      simpa only [he] using (c2_final_exact_chunk8 ⟨i.val-8,hh⟩ q)
    ·
      by_cases hh16 : i.val<24
      · have hh : i.val-16<8 := by omega
        have he : (⟨(i.val-16)+16,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-16+16=i.val; omega)
        simpa only [he] using (c2_final_exact_chunk16 ⟨i.val-16,hh⟩ q)
      ·
        by_cases hh24 : i.val<32
        · have hh : i.val-24<8 := by omega
          have he : (⟨(i.val-24)+24,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-24+24=i.val; omega)
          simpa only [he] using (c2_final_exact_chunk24 ⟨i.val-24,hh⟩ q)
        ·
          by_cases hh32 : i.val<40
          · have hh : i.val-32<8 := by omega
            have he : (⟨(i.val-32)+32,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-32+32=i.val; omega)
            simpa only [he] using (c2_final_exact_chunk32 ⟨i.val-32,hh⟩ q)
          ·
            by_cases hh40 : i.val<48
            · have hh : i.val-40<8 := by omega
              have he : (⟨(i.val-40)+40,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-40+40=i.val; omega)
              simpa only [he] using (c2_final_exact_chunk40 ⟨i.val-40,hh⟩ q)
            ·
              by_cases hh48 : i.val<56
              · have hh : i.val-48<8 := by omega
                have he : (⟨(i.val-48)+48,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-48+48=i.val; omega)
                simpa only [he] using (c2_final_exact_chunk48 ⟨i.val-48,hh⟩ q)
              ·
                by_cases hh56 : i.val<64
                · have hh : i.val-56<8 := by omega
                  have he : (⟨(i.val-56)+56,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-56+56=i.val; omega)
                  simpa only [he] using (c2_final_exact_chunk56 ⟨i.val-56,hh⟩ q)
                ·
                  by_cases hh64 : i.val<72
                  · have hh : i.val-64<8 := by omega
                    have he : (⟨(i.val-64)+64,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-64+64=i.val; omega)
                    simpa only [he] using (c2_final_exact_chunk64 ⟨i.val-64,hh⟩ q)
                  ·
                    by_cases hh72 : i.val<80
                    · have hh : i.val-72<8 := by omega
                      have he : (⟨(i.val-72)+72,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-72+72=i.val; omega)
                      simpa only [he] using (c2_final_exact_chunk72 ⟨i.val-72,hh⟩ q)
                    ·
                      by_cases hh80 : i.val<88
                      · have hh : i.val-80<8 := by omega
                        have he : (⟨(i.val-80)+80,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-80+80=i.val; omega)
                        simpa only [he] using (c2_final_exact_chunk80 ⟨i.val-80,hh⟩ q)
                      ·
                        by_cases hh88 : i.val<96
                        · have hh : i.val-88<8 := by omega
                          have he : (⟨(i.val-88)+88,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-88+88=i.val; omega)
                          simpa only [he] using (c2_final_exact_chunk88 ⟨i.val-88,hh⟩ q)
                        ·
                          by_cases hh96 : i.val<104
                          · have hh : i.val-96<8 := by omega
                            have he : (⟨(i.val-96)+96,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-96+96=i.val; omega)
                            simpa only [he] using (c2_final_exact_chunk96 ⟨i.val-96,hh⟩ q)
                          ·
                            by_cases hh104 : i.val<112
                            · have hh : i.val-104<8 := by omega
                              have he : (⟨(i.val-104)+104,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-104+104=i.val; omega)
                              simpa only [he] using (c2_final_exact_chunk104 ⟨i.val-104,hh⟩ q)
                            ·
                              by_cases hh112 : i.val<120
                              · have hh : i.val-112<8 := by omega
                                have he : (⟨(i.val-112)+112,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-112+112=i.val; omega)
                                simpa only [he] using (c2_final_exact_chunk112 ⟨i.val-112,hh⟩ q)
                              ·
                                by_cases hh120 : i.val<128
                                · have hh : i.val-120<8 := by omega
                                  have he : (⟨(i.val-120)+120,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                                  simpa only [he] using (c2_final_exact_chunk120 ⟨i.val-120,hh⟩ q)
                                ·
                                  by_cases hh128 : i.val<136
                                  · have hh : i.val-128<8 := by omega
                                    have he : (⟨(i.val-128)+128,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-128+128=i.val; omega)
                                    simpa only [he] using (c2_final_exact_chunk128 ⟨i.val-128,hh⟩ q)
                                  ·
                                    by_cases hh136 : i.val<144
                                    · have hh : i.val-136<8 := by omega
                                      have he : (⟨(i.val-136)+136,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-136+136=i.val; omega)
                                      simpa only [he] using (c2_final_exact_chunk136 ⟨i.val-136,hh⟩ q)
                                    ·
                                      by_cases hh144 : i.val<152
                                      · have hh : i.val-144<8 := by omega
                                        have he : (⟨(i.val-144)+144,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                                        simpa only [he] using (c2_final_exact_chunk144 ⟨i.val-144,hh⟩ q)
                                      ·
                                        by_cases hh152 : i.val<160
                                        · have hh : i.val-152<8 := by omega
                                          have he : (⟨(i.val-152)+152,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-152+152=i.val; omega)
                                          simpa only [he] using (c2_final_exact_chunk152 ⟨i.val-152,hh⟩ q)
                                        ·
                                          by_cases hh160 : i.val<168
                                          · have hh : i.val-160<8 := by omega
                                            have he : (⟨(i.val-160)+160,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                                            simpa only [he] using (c2_final_exact_chunk160 ⟨i.val-160,hh⟩ q)
                                          ·
                                            by_cases hh168 : i.val<176
                                            · have hh : i.val-168<8 := by omega
                                              have he : (⟨(i.val-168)+168,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                                              simpa only [he] using (c2_final_exact_chunk168 ⟨i.val-168,hh⟩ q)
                                            ·
                                              by_cases hh176 : i.val<184
                                              · have hh : i.val-176<8 := by omega
                                                have he : (⟨(i.val-176)+176,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-176+176=i.val; omega)
                                                simpa only [he] using (c2_final_exact_chunk176 ⟨i.val-176,hh⟩ q)
                                              ·
                                                by_cases hh184 : i.val<192
                                                · have hh : i.val-184<8 := by omega
                                                  have he : (⟨(i.val-184)+184,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-184+184=i.val; omega)
                                                  simpa only [he] using (c2_final_exact_chunk184 ⟨i.val-184,hh⟩ q)
                                                ·
                                                  by_cases hh192 : i.val<200
                                                  · have hh : i.val-192<8 := by omega
                                                    have he : (⟨(i.val-192)+192,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                                                    simpa only [he] using (c2_final_exact_chunk192 ⟨i.val-192,hh⟩ q)
                                                  ·
                                                    by_cases hh200 : i.val<208
                                                    · have hh : i.val-200<8 := by omega
                                                      have he : (⟨(i.val-200)+200,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                                                      simpa only [he] using (c2_final_exact_chunk200 ⟨i.val-200,hh⟩ q)
                                                    ·
                                                      by_cases hh208 : i.val<216
                                                      · have hh : i.val-208<8 := by omega
                                                        have he : (⟨(i.val-208)+208,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-208+208=i.val; omega)
                                                        simpa only [he] using (c2_final_exact_chunk208 ⟨i.val-208,hh⟩ q)
                                                      ·
                                                        by_cases hh216 : i.val<224
                                                        · have hh : i.val-216<8 := by omega
                                                          have he : (⟨(i.val-216)+216,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                                                          simpa only [he] using (c2_final_exact_chunk216 ⟨i.val-216,hh⟩ q)
                                                        ·
                                                          by_cases hh224 : i.val<232
                                                          · have hh : i.val-224<8 := by omega
                                                            have he : (⟨(i.val-224)+224,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-224+224=i.val; omega)
                                                            simpa only [he] using (c2_final_exact_chunk224 ⟨i.val-224,hh⟩ q)
                                                          ·
                                                            by_cases hh232 : i.val<240
                                                            · have hh : i.val-232<8 := by omega
                                                              have he : (⟨(i.val-232)+232,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-232+232=i.val; omega)
                                                              simpa only [he] using (c2_final_exact_chunk232 ⟨i.val-232,hh⟩ q)
                                                            ·
                                                              by_cases hh240 : i.val<248
                                                              · have hh : i.val-240<8 := by omega
                                                                have he : (⟨(i.val-240)+240,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                                                                simpa only [he] using (c2_final_exact_chunk240 ⟨i.val-240,hh⟩ q)
                                                              ·
                                                                by_cases hh248 : i.val<256
                                                                · have hh : i.val-248<8 := by omega
                                                                  have he : (⟨(i.val-248)+248,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-248+248=i.val; omega)
                                                                  simpa only [he] using (c2_final_exact_chunk248 ⟨i.val-248,hh⟩ q)
                                                                ·
                                                                  by_cases hh256 : i.val<264
                                                                  · have hh : i.val-256<8 := by omega
                                                                    have he : (⟨(i.val-256)+256,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-256+256=i.val; omega)
                                                                    simpa only [he] using (c2_final_exact_chunk256 ⟨i.val-256,hh⟩ q)
                                                                  ·
                                                                    by_cases hh264 : i.val<272
                                                                    · have hh : i.val-264<8 := by omega
                                                                      have he : (⟨(i.val-264)+264,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-264+264=i.val; omega)
                                                                      simpa only [he] using (c2_final_exact_chunk264 ⟨i.val-264,hh⟩ q)
                                                                    ·
                                                                      by_cases hh272 : i.val<280
                                                                      · have hh : i.val-272<8 := by omega
                                                                        have he : (⟨(i.val-272)+272,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-272+272=i.val; omega)
                                                                        simpa only [he] using (c2_final_exact_chunk272 ⟨i.val-272,hh⟩ q)
                                                                      ·
                                                                        by_cases hh280 : i.val<288
                                                                        · have hh : i.val-280<8 := by omega
                                                                          have he : (⟨(i.val-280)+280,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-280+280=i.val; omega)
                                                                          simpa only [he] using (c2_final_exact_chunk280 ⟨i.val-280,hh⟩ q)
                                                                        ·
                                                                          by_cases hh288 : i.val<296
                                                                          · have hh : i.val-288<8 := by omega
                                                                            have he : (⟨(i.val-288)+288,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-288+288=i.val; omega)
                                                                            simpa only [he] using (c2_final_exact_chunk288 ⟨i.val-288,hh⟩ q)
                                                                          ·
                                                                            by_cases hh296 : i.val<304
                                                                            · have hh : i.val-296<8 := by omega
                                                                              have he : (⟨(i.val-296)+296,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-296+296=i.val; omega)
                                                                              simpa only [he] using (c2_final_exact_chunk296 ⟨i.val-296,hh⟩ q)
                                                                            ·
                                                                              by_cases hh304 : i.val<312
                                                                              · have hh : i.val-304<8 := by omega
                                                                                have he : (⟨(i.val-304)+304,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-304+304=i.val; omega)
                                                                                simpa only [he] using (c2_final_exact_chunk304 ⟨i.val-304,hh⟩ q)
                                                                              ·
                                                                                by_cases hh312 : i.val<320
                                                                                · have hh : i.val-312<8 := by omega
                                                                                  have he : (⟨(i.val-312)+312,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-312+312=i.val; omega)
                                                                                  simpa only [he] using (c2_final_exact_chunk312 ⟨i.val-312,hh⟩ q)
                                                                                ·
                                                                                  by_cases hh320 : i.val<328
                                                                                  · have hh : i.val-320<8 := by omega
                                                                                    have he : (⟨(i.val-320)+320,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-320+320=i.val; omega)
                                                                                    simpa only [he] using (c2_final_exact_chunk320 ⟨i.val-320,hh⟩ q)
                                                                                  ·
                                                                                    by_cases hh328 : i.val<336
                                                                                    · have hh : i.val-328<8 := by omega
                                                                                      have he : (⟨(i.val-328)+328,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-328+328=i.val; omega)
                                                                                      simpa only [he] using (c2_final_exact_chunk328 ⟨i.val-328,hh⟩ q)
                                                                                    ·
                                                                                      have hh : i.val-336<8 := by omega
                                                                                      have he : (⟨(i.val-336)+336,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-336+336=i.val; omega)
                                                                                      simpa only [he] using (c2_final_exact_chunk336 ⟨i.val-336,hh⟩ q)
#print axioms c2_final_exact
def c2Cert : CenterRows centerObs1 c2Raw where
  rows := c2Rows
  initial := c2_raw_init
  exact a q := by
    by_cases hq : q<19
    · exact c2_raw_exact a ⟨q,hq⟩
    · change c2Rows (arrStep (by decide : 0<344) c2RawTr 1 a q)=canonicalCenterMove centerObs1 (c2Rows a) q
      simp only [arrStep,if_neg hq,c2_raw_empty]
      have hn : (c2Rows a).flatMap (fun b => rowMove centerObs1 b q)=[] := by
        apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowMove,hq]
      rw [canonicalCenterMove,hn]; rfl

def c2Quotient : SelectorQuotient c2Raw c2Min where
  map := c2Map
  initial := c2_map_init
  step a q := by
    by_cases hq : q<19
    · exact c2_map_step a ⟨q,hq⟩
    · change c2Map (arrStep (by decide : 0<344) c2RawTr 1 a q)=arrStep (by decide : 0<145) c2Tr 1 (c2Map a) q
      simp only [arrStep,if_neg hq,c2_map_empty]
  final _ _ := rfl

theorem c2_finish_all (a : Fin 344) (c : Option Nat) :
    canonicalCenterFinish centerObs1 (c2Rows a) c=c2Signature (c2Map a) c := by
  by_cases hc : CenterValid c
  · have H := c2_final_exact a ⟨centerCode c,centerCode_lt c hc⟩
    simpa only [slot_code c hc] using H
  · unfold c2Signature
    rw [if_neg hc]
    have hn : (c2Rows a).flatMap (fun b => rowFinish centerObs1 b c)=[] := by
      apply List.flatMap_eq_nil_iff.mpr; intro b hb; simp [rowFinish,hc]
    rw [canonicalCenterFinish,hn]; rfl

def centerObs2 : HeadObs (Fin 145) := observedDFA c2Min c2Signature

theorem c2_semantic (w : Word) (h : Option Nat) :
    h∈Heads centerObs2 w ↔ h∈Heads (preObs centerObs1) w := by
  have H := center_rows_finish centerObs1 c2Raw c2Cert w h
  change h∈canonicalCenterFinish centerObs1 (c2Rows (c2Raw.run c2Raw.start w.pairs)) w.center ↔ _ at H
  rw [c2_finish_all] at H
  have hmap : c2Map (c2Raw.run c2Raw.start w.pairs)=c2Min.run c2Min.start w.pairs := by
    change c2Quotient.map (c2Raw.run c2Raw.start w.pairs)=c2Min.run c2Min.start w.pairs
    rw [quotient_run c2Raw c2Min c2Quotient,c2Quotient.initial]
  rw [hmap] at H
  change h∈c2Signature (obsRun (observedDFA c2Min c2Signature) c2Min.start w.pairs) w.center ↔ _
  rw [observed_run]
  exact H

#print axioms c2_finish_all
#print axioms c2_semantic

theorem c2_exact (w : Word) (h : Option Nat) :
    h∈Heads centerObs2 w ↔ ∃ v z, Link w v ∧ Link v z ∧ z.center=h := by
  rw [c2_semantic]
  unfold Heads
  rw [pre_exact]
  change (∃ v, Link w v ∧ h∈Heads centerObs1 v) ↔ _
  simp only [c1_exact]
  constructor
  · rintro ⟨v,hv,z,hz,he⟩
    exact ⟨v,z,hv,hz,he⟩
  · rintro ⟨v,z,hv,hz,he⟩
    exact ⟨v,hv,z,hz,he⟩

theorem c2_residual {xs ys : List Nat}
    (h : c2Min.run c2Min.start xs=c2Min.run c2Min.start ys) : HeadResidual centerObs2 xs ys := by
  intro tail c z
  change z∈c2Signature (obsRun (observedDFA c2Min c2Signature) c2Min.start (xs++tail)) c ↔
    z∈c2Signature (obsRun (observedDFA c2Min c2Signature) c2Min.start (ys++tail)) c
  rw [observed_run,observed_run,DFA.run_append,DFA.run_append,h]
#print axioms c2_exact
#print axioms c2_residual
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
