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
import Center2MapStepChecks2
import Center2MapStepChecks3
import Center2MapStepChecks4
import Center2MapStepChecks5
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
              by_cases hh120 : i.val<140
              · have hh : i.val-120<20 := by omega
                have he : (⟨(i.val-120)+120,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                simpa only [he] using (c2_map_step_chunk120 ⟨i.val-120,hh⟩ q)
              ·
                by_cases hh140 : i.val<160
                · have hh : i.val-140<20 := by omega
                  have he : (⟨(i.val-140)+140,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-140+140=i.val; omega)
                  simpa only [he] using (c2_map_step_chunk140 ⟨i.val-140,hh⟩ q)
                ·
                  by_cases hh160 : i.val<180
                  · have hh : i.val-160<20 := by omega
                    have he : (⟨(i.val-160)+160,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                    simpa only [he] using (c2_map_step_chunk160 ⟨i.val-160,hh⟩ q)
                  ·
                    by_cases hh180 : i.val<200
                    · have hh : i.val-180<20 := by omega
                      have he : (⟨(i.val-180)+180,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                      simpa only [he] using (c2_map_step_chunk180 ⟨i.val-180,hh⟩ q)
                    ·
                      by_cases hh200 : i.val<220
                      · have hh : i.val-200<20 := by omega
                        have he : (⟨(i.val-200)+200,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                        simpa only [he] using (c2_map_step_chunk200 ⟨i.val-200,hh⟩ q)
                      ·
                        by_cases hh220 : i.val<240
                        · have hh : i.val-220<20 := by omega
                          have he : (⟨(i.val-220)+220,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-220+220=i.val; omega)
                          simpa only [he] using (c2_map_step_chunk220 ⟨i.val-220,hh⟩ q)
                        ·
                          by_cases hh240 : i.val<260
                          · have hh : i.val-240<20 := by omega
                            have he : (⟨(i.val-240)+240,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-240+240=i.val; omega)
                            simpa only [he] using (c2_map_step_chunk240 ⟨i.val-240,hh⟩ q)
                          ·
                            by_cases hh260 : i.val<280
                            · have hh : i.val-260<20 := by omega
                              have he : (⟨(i.val-260)+260,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-260+260=i.val; omega)
                              simpa only [he] using (c2_map_step_chunk260 ⟨i.val-260,hh⟩ q)
                            ·
                              by_cases hh280 : i.val<300
                              · have hh : i.val-280<20 := by omega
                                have he : (⟨(i.val-280)+280,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-280+280=i.val; omega)
                                simpa only [he] using (c2_map_step_chunk280 ⟨i.val-280,hh⟩ q)
                              ·
                                by_cases hh300 : i.val<320
                                · have hh : i.val-300<20 := by omega
                                  have he : (⟨(i.val-300)+300,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-300+300=i.val; omega)
                                  simpa only [he] using (c2_map_step_chunk300 ⟨i.val-300,hh⟩ q)
                                ·
                                  by_cases hh320 : i.val<340
                                  · have hh : i.val-320<20 := by omega
                                    have he : (⟨(i.val-320)+320,by omega⟩ : Fin 344)=i := Fin.ext (by change i.val-320+320=i.val; omega)
                                    simpa only [he] using (c2_map_step_chunk320 ⟨i.val-320,hh⟩ q)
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
