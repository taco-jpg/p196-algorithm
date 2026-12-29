import HybridProfileRankChecks1
import HybridProfileRankChecks2
import HybridProfileRankChecks3
import HybridProfileRankChecks4
import HybridProfileRankChecks5
import HybridProfileRankChecks6
import HybridProfileRankChecks7
import HybridProfileRankChecks8
import HybridProfileRankChecks9
import HybridProfileRankChecks10
import HybridProfileRankChecks11
import HybridProfileRankChecks12
import HybridProfileRankChecks13
import HybridProfileRankChecks14
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_hybrid_rank_cert : ∀ (i : Fin 223) (z : Fin 11), fullIndividualCheck i z=true ∧ FullGroupEvidence i z := by
  intro i z
  have hbound := i.isLt
  by_cases hh0 : i.val<4
  · have hh : i.val-0<4 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (full_hybrid_rank_chunk0 ⟨i.val-0,hh⟩ z)
  ·
    by_cases hh4 : i.val<8
    · have hh : i.val-4<4 := by omega
      have he : (⟨(i.val-4)+4,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-4+4=i.val; omega)
      simpa only [he] using (full_hybrid_rank_chunk4 ⟨i.val-4,hh⟩ z)
    ·
      by_cases hh8 : i.val<12
      · have hh : i.val-8<4 := by omega
        have he : (⟨(i.val-8)+8,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-8+8=i.val; omega)
        simpa only [he] using (full_hybrid_rank_chunk8 ⟨i.val-8,hh⟩ z)
      ·
        by_cases hh12 : i.val<16
        · have hh : i.val-12<4 := by omega
          have he : (⟨(i.val-12)+12,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-12+12=i.val; omega)
          simpa only [he] using (full_hybrid_rank_chunk12 ⟨i.val-12,hh⟩ z)
        ·
          by_cases hh16 : i.val<20
          · have hh : i.val-16<4 := by omega
            have he : (⟨(i.val-16)+16,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-16+16=i.val; omega)
            simpa only [he] using (full_hybrid_rank_chunk16 ⟨i.val-16,hh⟩ z)
          ·
            by_cases hh20 : i.val<24
            · have hh : i.val-20<4 := by omega
              have he : (⟨(i.val-20)+20,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-20+20=i.val; omega)
              simpa only [he] using (full_hybrid_rank_chunk20 ⟨i.val-20,hh⟩ z)
            ·
              by_cases hh24 : i.val<28
              · have hh : i.val-24<4 := by omega
                have he : (⟨(i.val-24)+24,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-24+24=i.val; omega)
                simpa only [he] using (full_hybrid_rank_chunk24 ⟨i.val-24,hh⟩ z)
              ·
                by_cases hh28 : i.val<32
                · have hh : i.val-28<4 := by omega
                  have he : (⟨(i.val-28)+28,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-28+28=i.val; omega)
                  simpa only [he] using (full_hybrid_rank_chunk28 ⟨i.val-28,hh⟩ z)
                ·
                  by_cases hh32 : i.val<36
                  · have hh : i.val-32<4 := by omega
                    have he : (⟨(i.val-32)+32,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-32+32=i.val; omega)
                    simpa only [he] using (full_hybrid_rank_chunk32 ⟨i.val-32,hh⟩ z)
                  ·
                    by_cases hh36 : i.val<40
                    · have hh : i.val-36<4 := by omega
                      have he : (⟨(i.val-36)+36,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-36+36=i.val; omega)
                      simpa only [he] using (full_hybrid_rank_chunk36 ⟨i.val-36,hh⟩ z)
                    ·
                      by_cases hh40 : i.val<44
                      · have hh : i.val-40<4 := by omega
                        have he : (⟨(i.val-40)+40,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-40+40=i.val; omega)
                        simpa only [he] using (full_hybrid_rank_chunk40 ⟨i.val-40,hh⟩ z)
                      ·
                        by_cases hh44 : i.val<48
                        · have hh : i.val-44<4 := by omega
                          have he : (⟨(i.val-44)+44,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-44+44=i.val; omega)
                          simpa only [he] using (full_hybrid_rank_chunk44 ⟨i.val-44,hh⟩ z)
                        ·
                          by_cases hh48 : i.val<52
                          · have hh : i.val-48<4 := by omega
                            have he : (⟨(i.val-48)+48,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-48+48=i.val; omega)
                            simpa only [he] using (full_hybrid_rank_chunk48 ⟨i.val-48,hh⟩ z)
                          ·
                            by_cases hh52 : i.val<56
                            · have hh : i.val-52<4 := by omega
                              have he : (⟨(i.val-52)+52,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-52+52=i.val; omega)
                              simpa only [he] using (full_hybrid_rank_chunk52 ⟨i.val-52,hh⟩ z)
                            ·
                              by_cases hh56 : i.val<60
                              · have hh : i.val-56<4 := by omega
                                have he : (⟨(i.val-56)+56,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-56+56=i.val; omega)
                                simpa only [he] using (full_hybrid_rank_chunk56 ⟨i.val-56,hh⟩ z)
                              ·
                                by_cases hh60 : i.val<64
                                · have hh : i.val-60<4 := by omega
                                  have he : (⟨(i.val-60)+60,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-60+60=i.val; omega)
                                  simpa only [he] using (full_hybrid_rank_chunk60 ⟨i.val-60,hh⟩ z)
                                ·
                                  by_cases hh64 : i.val<68
                                  · have hh : i.val-64<4 := by omega
                                    have he : (⟨(i.val-64)+64,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-64+64=i.val; omega)
                                    simpa only [he] using (full_hybrid_rank_chunk64 ⟨i.val-64,hh⟩ z)
                                  ·
                                    by_cases hh68 : i.val<72
                                    · have hh : i.val-68<4 := by omega
                                      have he : (⟨(i.val-68)+68,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-68+68=i.val; omega)
                                      simpa only [he] using (full_hybrid_rank_chunk68 ⟨i.val-68,hh⟩ z)
                                    ·
                                      by_cases hh72 : i.val<76
                                      · have hh : i.val-72<4 := by omega
                                        have he : (⟨(i.val-72)+72,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-72+72=i.val; omega)
                                        simpa only [he] using (full_hybrid_rank_chunk72 ⟨i.val-72,hh⟩ z)
                                      ·
                                        by_cases hh76 : i.val<80
                                        · have hh : i.val-76<4 := by omega
                                          have he : (⟨(i.val-76)+76,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-76+76=i.val; omega)
                                          simpa only [he] using (full_hybrid_rank_chunk76 ⟨i.val-76,hh⟩ z)
                                        ·
                                          by_cases hh80 : i.val<84
                                          · have hh : i.val-80<4 := by omega
                                            have he : (⟨(i.val-80)+80,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-80+80=i.val; omega)
                                            simpa only [he] using (full_hybrid_rank_chunk80 ⟨i.val-80,hh⟩ z)
                                          ·
                                            by_cases hh84 : i.val<88
                                            · have hh : i.val-84<4 := by omega
                                              have he : (⟨(i.val-84)+84,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-84+84=i.val; omega)
                                              simpa only [he] using (full_hybrid_rank_chunk84 ⟨i.val-84,hh⟩ z)
                                            ·
                                              by_cases hh88 : i.val<92
                                              · have hh : i.val-88<4 := by omega
                                                have he : (⟨(i.val-88)+88,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-88+88=i.val; omega)
                                                simpa only [he] using (full_hybrid_rank_chunk88 ⟨i.val-88,hh⟩ z)
                                              ·
                                                by_cases hh92 : i.val<96
                                                · have hh : i.val-92<4 := by omega
                                                  have he : (⟨(i.val-92)+92,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-92+92=i.val; omega)
                                                  simpa only [he] using (full_hybrid_rank_chunk92 ⟨i.val-92,hh⟩ z)
                                                ·
                                                  by_cases hh96 : i.val<100
                                                  · have hh : i.val-96<4 := by omega
                                                    have he : (⟨(i.val-96)+96,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-96+96=i.val; omega)
                                                    simpa only [he] using (full_hybrid_rank_chunk96 ⟨i.val-96,hh⟩ z)
                                                  ·
                                                    by_cases hh100 : i.val<104
                                                    · have hh : i.val-100<4 := by omega
                                                      have he : (⟨(i.val-100)+100,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-100+100=i.val; omega)
                                                      simpa only [he] using (full_hybrid_rank_chunk100 ⟨i.val-100,hh⟩ z)
                                                    ·
                                                      by_cases hh104 : i.val<108
                                                      · have hh : i.val-104<4 := by omega
                                                        have he : (⟨(i.val-104)+104,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-104+104=i.val; omega)
                                                        simpa only [he] using (full_hybrid_rank_chunk104 ⟨i.val-104,hh⟩ z)
                                                      ·
                                                        by_cases hh108 : i.val<112
                                                        · have hh : i.val-108<4 := by omega
                                                          have he : (⟨(i.val-108)+108,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-108+108=i.val; omega)
                                                          simpa only [he] using (full_hybrid_rank_chunk108 ⟨i.val-108,hh⟩ z)
                                                        ·
                                                          by_cases hh112 : i.val<116
                                                          · have hh : i.val-112<4 := by omega
                                                            have he : (⟨(i.val-112)+112,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-112+112=i.val; omega)
                                                            simpa only [he] using (full_hybrid_rank_chunk112 ⟨i.val-112,hh⟩ z)
                                                          ·
                                                            by_cases hh116 : i.val<120
                                                            · have hh : i.val-116<4 := by omega
                                                              have he : (⟨(i.val-116)+116,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-116+116=i.val; omega)
                                                              simpa only [he] using (full_hybrid_rank_chunk116 ⟨i.val-116,hh⟩ z)
                                                            ·
                                                              by_cases hh120 : i.val<124
                                                              · have hh : i.val-120<4 := by omega
                                                                have he : (⟨(i.val-120)+120,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                                                                simpa only [he] using (full_hybrid_rank_chunk120 ⟨i.val-120,hh⟩ z)
                                                              ·
                                                                by_cases hh124 : i.val<128
                                                                · have hh : i.val-124<4 := by omega
                                                                  have he : (⟨(i.val-124)+124,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-124+124=i.val; omega)
                                                                  simpa only [he] using (full_hybrid_rank_chunk124 ⟨i.val-124,hh⟩ z)
                                                                ·
                                                                  by_cases hh128 : i.val<132
                                                                  · have hh : i.val-128<4 := by omega
                                                                    have he : (⟨(i.val-128)+128,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-128+128=i.val; omega)
                                                                    simpa only [he] using (full_hybrid_rank_chunk128 ⟨i.val-128,hh⟩ z)
                                                                  ·
                                                                    by_cases hh132 : i.val<136
                                                                    · have hh : i.val-132<4 := by omega
                                                                      have he : (⟨(i.val-132)+132,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-132+132=i.val; omega)
                                                                      simpa only [he] using (full_hybrid_rank_chunk132 ⟨i.val-132,hh⟩ z)
                                                                    ·
                                                                      by_cases hh136 : i.val<140
                                                                      · have hh : i.val-136<4 := by omega
                                                                        have he : (⟨(i.val-136)+136,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-136+136=i.val; omega)
                                                                        simpa only [he] using (full_hybrid_rank_chunk136 ⟨i.val-136,hh⟩ z)
                                                                      ·
                                                                        by_cases hh140 : i.val<144
                                                                        · have hh : i.val-140<4 := by omega
                                                                          have he : (⟨(i.val-140)+140,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-140+140=i.val; omega)
                                                                          simpa only [he] using (full_hybrid_rank_chunk140 ⟨i.val-140,hh⟩ z)
                                                                        ·
                                                                          by_cases hh144 : i.val<148
                                                                          · have hh : i.val-144<4 := by omega
                                                                            have he : (⟨(i.val-144)+144,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-144+144=i.val; omega)
                                                                            simpa only [he] using (full_hybrid_rank_chunk144 ⟨i.val-144,hh⟩ z)
                                                                          ·
                                                                            by_cases hh148 : i.val<152
                                                                            · have hh : i.val-148<4 := by omega
                                                                              have he : (⟨(i.val-148)+148,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-148+148=i.val; omega)
                                                                              simpa only [he] using (full_hybrid_rank_chunk148 ⟨i.val-148,hh⟩ z)
                                                                            ·
                                                                              by_cases hh152 : i.val<156
                                                                              · have hh : i.val-152<4 := by omega
                                                                                have he : (⟨(i.val-152)+152,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-152+152=i.val; omega)
                                                                                simpa only [he] using (full_hybrid_rank_chunk152 ⟨i.val-152,hh⟩ z)
                                                                              ·
                                                                                by_cases hh156 : i.val<160
                                                                                · have hh : i.val-156<4 := by omega
                                                                                  have he : (⟨(i.val-156)+156,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-156+156=i.val; omega)
                                                                                  simpa only [he] using (full_hybrid_rank_chunk156 ⟨i.val-156,hh⟩ z)
                                                                                ·
                                                                                  by_cases hh160 : i.val<164
                                                                                  · have hh : i.val-160<4 := by omega
                                                                                    have he : (⟨(i.val-160)+160,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                                                                                    simpa only [he] using (full_hybrid_rank_chunk160 ⟨i.val-160,hh⟩ z)
                                                                                  ·
                                                                                    by_cases hh164 : i.val<168
                                                                                    · have hh : i.val-164<4 := by omega
                                                                                      have he : (⟨(i.val-164)+164,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-164+164=i.val; omega)
                                                                                      simpa only [he] using (full_hybrid_rank_chunk164 ⟨i.val-164,hh⟩ z)
                                                                                    ·
                                                                                      by_cases hh168 : i.val<172
                                                                                      · have hh : i.val-168<4 := by omega
                                                                                        have he : (⟨(i.val-168)+168,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-168+168=i.val; omega)
                                                                                        simpa only [he] using (full_hybrid_rank_chunk168 ⟨i.val-168,hh⟩ z)
                                                                                      ·
                                                                                        by_cases hh172 : i.val<176
                                                                                        · have hh : i.val-172<4 := by omega
                                                                                          have he : (⟨(i.val-172)+172,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-172+172=i.val; omega)
                                                                                          simpa only [he] using (full_hybrid_rank_chunk172 ⟨i.val-172,hh⟩ z)
                                                                                        ·
                                                                                          by_cases hh176 : i.val<180
                                                                                          · have hh : i.val-176<4 := by omega
                                                                                            have he : (⟨(i.val-176)+176,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-176+176=i.val; omega)
                                                                                            simpa only [he] using (full_hybrid_rank_chunk176 ⟨i.val-176,hh⟩ z)
                                                                                          ·
                                                                                            by_cases hh180 : i.val<184
                                                                                            · have hh : i.val-180<4 := by omega
                                                                                              have he : (⟨(i.val-180)+180,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                                                                                              simpa only [he] using (full_hybrid_rank_chunk180 ⟨i.val-180,hh⟩ z)
                                                                                            ·
                                                                                              by_cases hh184 : i.val<188
                                                                                              · have hh : i.val-184<4 := by omega
                                                                                                have he : (⟨(i.val-184)+184,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-184+184=i.val; omega)
                                                                                                simpa only [he] using (full_hybrid_rank_chunk184 ⟨i.val-184,hh⟩ z)
                                                                                              ·
                                                                                                by_cases hh188 : i.val<192
                                                                                                · have hh : i.val-188<4 := by omega
                                                                                                  have he : (⟨(i.val-188)+188,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-188+188=i.val; omega)
                                                                                                  simpa only [he] using (full_hybrid_rank_chunk188 ⟨i.val-188,hh⟩ z)
                                                                                                ·
                                                                                                  by_cases hh192 : i.val<196
                                                                                                  · have hh : i.val-192<4 := by omega
                                                                                                    have he : (⟨(i.val-192)+192,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-192+192=i.val; omega)
                                                                                                    simpa only [he] using (full_hybrid_rank_chunk192 ⟨i.val-192,hh⟩ z)
                                                                                                  ·
                                                                                                    by_cases hh196 : i.val<200
                                                                                                    · have hh : i.val-196<4 := by omega
                                                                                                      have he : (⟨(i.val-196)+196,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-196+196=i.val; omega)
                                                                                                      simpa only [he] using (full_hybrid_rank_chunk196 ⟨i.val-196,hh⟩ z)
                                                                                                    ·
                                                                                                      by_cases hh200 : i.val<204
                                                                                                      · have hh : i.val-200<4 := by omega
                                                                                                        have he : (⟨(i.val-200)+200,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                                                                                                        simpa only [he] using (full_hybrid_rank_chunk200 ⟨i.val-200,hh⟩ z)
                                                                                                      ·
                                                                                                        by_cases hh204 : i.val<208
                                                                                                        · have hh : i.val-204<4 := by omega
                                                                                                          have he : (⟨(i.val-204)+204,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-204+204=i.val; omega)
                                                                                                          simpa only [he] using (full_hybrid_rank_chunk204 ⟨i.val-204,hh⟩ z)
                                                                                                        ·
                                                                                                          by_cases hh208 : i.val<212
                                                                                                          · have hh : i.val-208<4 := by omega
                                                                                                            have he : (⟨(i.val-208)+208,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-208+208=i.val; omega)
                                                                                                            simpa only [he] using (full_hybrid_rank_chunk208 ⟨i.val-208,hh⟩ z)
                                                                                                          ·
                                                                                                            by_cases hh212 : i.val<216
                                                                                                            · have hh : i.val-212<4 := by omega
                                                                                                              have he : (⟨(i.val-212)+212,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-212+212=i.val; omega)
                                                                                                              simpa only [he] using (full_hybrid_rank_chunk212 ⟨i.val-212,hh⟩ z)
                                                                                                            ·
                                                                                                              by_cases hh216 : i.val<220
                                                                                                              · have hh : i.val-216<4 := by omega
                                                                                                                have he : (⟨(i.val-216)+216,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-216+216=i.val; omega)
                                                                                                                simpa only [he] using (full_hybrid_rank_chunk216 ⟨i.val-216,hh⟩ z)
                                                                                                              ·
                                                                                                                have hh : i.val-220<3 := by omega
                                                                                                                have he : (⟨(i.val-220)+220,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-220+220=i.val; omega)
                                                                                                                simpa only [he] using (full_hybrid_rank_chunk220 ⟨i.val-220,hh⟩ z)
#print axioms full_hybrid_rank_cert
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
