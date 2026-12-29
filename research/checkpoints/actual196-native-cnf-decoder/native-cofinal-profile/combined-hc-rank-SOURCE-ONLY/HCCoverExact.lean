import HCCoverDense6Exact
import HCCoverDense22Exact
import HCCoverChecks1
import HCCoverChecks2
import HCCoverChecks3
import HCCoverChecks4
import HCCoverChecks5
import HCCoverChecks6
import HCCoverChecks7
import HCCoverChecks8
import HCCoverChecks9
import HCCoverChecks10
import HCCoverChecks11
import HCCoverChecks12
import HCCoverChecks13
import HCCoverChecks14
import HCCoverChecks15
import HCCoverChecks16
import HCCoverChecks17
import HCCoverChecks18
import HCCoverChecks19
import HCCoverChecks20
import HCCoverChecks21
import HCCoverChecks22
import HCCoverChecks23
import HCCoverChecks24
import HCCoverChecks25
import HCCoverChecks26
import HCCoverChecks27
import HCCoverChecks28
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hc_cover_cert : ∀ (a : Fin 223), hcOldCoverCheck a=true := by
  intro a
  have hbound := a.isLt
  by_cases hh0 : a.val<6
  · have hh : a.val-0<6 := by omega
    have he : (⟨(a.val-0)+0,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-0+0=a.val; omega)
    simpa only [he] using (hc_cover_chunk0 ⟨a.val-0,hh⟩)
  ·
    by_cases hh6 : a.val<7
    · have hh : a.val-6<1 := by omega
      have he : (⟨(a.val-6)+6,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-6+6=a.val; omega)
      simpa only [he] using (hc_cover_chunk6 ⟨a.val-6,hh⟩)
    ·
      by_cases hh7 : a.val<12
      · have hh : a.val-7<5 := by omega
        have he : (⟨(a.val-7)+7,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-7+7=a.val; omega)
        simpa only [he] using (hc_cover_chunk7 ⟨a.val-7,hh⟩)
      ·
        by_cases hh12 : a.val<15
        · have hh : a.val-12<3 := by omega
          have he : (⟨(a.val-12)+12,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-12+12=a.val; omega)
          simpa only [he] using (hc_cover_chunk12 ⟨a.val-12,hh⟩)
        ·
          by_cases hh15 : a.val<17
          · have hh : a.val-15<2 := by omega
            have he : (⟨(a.val-15)+15,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-15+15=a.val; omega)
            simpa only [he] using (hc_cover_chunk15 ⟨a.val-15,hh⟩)
          ·
            by_cases hh17 : a.val<21
            · have hh : a.val-17<4 := by omega
              have he : (⟨(a.val-17)+17,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-17+17=a.val; omega)
              simpa only [he] using (hc_cover_chunk17 ⟨a.val-17,hh⟩)
            ·
              by_cases hh21 : a.val<22
              · have hh : a.val-21<1 := by omega
                have he : (⟨(a.val-21)+21,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-21+21=a.val; omega)
                simpa only [he] using (hc_cover_chunk21 ⟨a.val-21,hh⟩)
              ·
                by_cases hh22 : a.val<23
                · have hh : a.val-22<1 := by omega
                  have he : (⟨(a.val-22)+22,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-22+22=a.val; omega)
                  simpa only [he] using (hc_cover_chunk22 ⟨a.val-22,hh⟩)
                ·
                  by_cases hh23 : a.val<28
                  · have hh : a.val-23<5 := by omega
                    have he : (⟨(a.val-23)+23,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-23+23=a.val; omega)
                    simpa only [he] using (hc_cover_chunk23 ⟨a.val-23,hh⟩)
                  ·
                    by_cases hh28 : a.val<29
                    · have hh : a.val-28<1 := by omega
                      have he : (⟨(a.val-28)+28,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-28+28=a.val; omega)
                      simpa only [he] using (hc_cover_chunk28 ⟨a.val-28,hh⟩)
                    ·
                      by_cases hh29 : a.val<32
                      · have hh : a.val-29<3 := by omega
                        have he : (⟨(a.val-29)+29,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-29+29=a.val; omega)
                        simpa only [he] using (hc_cover_chunk29 ⟨a.val-29,hh⟩)
                      ·
                        by_cases hh32 : a.val<33
                        · have hh : a.val-32<1 := by omega
                          have he : (⟨(a.val-32)+32,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-32+32=a.val; omega)
                          simpa only [he] using (hc_cover_chunk32 ⟨a.val-32,hh⟩)
                        ·
                          by_cases hh33 : a.val<34
                          · have hh : a.val-33<1 := by omega
                            have he : (⟨(a.val-33)+33,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-33+33=a.val; omega)
                            simpa only [he] using (hc_cover_chunk33 ⟨a.val-33,hh⟩)
                          ·
                            by_cases hh34 : a.val<35
                            · have hh : a.val-34<1 := by omega
                              have he : (⟨(a.val-34)+34,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-34+34=a.val; omega)
                              simpa only [he] using (hc_cover_chunk34 ⟨a.val-34,hh⟩)
                            ·
                              by_cases hh35 : a.val<36
                              · have hh : a.val-35<1 := by omega
                                have he : (⟨(a.val-35)+35,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-35+35=a.val; omega)
                                simpa only [he] using (hc_cover_chunk35 ⟨a.val-35,hh⟩)
                              ·
                                by_cases hh36 : a.val<37
                                · have hh : a.val-36<1 := by omega
                                  have he : (⟨(a.val-36)+36,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-36+36=a.val; omega)
                                  simpa only [he] using (hc_cover_chunk36 ⟨a.val-36,hh⟩)
                                ·
                                  by_cases hh37 : a.val<38
                                  · have hh : a.val-37<1 := by omega
                                    have he : (⟨(a.val-37)+37,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-37+37=a.val; omega)
                                    simpa only [he] using (hc_cover_chunk37 ⟨a.val-37,hh⟩)
                                  ·
                                    by_cases hh38 : a.val<39
                                    · have hh : a.val-38<1 := by omega
                                      have he : (⟨(a.val-38)+38,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-38+38=a.val; omega)
                                      simpa only [he] using (hc_cover_chunk38 ⟨a.val-38,hh⟩)
                                    ·
                                      by_cases hh39 : a.val<40
                                      · have hh : a.val-39<1 := by omega
                                        have he : (⟨(a.val-39)+39,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-39+39=a.val; omega)
                                        simpa only [he] using (hc_cover_chunk39 ⟨a.val-39,hh⟩)
                                      ·
                                        by_cases hh40 : a.val<41
                                        · have hh : a.val-40<1 := by omega
                                          have he : (⟨(a.val-40)+40,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-40+40=a.val; omega)
                                          simpa only [he] using (hc_cover_chunk40 ⟨a.val-40,hh⟩)
                                        ·
                                          by_cases hh41 : a.val<43
                                          · have hh : a.val-41<2 := by omega
                                            have he : (⟨(a.val-41)+41,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-41+41=a.val; omega)
                                            simpa only [he] using (hc_cover_chunk41 ⟨a.val-41,hh⟩)
                                          ·
                                            by_cases hh43 : a.val<46
                                            · have hh : a.val-43<3 := by omega
                                              have he : (⟨(a.val-43)+43,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-43+43=a.val; omega)
                                              simpa only [he] using (hc_cover_chunk43 ⟨a.val-43,hh⟩)
                                            ·
                                              by_cases hh46 : a.val<49
                                              · have hh : a.val-46<3 := by omega
                                                have he : (⟨(a.val-46)+46,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-46+46=a.val; omega)
                                                simpa only [he] using (hc_cover_chunk46 ⟨a.val-46,hh⟩)
                                              ·
                                                by_cases hh49 : a.val<51
                                                · have hh : a.val-49<2 := by omega
                                                  have he : (⟨(a.val-49)+49,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-49+49=a.val; omega)
                                                  simpa only [he] using (hc_cover_chunk49 ⟨a.val-49,hh⟩)
                                                ·
                                                  by_cases hh51 : a.val<53
                                                  · have hh : a.val-51<2 := by omega
                                                    have he : (⟨(a.val-51)+51,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-51+51=a.val; omega)
                                                    simpa only [he] using (hc_cover_chunk51 ⟨a.val-51,hh⟩)
                                                  ·
                                                    by_cases hh53 : a.val<56
                                                    · have hh : a.val-53<3 := by omega
                                                      have he : (⟨(a.val-53)+53,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-53+53=a.val; omega)
                                                      simpa only [he] using (hc_cover_chunk53 ⟨a.val-53,hh⟩)
                                                    ·
                                                      by_cases hh56 : a.val<59
                                                      · have hh : a.val-56<3 := by omega
                                                        have he : (⟨(a.val-56)+56,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-56+56=a.val; omega)
                                                        simpa only [he] using (hc_cover_chunk56 ⟨a.val-56,hh⟩)
                                                      ·
                                                        by_cases hh59 : a.val<60
                                                        · have hh : a.val-59<1 := by omega
                                                          have he : (⟨(a.val-59)+59,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-59+59=a.val; omega)
                                                          simpa only [he] using (hc_cover_chunk59 ⟨a.val-59,hh⟩)
                                                        ·
                                                          by_cases hh60 : a.val<63
                                                          · have hh : a.val-60<3 := by omega
                                                            have he : (⟨(a.val-60)+60,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-60+60=a.val; omega)
                                                            simpa only [he] using (hc_cover_chunk60 ⟨a.val-60,hh⟩)
                                                          ·
                                                            by_cases hh63 : a.val<66
                                                            · have hh : a.val-63<3 := by omega
                                                              have he : (⟨(a.val-63)+63,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-63+63=a.val; omega)
                                                              simpa only [he] using (hc_cover_chunk63 ⟨a.val-63,hh⟩)
                                                            ·
                                                              by_cases hh66 : a.val<70
                                                              · have hh : a.val-66<4 := by omega
                                                                have he : (⟨(a.val-66)+66,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-66+66=a.val; omega)
                                                                simpa only [he] using (hc_cover_chunk66 ⟨a.val-66,hh⟩)
                                                              ·
                                                                by_cases hh70 : a.val<71
                                                                · have hh : a.val-70<1 := by omega
                                                                  have he : (⟨(a.val-70)+70,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-70+70=a.val; omega)
                                                                  simpa only [he] using (hc_cover_chunk70 ⟨a.val-70,hh⟩)
                                                                ·
                                                                  by_cases hh71 : a.val<72
                                                                  · have hh : a.val-71<1 := by omega
                                                                    have he : (⟨(a.val-71)+71,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-71+71=a.val; omega)
                                                                    simpa only [he] using (hc_cover_chunk71 ⟨a.val-71,hh⟩)
                                                                  ·
                                                                    by_cases hh72 : a.val<75
                                                                    · have hh : a.val-72<3 := by omega
                                                                      have he : (⟨(a.val-72)+72,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-72+72=a.val; omega)
                                                                      simpa only [he] using (hc_cover_chunk72 ⟨a.val-72,hh⟩)
                                                                    ·
                                                                      by_cases hh75 : a.val<76
                                                                      · have hh : a.val-75<1 := by omega
                                                                        have he : (⟨(a.val-75)+75,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-75+75=a.val; omega)
                                                                        simpa only [he] using (hc_cover_chunk75 ⟨a.val-75,hh⟩)
                                                                      ·
                                                                        by_cases hh76 : a.val<80
                                                                        · have hh : a.val-76<4 := by omega
                                                                          have he : (⟨(a.val-76)+76,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-76+76=a.val; omega)
                                                                          simpa only [he] using (hc_cover_chunk76 ⟨a.val-76,hh⟩)
                                                                        ·
                                                                          by_cases hh80 : a.val<88
                                                                          · have hh : a.val-80<8 := by omega
                                                                            have he : (⟨(a.val-80)+80,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-80+80=a.val; omega)
                                                                            simpa only [he] using (hc_cover_chunk80 ⟨a.val-80,hh⟩)
                                                                          ·
                                                                            by_cases hh88 : a.val<93
                                                                            · have hh : a.val-88<5 := by omega
                                                                              have he : (⟨(a.val-88)+88,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-88+88=a.val; omega)
                                                                              simpa only [he] using (hc_cover_chunk88 ⟨a.val-88,hh⟩)
                                                                            ·
                                                                              by_cases hh93 : a.val<94
                                                                              · have hh : a.val-93<1 := by omega
                                                                                have he : (⟨(a.val-93)+93,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-93+93=a.val; omega)
                                                                                simpa only [he] using (hc_cover_chunk93 ⟨a.val-93,hh⟩)
                                                                              ·
                                                                                by_cases hh94 : a.val<95
                                                                                · have hh : a.val-94<1 := by omega
                                                                                  have he : (⟨(a.val-94)+94,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-94+94=a.val; omega)
                                                                                  simpa only [he] using (hc_cover_chunk94 ⟨a.val-94,hh⟩)
                                                                                ·
                                                                                  by_cases hh95 : a.val<96
                                                                                  · have hh : a.val-95<1 := by omega
                                                                                    have he : (⟨(a.val-95)+95,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-95+95=a.val; omega)
                                                                                    simpa only [he] using (hc_cover_chunk95 ⟨a.val-95,hh⟩)
                                                                                  ·
                                                                                    by_cases hh96 : a.val<99
                                                                                    · have hh : a.val-96<3 := by omega
                                                                                      have he : (⟨(a.val-96)+96,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-96+96=a.val; omega)
                                                                                      simpa only [he] using (hc_cover_chunk96 ⟨a.val-96,hh⟩)
                                                                                    ·
                                                                                      by_cases hh99 : a.val<107
                                                                                      · have hh : a.val-99<8 := by omega
                                                                                        have he : (⟨(a.val-99)+99,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-99+99=a.val; omega)
                                                                                        simpa only [he] using (hc_cover_chunk99 ⟨a.val-99,hh⟩)
                                                                                      ·
                                                                                        by_cases hh107 : a.val<115
                                                                                        · have hh : a.val-107<8 := by omega
                                                                                          have he : (⟨(a.val-107)+107,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-107+107=a.val; omega)
                                                                                          simpa only [he] using (hc_cover_chunk107 ⟨a.val-107,hh⟩)
                                                                                        ·
                                                                                          by_cases hh115 : a.val<123
                                                                                          · have hh : a.val-115<8 := by omega
                                                                                            have he : (⟨(a.val-115)+115,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-115+115=a.val; omega)
                                                                                            simpa only [he] using (hc_cover_chunk115 ⟨a.val-115,hh⟩)
                                                                                          ·
                                                                                            by_cases hh123 : a.val<131
                                                                                            · have hh : a.val-123<8 := by omega
                                                                                              have he : (⟨(a.val-123)+123,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-123+123=a.val; omega)
                                                                                              simpa only [he] using (hc_cover_chunk123 ⟨a.val-123,hh⟩)
                                                                                            ·
                                                                                              by_cases hh131 : a.val<139
                                                                                              · have hh : a.val-131<8 := by omega
                                                                                                have he : (⟨(a.val-131)+131,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-131+131=a.val; omega)
                                                                                                simpa only [he] using (hc_cover_chunk131 ⟨a.val-131,hh⟩)
                                                                                              ·
                                                                                                by_cases hh139 : a.val<147
                                                                                                · have hh : a.val-139<8 := by omega
                                                                                                  have he : (⟨(a.val-139)+139,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-139+139=a.val; omega)
                                                                                                  simpa only [he] using (hc_cover_chunk139 ⟨a.val-139,hh⟩)
                                                                                                ·
                                                                                                  by_cases hh147 : a.val<155
                                                                                                  · have hh : a.val-147<8 := by omega
                                                                                                    have he : (⟨(a.val-147)+147,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-147+147=a.val; omega)
                                                                                                    simpa only [he] using (hc_cover_chunk147 ⟨a.val-147,hh⟩)
                                                                                                  ·
                                                                                                    by_cases hh155 : a.val<163
                                                                                                    · have hh : a.val-155<8 := by omega
                                                                                                      have he : (⟨(a.val-155)+155,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-155+155=a.val; omega)
                                                                                                      simpa only [he] using (hc_cover_chunk155 ⟨a.val-155,hh⟩)
                                                                                                    ·
                                                                                                      by_cases hh163 : a.val<171
                                                                                                      · have hh : a.val-163<8 := by omega
                                                                                                        have he : (⟨(a.val-163)+163,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-163+163=a.val; omega)
                                                                                                        simpa only [he] using (hc_cover_chunk163 ⟨a.val-163,hh⟩)
                                                                                                      ·
                                                                                                        by_cases hh171 : a.val<179
                                                                                                        · have hh : a.val-171<8 := by omega
                                                                                                          have he : (⟨(a.val-171)+171,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-171+171=a.val; omega)
                                                                                                          simpa only [he] using (hc_cover_chunk171 ⟨a.val-171,hh⟩)
                                                                                                        ·
                                                                                                          by_cases hh179 : a.val<187
                                                                                                          · have hh : a.val-179<8 := by omega
                                                                                                            have he : (⟨(a.val-179)+179,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-179+179=a.val; omega)
                                                                                                            simpa only [he] using (hc_cover_chunk179 ⟨a.val-179,hh⟩)
                                                                                                          ·
                                                                                                            by_cases hh187 : a.val<195
                                                                                                            · have hh : a.val-187<8 := by omega
                                                                                                              have he : (⟨(a.val-187)+187,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-187+187=a.val; omega)
                                                                                                              simpa only [he] using (hc_cover_chunk187 ⟨a.val-187,hh⟩)
                                                                                                            ·
                                                                                                              by_cases hh195 : a.val<203
                                                                                                              · have hh : a.val-195<8 := by omega
                                                                                                                have he : (⟨(a.val-195)+195,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-195+195=a.val; omega)
                                                                                                                simpa only [he] using (hc_cover_chunk195 ⟨a.val-195,hh⟩)
                                                                                                              ·
                                                                                                                by_cases hh203 : a.val<211
                                                                                                                · have hh : a.val-203<8 := by omega
                                                                                                                  have he : (⟨(a.val-203)+203,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-203+203=a.val; omega)
                                                                                                                  simpa only [he] using (hc_cover_chunk203 ⟨a.val-203,hh⟩)
                                                                                                                ·
                                                                                                                  by_cases hh211 : a.val<219
                                                                                                                  · have hh : a.val-211<8 := by omega
                                                                                                                    have he : (⟨(a.val-211)+211,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-211+211=a.val; omega)
                                                                                                                    simpa only [he] using (hc_cover_chunk211 ⟨a.val-211,hh⟩)
                                                                                                                  ·
                                                                                                                    have hh : a.val-219<4 := by omega
                                                                                                                    have he : (⟨(a.val-219)+219,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-219+219=a.val; omega)
                                                                                                                    simpa only [he] using (hc_cover_chunk219 ⟨a.val-219,hh⟩)
#print axioms hc_cover_cert

theorem hc_cover_cert_member (a : Fin 223) (h : Fin 29) (c : Fin 145)
    (hm : (h,c)∈hcFiber a) : HCCoverGate a h c := by
  obtain ⟨hh,hc,hcross⟩ := (hc_fiber_mem a h c).1 hm
  have hH := (List.all_eq_true.mp (hc_cover_cert a)) h hh
  have hC : c∈hcCenters a h := List.mem_filter.mpr ⟨hc,hcross⟩
  exact of_decide_eq_true ((List.all_eq_true.mp hH) c hC)
#print axioms hc_cover_cert_member
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
