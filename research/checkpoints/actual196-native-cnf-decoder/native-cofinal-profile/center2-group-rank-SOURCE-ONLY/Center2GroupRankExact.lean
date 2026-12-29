import Center2RankDense6Exact
import Center2RankDense22Exact
import Center2RankDense28Exact
import Center2RankDense75Exact
import Center2GroupRankChecks1
import Center2GroupRankChecks2
import Center2GroupRankChecks3
import Center2GroupRankChecks4
import Center2GroupRankChecks5
import Center2GroupRankChecks6
import Center2GroupRankChecks7
import Center2GroupRankChecks8
import Center2GroupRankChecks9
import Center2GroupRankChecks10
import Center2GroupRankChecks11
import Center2GroupRankChecks12
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2_group_rank_cert : ∀ (a : Fin 223) (z : Fin 11), center2GroupCheck a z := by
  intro a z
  have hbound := a.isLt
  by_cases hh0 : a.val<6
  · have hh : a.val-0<6 := by omega
    have he : (⟨(a.val-0)+0,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-0+0=a.val; omega)
    simpa only [he] using (center2_group_rank_chunk0 ⟨a.val-0,hh⟩ z)
  ·
    by_cases hh6 : a.val<7
    · have hh : a.val-6<1 := by omega
      have he : (⟨(a.val-6)+6,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-6+6=a.val; omega)
      simpa only [he] using (center2_group_rank_chunk6 ⟨a.val-6,hh⟩ z)
    ·
      by_cases hh7 : a.val<15
      · have hh : a.val-7<8 := by omega
        have he : (⟨(a.val-7)+7,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-7+7=a.val; omega)
        simpa only [he] using (center2_group_rank_chunk7 ⟨a.val-7,hh⟩ z)
      ·
        by_cases hh15 : a.val<22
        · have hh : a.val-15<7 := by omega
          have he : (⟨(a.val-15)+15,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-15+15=a.val; omega)
          simpa only [he] using (center2_group_rank_chunk15 ⟨a.val-15,hh⟩ z)
        ·
          by_cases hh22 : a.val<23
          · have hh : a.val-22<1 := by omega
            have he : (⟨(a.val-22)+22,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-22+22=a.val; omega)
            simpa only [he] using (center2_group_rank_chunk22 ⟨a.val-22,hh⟩ z)
          ·
            by_cases hh23 : a.val<28
            · have hh : a.val-23<5 := by omega
              have he : (⟨(a.val-23)+23,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-23+23=a.val; omega)
              simpa only [he] using (center2_group_rank_chunk23 ⟨a.val-23,hh⟩ z)
            ·
              by_cases hh28 : a.val<29
              · have hh : a.val-28<1 := by omega
                have he : (⟨(a.val-28)+28,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-28+28=a.val; omega)
                simpa only [he] using (center2_group_rank_chunk28 ⟨a.val-28,hh⟩ z)
              ·
                by_cases hh29 : a.val<33
                · have hh : a.val-29<4 := by omega
                  have he : (⟨(a.val-29)+29,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-29+29=a.val; omega)
                  simpa only [he] using (center2_group_rank_chunk29 ⟨a.val-29,hh⟩ z)
                ·
                  by_cases hh33 : a.val<36
                  · have hh : a.val-33<3 := by omega
                    have he : (⟨(a.val-33)+33,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-33+33=a.val; omega)
                    simpa only [he] using (center2_group_rank_chunk33 ⟨a.val-33,hh⟩ z)
                  ·
                    by_cases hh36 : a.val<39
                    · have hh : a.val-36<3 := by omega
                      have he : (⟨(a.val-36)+36,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-36+36=a.val; omega)
                      simpa only [he] using (center2_group_rank_chunk36 ⟨a.val-36,hh⟩ z)
                    ·
                      by_cases hh39 : a.val<44
                      · have hh : a.val-39<5 := by omega
                        have he : (⟨(a.val-39)+39,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-39+39=a.val; omega)
                        simpa only [he] using (center2_group_rank_chunk39 ⟨a.val-39,hh⟩ z)
                      ·
                        by_cases hh44 : a.val<52
                        · have hh : a.val-44<8 := by omega
                          have he : (⟨(a.val-44)+44,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-44+44=a.val; omega)
                          simpa only [he] using (center2_group_rank_chunk44 ⟨a.val-44,hh⟩ z)
                        ·
                          by_cases hh52 : a.val<58
                          · have hh : a.val-52<6 := by omega
                            have he : (⟨(a.val-52)+52,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-52+52=a.val; omega)
                            simpa only [he] using (center2_group_rank_chunk52 ⟨a.val-52,hh⟩ z)
                          ·
                            by_cases hh58 : a.val<64
                            · have hh : a.val-58<6 := by omega
                              have he : (⟨(a.val-58)+58,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-58+58=a.val; omega)
                              simpa only [he] using (center2_group_rank_chunk58 ⟨a.val-58,hh⟩ z)
                            ·
                              by_cases hh64 : a.val<70
                              · have hh : a.val-64<6 := by omega
                                have he : (⟨(a.val-64)+64,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-64+64=a.val; omega)
                                simpa only [he] using (center2_group_rank_chunk64 ⟨a.val-64,hh⟩ z)
                              ·
                                by_cases hh70 : a.val<73
                                · have hh : a.val-70<3 := by omega
                                  have he : (⟨(a.val-70)+70,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-70+70=a.val; omega)
                                  simpa only [he] using (center2_group_rank_chunk70 ⟨a.val-70,hh⟩ z)
                                ·
                                  by_cases hh73 : a.val<75
                                  · have hh : a.val-73<2 := by omega
                                    have he : (⟨(a.val-73)+73,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-73+73=a.val; omega)
                                    simpa only [he] using (center2_group_rank_chunk73 ⟨a.val-73,hh⟩ z)
                                  ·
                                    by_cases hh75 : a.val<76
                                    · have hh : a.val-75<1 := by omega
                                      have he : (⟨(a.val-75)+75,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-75+75=a.val; omega)
                                      simpa only [he] using (center2_group_rank_chunk75 ⟨a.val-75,hh⟩ z)
                                    ·
                                      by_cases hh76 : a.val<81
                                      · have hh : a.val-76<5 := by omega
                                        have he : (⟨(a.val-76)+76,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-76+76=a.val; omega)
                                        simpa only [he] using (center2_group_rank_chunk76 ⟨a.val-76,hh⟩ z)
                                      ·
                                        by_cases hh81 : a.val<87
                                        · have hh : a.val-81<6 := by omega
                                          have he : (⟨(a.val-81)+81,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-81+81=a.val; omega)
                                          simpa only [he] using (center2_group_rank_chunk81 ⟨a.val-81,hh⟩ z)
                                        ·
                                          by_cases hh87 : a.val<94
                                          · have hh : a.val-87<7 := by omega
                                            have he : (⟨(a.val-87)+87,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-87+87=a.val; omega)
                                            simpa only [he] using (center2_group_rank_chunk87 ⟨a.val-87,hh⟩ z)
                                          ·
                                            by_cases hh94 : a.val<99
                                            · have hh : a.val-94<5 := by omega
                                              have he : (⟨(a.val-94)+94,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-94+94=a.val; omega)
                                              simpa only [he] using (center2_group_rank_chunk94 ⟨a.val-94,hh⟩ z)
                                            ·
                                              by_cases hh99 : a.val<107
                                              · have hh : a.val-99<8 := by omega
                                                have he : (⟨(a.val-99)+99,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-99+99=a.val; omega)
                                                simpa only [he] using (center2_group_rank_chunk99 ⟨a.val-99,hh⟩ z)
                                              ·
                                                by_cases hh107 : a.val<115
                                                · have hh : a.val-107<8 := by omega
                                                  have he : (⟨(a.val-107)+107,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-107+107=a.val; omega)
                                                  simpa only [he] using (center2_group_rank_chunk107 ⟨a.val-107,hh⟩ z)
                                                ·
                                                  by_cases hh115 : a.val<122
                                                  · have hh : a.val-115<7 := by omega
                                                    have he : (⟨(a.val-115)+115,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-115+115=a.val; omega)
                                                    simpa only [he] using (center2_group_rank_chunk115 ⟨a.val-115,hh⟩ z)
                                                  ·
                                                    by_cases hh122 : a.val<128
                                                    · have hh : a.val-122<6 := by omega
                                                      have he : (⟨(a.val-122)+122,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-122+122=a.val; omega)
                                                      simpa only [he] using (center2_group_rank_chunk122 ⟨a.val-122,hh⟩ z)
                                                    ·
                                                      by_cases hh128 : a.val<136
                                                      · have hh : a.val-128<8 := by omega
                                                        have he : (⟨(a.val-128)+128,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-128+128=a.val; omega)
                                                        simpa only [he] using (center2_group_rank_chunk128 ⟨a.val-128,hh⟩ z)
                                                      ·
                                                        by_cases hh136 : a.val<144
                                                        · have hh : a.val-136<8 := by omega
                                                          have he : (⟨(a.val-136)+136,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-136+136=a.val; omega)
                                                          simpa only [he] using (center2_group_rank_chunk136 ⟨a.val-136,hh⟩ z)
                                                        ·
                                                          by_cases hh144 : a.val<150
                                                          · have hh : a.val-144<6 := by omega
                                                            have he : (⟨(a.val-144)+144,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-144+144=a.val; omega)
                                                            simpa only [he] using (center2_group_rank_chunk144 ⟨a.val-144,hh⟩ z)
                                                          ·
                                                            by_cases hh150 : a.val<157
                                                            · have hh : a.val-150<7 := by omega
                                                              have he : (⟨(a.val-150)+150,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-150+150=a.val; omega)
                                                              simpa only [he] using (center2_group_rank_chunk150 ⟨a.val-150,hh⟩ z)
                                                            ·
                                                              by_cases hh157 : a.val<165
                                                              · have hh : a.val-157<8 := by omega
                                                                have he : (⟨(a.val-157)+157,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-157+157=a.val; omega)
                                                                simpa only [he] using (center2_group_rank_chunk157 ⟨a.val-157,hh⟩ z)
                                                              ·
                                                                by_cases hh165 : a.val<172
                                                                · have hh : a.val-165<7 := by omega
                                                                  have he : (⟨(a.val-165)+165,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-165+165=a.val; omega)
                                                                  simpa only [he] using (center2_group_rank_chunk165 ⟨a.val-165,hh⟩ z)
                                                                ·
                                                                  by_cases hh172 : a.val<179
                                                                  · have hh : a.val-172<7 := by omega
                                                                    have he : (⟨(a.val-172)+172,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-172+172=a.val; omega)
                                                                    simpa only [he] using (center2_group_rank_chunk172 ⟨a.val-172,hh⟩ z)
                                                                  ·
                                                                    by_cases hh179 : a.val<185
                                                                    · have hh : a.val-179<6 := by omega
                                                                      have he : (⟨(a.val-179)+179,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-179+179=a.val; omega)
                                                                      simpa only [he] using (center2_group_rank_chunk179 ⟨a.val-179,hh⟩ z)
                                                                    ·
                                                                      by_cases hh185 : a.val<193
                                                                      · have hh : a.val-185<8 := by omega
                                                                        have he : (⟨(a.val-185)+185,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-185+185=a.val; omega)
                                                                        simpa only [he] using (center2_group_rank_chunk185 ⟨a.val-185,hh⟩ z)
                                                                      ·
                                                                        by_cases hh193 : a.val<201
                                                                        · have hh : a.val-193<8 := by omega
                                                                          have he : (⟨(a.val-193)+193,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-193+193=a.val; omega)
                                                                          simpa only [he] using (center2_group_rank_chunk193 ⟨a.val-193,hh⟩ z)
                                                                        ·
                                                                          by_cases hh201 : a.val<209
                                                                          · have hh : a.val-201<8 := by omega
                                                                            have he : (⟨(a.val-201)+201,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-201+201=a.val; omega)
                                                                            simpa only [he] using (center2_group_rank_chunk201 ⟨a.val-201,hh⟩ z)
                                                                          ·
                                                                            by_cases hh209 : a.val<217
                                                                            · have hh : a.val-209<8 := by omega
                                                                              have he : (⟨(a.val-209)+209,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-209+209=a.val; omega)
                                                                              simpa only [he] using (center2_group_rank_chunk209 ⟨a.val-209,hh⟩ z)
                                                                            ·
                                                                              have hh : a.val-217<6 := by omega
                                                                              have he : (⟨(a.val-217)+217,by omega⟩ : Fin 223)=a := Fin.ext (by change a.val-217+217=a.val; omega)
                                                                              simpa only [he] using (center2_group_rank_chunk217 ⟨a.val-217,hh⟩ z)
#print axioms center2_group_rank_cert
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
