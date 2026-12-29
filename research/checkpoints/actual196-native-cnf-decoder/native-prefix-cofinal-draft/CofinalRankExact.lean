import CofinalNodeExact
import CofinalRankChecks1A
import CofinalRankChecks1B
import CofinalRankChecks1C
import CofinalRankChecks1
import CofinalRankChecks2A
import CofinalRankChecks2B
import CofinalRankChecks2C
import CofinalRankChecks2
import CofinalRankChecks3A
import CofinalRankChecks3B
import CofinalRankChecks3C
import CofinalRankChecks3
import CofinalRankChecks4
import CofinalRankChecks5
import CofinalRankChecks6
import CofinalRankChecks7
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem rank_cert : ∀ (i : Fin 223) (q : Fin 11), rankCheck (i,q) := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<10
  · have hh : i.val-0<10 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (rank_cert_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh10 : i.val<20
    · have hh : i.val-10<10 := by omega
      have he : (⟨(i.val-10)+10,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-10+10=i.val; omega)
      simpa only [he] using (rank_cert_chunk10 ⟨i.val-10,hh⟩ q)
    ·
      by_cases hh20 : i.val<30
      · have hh : i.val-20<10 := by omega
        have he : (⟨(i.val-20)+20,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-20+20=i.val; omega)
        simpa only [he] using (rank_cert_chunk20 ⟨i.val-20,hh⟩ q)
      ·
        by_cases hh30 : i.val<40
        · have hh : i.val-30<10 := by omega
          have he : (⟨(i.val-30)+30,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-30+30=i.val; omega)
          simpa only [he] using (rank_cert_chunk30 ⟨i.val-30,hh⟩ q)
        ·
          by_cases hh40 : i.val<50
          · have hh : i.val-40<10 := by omega
            have he : (⟨(i.val-40)+40,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-40+40=i.val; omega)
            simpa only [he] using (rank_cert_chunk40 ⟨i.val-40,hh⟩ q)
          ·
            by_cases hh50 : i.val<60
            · have hh : i.val-50<10 := by omega
              have he : (⟨(i.val-50)+50,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-50+50=i.val; omega)
              simpa only [he] using (rank_cert_chunk50 ⟨i.val-50,hh⟩ q)
            ·
              by_cases hh60 : i.val<70
              · have hh : i.val-60<10 := by omega
                have he : (⟨(i.val-60)+60,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-60+60=i.val; omega)
                simpa only [he] using (rank_cert_chunk60 ⟨i.val-60,hh⟩ q)
              ·
                by_cases hh70 : i.val<80
                · have hh : i.val-70<10 := by omega
                  have he : (⟨(i.val-70)+70,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-70+70=i.val; omega)
                  simpa only [he] using (rank_cert_chunk70 ⟨i.val-70,hh⟩ q)
                ·
                  by_cases hh80 : i.val<90
                  · have hh : i.val-80<10 := by omega
                    have he : (⟨(i.val-80)+80,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-80+80=i.val; omega)
                    simpa only [he] using (rank_cert_chunk80 ⟨i.val-80,hh⟩ q)
                  ·
                    by_cases hh90 : i.val<100
                    · have hh : i.val-90<10 := by omega
                      have he : (⟨(i.val-90)+90,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-90+90=i.val; omega)
                      simpa only [he] using (rank_cert_chunk90 ⟨i.val-90,hh⟩ q)
                    ·
                      by_cases hh100 : i.val<110
                      · have hh : i.val-100<10 := by omega
                        have he : (⟨(i.val-100)+100,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-100+100=i.val; omega)
                        simpa only [he] using (rank_cert_chunk100 ⟨i.val-100,hh⟩ q)
                      ·
                        by_cases hh110 : i.val<120
                        · have hh : i.val-110<10 := by omega
                          have he : (⟨(i.val-110)+110,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-110+110=i.val; omega)
                          simpa only [he] using (rank_cert_chunk110 ⟨i.val-110,hh⟩ q)
                        ·
                          by_cases hh120 : i.val<130
                          · have hh : i.val-120<10 := by omega
                            have he : (⟨(i.val-120)+120,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-120+120=i.val; omega)
                            simpa only [he] using (rank_cert_chunk120 ⟨i.val-120,hh⟩ q)
                          ·
                            by_cases hh130 : i.val<140
                            · have hh : i.val-130<10 := by omega
                              have he : (⟨(i.val-130)+130,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-130+130=i.val; omega)
                              simpa only [he] using (rank_cert_chunk130 ⟨i.val-130,hh⟩ q)
                            ·
                              by_cases hh140 : i.val<150
                              · have hh : i.val-140<10 := by omega
                                have he : (⟨(i.val-140)+140,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-140+140=i.val; omega)
                                simpa only [he] using (rank_cert_chunk140 ⟨i.val-140,hh⟩ q)
                              ·
                                by_cases hh150 : i.val<160
                                · have hh : i.val-150<10 := by omega
                                  have he : (⟨(i.val-150)+150,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-150+150=i.val; omega)
                                  simpa only [he] using (rank_cert_chunk150 ⟨i.val-150,hh⟩ q)
                                ·
                                  by_cases hh160 : i.val<170
                                  · have hh : i.val-160<10 := by omega
                                    have he : (⟨(i.val-160)+160,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-160+160=i.val; omega)
                                    simpa only [he] using (rank_cert_chunk160 ⟨i.val-160,hh⟩ q)
                                  ·
                                    by_cases hh170 : i.val<180
                                    · have hh : i.val-170<10 := by omega
                                      have he : (⟨(i.val-170)+170,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-170+170=i.val; omega)
                                      simpa only [he] using (rank_cert_chunk170 ⟨i.val-170,hh⟩ q)
                                    ·
                                      by_cases hh180 : i.val<190
                                      · have hh : i.val-180<10 := by omega
                                        have he : (⟨(i.val-180)+180,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-180+180=i.val; omega)
                                        simpa only [he] using (rank_cert_chunk180 ⟨i.val-180,hh⟩ q)
                                      ·
                                        by_cases hh190 : i.val<200
                                        · have hh : i.val-190<10 := by omega
                                          have he : (⟨(i.val-190)+190,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-190+190=i.val; omega)
                                          simpa only [he] using (rank_cert_chunk190 ⟨i.val-190,hh⟩ q)
                                        ·
                                          by_cases hh200 : i.val<210
                                          · have hh : i.val-200<10 := by omega
                                            have he : (⟨(i.val-200)+200,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-200+200=i.val; omega)
                                            simpa only [he] using (rank_cert_chunk200 ⟨i.val-200,hh⟩ q)
                                          ·
                                            by_cases hh210 : i.val<220
                                            · have hh : i.val-210<10 := by omega
                                              have he : (⟨(i.val-210)+210,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-210+210=i.val; omega)
                                              simpa only [he] using (rank_cert_chunk210 ⟨i.val-210,hh⟩ q)
                                            ·
                                              have hh : i.val-220<3 := by omega
                                              have he : (⟨(i.val-220)+220,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-220+220=i.val; omega)
                                              simpa only [he] using (rank_cert_chunk220 ⟨i.val-220,hh⟩ q)
#print axioms rank_cert
theorem cover_cert : ∀ (i : Fin 223) (q : Fin 11), coverCheck i q := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<20
  · have hh : i.val-0<20 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (cover_cert_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh20 : i.val<40
    · have hh : i.val-20<20 := by omega
      have he : (⟨(i.val-20)+20,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-20+20=i.val; omega)
      simpa only [he] using (cover_cert_chunk20 ⟨i.val-20,hh⟩ q)
    ·
      by_cases hh40 : i.val<60
      · have hh : i.val-40<20 := by omega
        have he : (⟨(i.val-40)+40,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-40+40=i.val; omega)
        simpa only [he] using (cover_cert_chunk40 ⟨i.val-40,hh⟩ q)
      ·
        by_cases hh60 : i.val<80
        · have hh : i.val-60<20 := by omega
          have he : (⟨(i.val-60)+60,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-60+60=i.val; omega)
          simpa only [he] using (cover_cert_chunk60 ⟨i.val-60,hh⟩ q)
        ·
          by_cases hh80 : i.val<100
          · have hh : i.val-80<20 := by omega
            have he : (⟨(i.val-80)+80,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-80+80=i.val; omega)
            simpa only [he] using (cover_cert_chunk80 ⟨i.val-80,hh⟩ q)
          ·
            by_cases hh100 : i.val<120
            · have hh : i.val-100<20 := by omega
              have he : (⟨(i.val-100)+100,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-100+100=i.val; omega)
              simpa only [he] using (cover_cert_chunk100 ⟨i.val-100,hh⟩ q)
            ·
              by_cases hh120 : i.val<140
              · have hh : i.val-120<20 := by omega
                have he : (⟨(i.val-120)+120,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-120+120=i.val; omega)
                simpa only [he] using (cover_cert_chunk120 ⟨i.val-120,hh⟩ q)
              ·
                by_cases hh140 : i.val<160
                · have hh : i.val-140<20 := by omega
                  have he : (⟨(i.val-140)+140,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-140+140=i.val; omega)
                  simpa only [he] using (cover_cert_chunk140 ⟨i.val-140,hh⟩ q)
                ·
                  by_cases hh160 : i.val<180
                  · have hh : i.val-160<20 := by omega
                    have he : (⟨(i.val-160)+160,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-160+160=i.val; omega)
                    simpa only [he] using (cover_cert_chunk160 ⟨i.val-160,hh⟩ q)
                  ·
                    by_cases hh180 : i.val<200
                    · have hh : i.val-180<20 := by omega
                      have he : (⟨(i.val-180)+180,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-180+180=i.val; omega)
                      simpa only [he] using (cover_cert_chunk180 ⟨i.val-180,hh⟩ q)
                    ·
                      by_cases hh200 : i.val<220
                      · have hh : i.val-200<20 := by omega
                        have he : (⟨(i.val-200)+200,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-200+200=i.val; omega)
                        simpa only [he] using (cover_cert_chunk200 ⟨i.val-200,hh⟩ q)
                      ·
                        have hh : i.val-220<3 := by omega
                        have he : (⟨(i.val-220)+220,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-220+220=i.val; omega)
                        simpa only [he] using (cover_cert_chunk220 ⟨i.val-220,hh⟩ q)
#print axioms cover_cert
theorem step_cert : ∀ (i : Fin 223) (q : Fin 19), stepCheck i q := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<20
  · have hh : i.val-0<20 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (step_cert_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh20 : i.val<40
    · have hh : i.val-20<20 := by omega
      have he : (⟨(i.val-20)+20,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-20+20=i.val; omega)
      simpa only [he] using (step_cert_chunk20 ⟨i.val-20,hh⟩ q)
    ·
      by_cases hh40 : i.val<60
      · have hh : i.val-40<20 := by omega
        have he : (⟨(i.val-40)+40,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-40+40=i.val; omega)
        simpa only [he] using (step_cert_chunk40 ⟨i.val-40,hh⟩ q)
      ·
        by_cases hh60 : i.val<80
        · have hh : i.val-60<20 := by omega
          have he : (⟨(i.val-60)+60,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-60+60=i.val; omega)
          simpa only [he] using (step_cert_chunk60 ⟨i.val-60,hh⟩ q)
        ·
          by_cases hh80 : i.val<100
          · have hh : i.val-80<20 := by omega
            have he : (⟨(i.val-80)+80,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-80+80=i.val; omega)
            simpa only [he] using (step_cert_chunk80 ⟨i.val-80,hh⟩ q)
          ·
            by_cases hh100 : i.val<120
            · have hh : i.val-100<20 := by omega
              have he : (⟨(i.val-100)+100,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-100+100=i.val; omega)
              simpa only [he] using (step_cert_chunk100 ⟨i.val-100,hh⟩ q)
            ·
              by_cases hh120 : i.val<140
              · have hh : i.val-120<20 := by omega
                have he : (⟨(i.val-120)+120,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-120+120=i.val; omega)
                simpa only [he] using (step_cert_chunk120 ⟨i.val-120,hh⟩ q)
              ·
                by_cases hh140 : i.val<160
                · have hh : i.val-140<20 := by omega
                  have he : (⟨(i.val-140)+140,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-140+140=i.val; omega)
                  simpa only [he] using (step_cert_chunk140 ⟨i.val-140,hh⟩ q)
                ·
                  by_cases hh160 : i.val<180
                  · have hh : i.val-160<20 := by omega
                    have he : (⟨(i.val-160)+160,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-160+160=i.val; omega)
                    simpa only [he] using (step_cert_chunk160 ⟨i.val-160,hh⟩ q)
                  ·
                    by_cases hh180 : i.val<200
                    · have hh : i.val-180<20 := by omega
                      have he : (⟨(i.val-180)+180,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-180+180=i.val; omega)
                      simpa only [he] using (step_cert_chunk180 ⟨i.val-180,hh⟩ q)
                    ·
                      by_cases hh200 : i.val<220
                      · have hh : i.val-200<20 := by omega
                        have he : (⟨(i.val-200)+200,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-200+200=i.val; omega)
                        simpa only [he] using (step_cert_chunk200 ⟨i.val-200,hh⟩ q)
                      ·
                        have hh : i.val-220<3 := by omega
                        have he : (⟨(i.val-220)+220,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-220+220=i.val; omega)
                        simpa only [he] using (step_cert_chunk220 ⟨i.val-220,hh⟩ q)
#print axioms step_cert

theorem exact_rank_condition (x : FinalCell 223) (h : rankCell x<rankLimit) :
    allowed compact x=false ∨ ∃ y, CofinalLink compact x y ∧ rankCell y<rankCell x := by
  rcases rank_cert x.1 x.2 h with hb|⟨hm,hi,hr,hs,hl⟩
  · exact Or.inl hb
  · refine Or.inr ⟨witTarget x,?_,hl⟩
    rw [fastMark_eq] at hm
    rw [fastNode_eq] at hi hr
    have hh := cofinal_terminal compact (node (wit x).1)
      (node_cofinal (wit x).1 hm) x.2 (witRow x) hr hs
    change CofinalLink compact ((node (wit x).1).2.1,x.2)
      (compact.run (node (wit x).1).2.2 (witRow x).extra.toList,⟨(witRow x).slot,hs⟩) at hh
    rw [hi] at hh
    have he : (⟨(witRow x).slot%11,Nat.mod_lt _ (by decide)⟩ : Fin 11) = ⟨(witRow x).slot,hs⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hs)
    unfold witTarget
    rw [fastNode_eq,he]
    exact hh
#print axioms exact_rank_condition
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
