import Depth3CompactChunks3
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem compact_step_small : ∀ (i : Fin 223) (q : Fin 19), decode (compact.step i q.val) = (learner54.step (decode i).1 q.val,min3.step (decode i).2.1 q.val,min2.step (decode i).2.2 q.val) := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<10
  · have hh : i.val-0<10 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (compact_step_small_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh10 : i.val<20
    · have hh : i.val-10<10 := by omega
      have he : (⟨(i.val-10)+10,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-10+10=i.val; omega)
      simpa only [he] using (compact_step_small_chunk10 ⟨i.val-10,hh⟩ q)
    ·
      by_cases hh20 : i.val<30
      · have hh : i.val-20<10 := by omega
        have he : (⟨(i.val-20)+20,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-20+20=i.val; omega)
        simpa only [he] using (compact_step_small_chunk20 ⟨i.val-20,hh⟩ q)
      ·
        by_cases hh30 : i.val<40
        · have hh : i.val-30<10 := by omega
          have he : (⟨(i.val-30)+30,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-30+30=i.val; omega)
          simpa only [he] using (compact_step_small_chunk30 ⟨i.val-30,hh⟩ q)
        ·
          by_cases hh40 : i.val<50
          · have hh : i.val-40<10 := by omega
            have he : (⟨(i.val-40)+40,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-40+40=i.val; omega)
            simpa only [he] using (compact_step_small_chunk40 ⟨i.val-40,hh⟩ q)
          ·
            by_cases hh50 : i.val<60
            · have hh : i.val-50<10 := by omega
              have he : (⟨(i.val-50)+50,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-50+50=i.val; omega)
              simpa only [he] using (compact_step_small_chunk50 ⟨i.val-50,hh⟩ q)
            ·
              by_cases hh60 : i.val<70
              · have hh : i.val-60<10 := by omega
                have he : (⟨(i.val-60)+60,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-60+60=i.val; omega)
                simpa only [he] using (compact_step_small_chunk60 ⟨i.val-60,hh⟩ q)
              ·
                by_cases hh70 : i.val<80
                · have hh : i.val-70<10 := by omega
                  have he : (⟨(i.val-70)+70,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-70+70=i.val; omega)
                  simpa only [he] using (compact_step_small_chunk70 ⟨i.val-70,hh⟩ q)
                ·
                  by_cases hh80 : i.val<90
                  · have hh : i.val-80<10 := by omega
                    have he : (⟨(i.val-80)+80,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-80+80=i.val; omega)
                    simpa only [he] using (compact_step_small_chunk80 ⟨i.val-80,hh⟩ q)
                  ·
                    by_cases hh90 : i.val<100
                    · have hh : i.val-90<10 := by omega
                      have he : (⟨(i.val-90)+90,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-90+90=i.val; omega)
                      simpa only [he] using (compact_step_small_chunk90 ⟨i.val-90,hh⟩ q)
                    ·
                      by_cases hh100 : i.val<110
                      · have hh : i.val-100<10 := by omega
                        have he : (⟨(i.val-100)+100,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-100+100=i.val; omega)
                        simpa only [he] using (compact_step_small_chunk100 ⟨i.val-100,hh⟩ q)
                      ·
                        by_cases hh110 : i.val<120
                        · have hh : i.val-110<10 := by omega
                          have he : (⟨(i.val-110)+110,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-110+110=i.val; omega)
                          simpa only [he] using (compact_step_small_chunk110 ⟨i.val-110,hh⟩ q)
                        ·
                          by_cases hh120 : i.val<130
                          · have hh : i.val-120<10 := by omega
                            have he : (⟨(i.val-120)+120,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-120+120=i.val; omega)
                            simpa only [he] using (compact_step_small_chunk120 ⟨i.val-120,hh⟩ q)
                          ·
                            by_cases hh130 : i.val<140
                            · have hh : i.val-130<10 := by omega
                              have he : (⟨(i.val-130)+130,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-130+130=i.val; omega)
                              simpa only [he] using (compact_step_small_chunk130 ⟨i.val-130,hh⟩ q)
                            ·
                              by_cases hh140 : i.val<150
                              · have hh : i.val-140<10 := by omega
                                have he : (⟨(i.val-140)+140,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-140+140=i.val; omega)
                                simpa only [he] using (compact_step_small_chunk140 ⟨i.val-140,hh⟩ q)
                              ·
                                by_cases hh150 : i.val<160
                                · have hh : i.val-150<10 := by omega
                                  have he : (⟨(i.val-150)+150,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-150+150=i.val; omega)
                                  simpa only [he] using (compact_step_small_chunk150 ⟨i.val-150,hh⟩ q)
                                ·
                                  by_cases hh160 : i.val<170
                                  · have hh : i.val-160<10 := by omega
                                    have he : (⟨(i.val-160)+160,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-160+160=i.val; omega)
                                    simpa only [he] using (compact_step_small_chunk160 ⟨i.val-160,hh⟩ q)
                                  ·
                                    by_cases hh170 : i.val<180
                                    · have hh : i.val-170<10 := by omega
                                      have he : (⟨(i.val-170)+170,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-170+170=i.val; omega)
                                      simpa only [he] using (compact_step_small_chunk170 ⟨i.val-170,hh⟩ q)
                                    ·
                                      by_cases hh180 : i.val<190
                                      · have hh : i.val-180<10 := by omega
                                        have he : (⟨(i.val-180)+180,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-180+180=i.val; omega)
                                        simpa only [he] using (compact_step_small_chunk180 ⟨i.val-180,hh⟩ q)
                                      ·
                                        by_cases hh190 : i.val<200
                                        · have hh : i.val-190<10 := by omega
                                          have he : (⟨(i.val-190)+190,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-190+190=i.val; omega)
                                          simpa only [he] using (compact_step_small_chunk190 ⟨i.val-190,hh⟩ q)
                                        ·
                                          by_cases hh200 : i.val<210
                                          · have hh : i.val-200<10 := by omega
                                            have he : (⟨(i.val-200)+200,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-200+200=i.val; omega)
                                            simpa only [he] using (compact_step_small_chunk200 ⟨i.val-200,hh⟩ q)
                                          ·
                                            by_cases hh210 : i.val<220
                                            · have hh : i.val-210<10 := by omega
                                              have he : (⟨(i.val-210)+210,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-210+210=i.val; omega)
                                              simpa only [he] using (compact_step_small_chunk210 ⟨i.val-210,hh⟩ q)
                                            ·
                                              have hh : i.val-220<3 := by omega
                                              have he : (⟨(i.val-220)+220,by omega⟩ : Fin 223) = i := Fin.ext (by change i.val-220+220=i.val; omega)
                                              simpa only [he] using (compact_step_small_chunk220 ⟨i.val-220,hh⟩ q)
theorem compact_step_all (a : Fin 223) (q : Nat) :
    decode (compact.step a q) = (learner54.step (decode a).1 q,min3.step (decode a).2.1 q,min2.step (decode a).2.2 q) := by
  by_cases h : q<19
  · exact compact_step_small a ⟨q,h⟩
  · change decode (arrStep (by decide : 0<223) compactTr 1 a q) =
      (step54 (decode a).1 q,arrStep (by decide : 0<55) minTr3 1 (decode a).2.1 q,
        arrStep (by decide : 0<11) minTr2 1 (decode a).2.2 q)
    simp [arrStep,step54,h,compact_empty]
def compact_base_quotient : SelectorQuotient compact learner54 where
  map a := (decode a).1
  initial := congrArg Prod.fst compact_init
  step a q := congrArg Prod.fst (compact_step_all a q)
  final _ _ := rfl
theorem compact_language (w : Word) : compact.accepts w ↔ learner54.accepts w :=
  quotient_accepts compact learner54 compact_base_quotient w
theorem compact_decode_run (a : Fin 223) (xs : List Nat) :
    decode (compact.run a xs) =
      (learner54.run (decode a).1 xs,min3.run (decode a).2.1 xs,min2.run (decode a).2.2 xs) := by
  induction xs generalizing a with
  | nil => rfl
  | cons q qs ih =>
    rw [DFA.run_cons,DFA.run_cons,DFA.run_cons,DFA.run_cons,ih,compact_step_all]
theorem compact_profile (xs : List Nat) :
    decode (compact.run compact.start xs) =
      (learner54.run learner54.start xs,min3.run min3.start xs,min2.run min2.start xs) := by
  rw [compact_decode_run,compact_init]
#print axioms compact_step_small
#print axioms compact_step_all
#print axioms compact_language
#print axioms compact_decode_run
#print axioms compact_profile
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
