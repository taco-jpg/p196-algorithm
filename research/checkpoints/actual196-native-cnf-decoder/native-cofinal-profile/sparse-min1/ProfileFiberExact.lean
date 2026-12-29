import ProfileFiberChecks1
import ProfileFiberChecks2
import ProfileFiberChecks3
import ProfileFiberChecks4
import ProfileFiberChecks5
import ProfileFiberChecks6
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem profile_fiber_cert : ∀ (i : Fin 223) (q : Fin 19), profileFiberCheck i q := by
  intro i q
  have hbound := i.isLt
  by_cases hh0 : i.val<10
  · have hh : i.val-0<10 := by omega
    have he : (⟨(i.val-0)+0,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-0+0=i.val; omega)
    simpa only [he] using (profile_fiber_cert_chunk0 ⟨i.val-0,hh⟩ q)
  ·
    by_cases hh10 : i.val<20
    · have hh : i.val-10<10 := by omega
      have he : (⟨(i.val-10)+10,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-10+10=i.val; omega)
      simpa only [he] using (profile_fiber_cert_chunk10 ⟨i.val-10,hh⟩ q)
    ·
      by_cases hh20 : i.val<30
      · have hh : i.val-20<10 := by omega
        have he : (⟨(i.val-20)+20,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-20+20=i.val; omega)
        simpa only [he] using (profile_fiber_cert_chunk20 ⟨i.val-20,hh⟩ q)
      ·
        by_cases hh30 : i.val<40
        · have hh : i.val-30<10 := by omega
          have he : (⟨(i.val-30)+30,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-30+30=i.val; omega)
          simpa only [he] using (profile_fiber_cert_chunk30 ⟨i.val-30,hh⟩ q)
        ·
          by_cases hh40 : i.val<50
          · have hh : i.val-40<10 := by omega
            have he : (⟨(i.val-40)+40,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-40+40=i.val; omega)
            simpa only [he] using (profile_fiber_cert_chunk40 ⟨i.val-40,hh⟩ q)
          ·
            by_cases hh50 : i.val<60
            · have hh : i.val-50<10 := by omega
              have he : (⟨(i.val-50)+50,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-50+50=i.val; omega)
              simpa only [he] using (profile_fiber_cert_chunk50 ⟨i.val-50,hh⟩ q)
            ·
              by_cases hh60 : i.val<70
              · have hh : i.val-60<10 := by omega
                have he : (⟨(i.val-60)+60,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-60+60=i.val; omega)
                simpa only [he] using (profile_fiber_cert_chunk60 ⟨i.val-60,hh⟩ q)
              ·
                by_cases hh70 : i.val<80
                · have hh : i.val-70<10 := by omega
                  have he : (⟨(i.val-70)+70,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-70+70=i.val; omega)
                  simpa only [he] using (profile_fiber_cert_chunk70 ⟨i.val-70,hh⟩ q)
                ·
                  by_cases hh80 : i.val<90
                  · have hh : i.val-80<10 := by omega
                    have he : (⟨(i.val-80)+80,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-80+80=i.val; omega)
                    simpa only [he] using (profile_fiber_cert_chunk80 ⟨i.val-80,hh⟩ q)
                  ·
                    by_cases hh90 : i.val<100
                    · have hh : i.val-90<10 := by omega
                      have he : (⟨(i.val-90)+90,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-90+90=i.val; omega)
                      simpa only [he] using (profile_fiber_cert_chunk90 ⟨i.val-90,hh⟩ q)
                    ·
                      by_cases hh100 : i.val<110
                      · have hh : i.val-100<10 := by omega
                        have he : (⟨(i.val-100)+100,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-100+100=i.val; omega)
                        simpa only [he] using (profile_fiber_cert_chunk100 ⟨i.val-100,hh⟩ q)
                      ·
                        by_cases hh110 : i.val<120
                        · have hh : i.val-110<10 := by omega
                          have he : (⟨(i.val-110)+110,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-110+110=i.val; omega)
                          simpa only [he] using (profile_fiber_cert_chunk110 ⟨i.val-110,hh⟩ q)
                        ·
                          by_cases hh120 : i.val<130
                          · have hh : i.val-120<10 := by omega
                            have he : (⟨(i.val-120)+120,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-120+120=i.val; omega)
                            simpa only [he] using (profile_fiber_cert_chunk120 ⟨i.val-120,hh⟩ q)
                          ·
                            by_cases hh130 : i.val<140
                            · have hh : i.val-130<10 := by omega
                              have he : (⟨(i.val-130)+130,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-130+130=i.val; omega)
                              simpa only [he] using (profile_fiber_cert_chunk130 ⟨i.val-130,hh⟩ q)
                            ·
                              by_cases hh140 : i.val<150
                              · have hh : i.val-140<10 := by omega
                                have he : (⟨(i.val-140)+140,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-140+140=i.val; omega)
                                simpa only [he] using (profile_fiber_cert_chunk140 ⟨i.val-140,hh⟩ q)
                              ·
                                by_cases hh150 : i.val<160
                                · have hh : i.val-150<10 := by omega
                                  have he : (⟨(i.val-150)+150,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-150+150=i.val; omega)
                                  simpa only [he] using (profile_fiber_cert_chunk150 ⟨i.val-150,hh⟩ q)
                                ·
                                  by_cases hh160 : i.val<170
                                  · have hh : i.val-160<10 := by omega
                                    have he : (⟨(i.val-160)+160,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-160+160=i.val; omega)
                                    simpa only [he] using (profile_fiber_cert_chunk160 ⟨i.val-160,hh⟩ q)
                                  ·
                                    by_cases hh170 : i.val<180
                                    · have hh : i.val-170<10 := by omega
                                      have he : (⟨(i.val-170)+170,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-170+170=i.val; omega)
                                      simpa only [he] using (profile_fiber_cert_chunk170 ⟨i.val-170,hh⟩ q)
                                    ·
                                      by_cases hh180 : i.val<190
                                      · have hh : i.val-180<10 := by omega
                                        have he : (⟨(i.val-180)+180,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-180+180=i.val; omega)
                                        simpa only [he] using (profile_fiber_cert_chunk180 ⟨i.val-180,hh⟩ q)
                                      ·
                                        by_cases hh190 : i.val<200
                                        · have hh : i.val-190<10 := by omega
                                          have he : (⟨(i.val-190)+190,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-190+190=i.val; omega)
                                          simpa only [he] using (profile_fiber_cert_chunk190 ⟨i.val-190,hh⟩ q)
                                        ·
                                          by_cases hh200 : i.val<210
                                          · have hh : i.val-200<10 := by omega
                                            have he : (⟨(i.val-200)+200,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-200+200=i.val; omega)
                                            simpa only [he] using (profile_fiber_cert_chunk200 ⟨i.val-200,hh⟩ q)
                                          ·
                                            by_cases hh210 : i.val<220
                                            · have hh : i.val-210<10 := by omega
                                              have he : (⟨(i.val-210)+210,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-210+210=i.val; omega)
                                              simpa only [he] using (profile_fiber_cert_chunk210 ⟨i.val-210,hh⟩ q)
                                            ·
                                              have hh : i.val-220<3 := by omega
                                              have he : (⟨(i.val-220)+220,by omega⟩ : Fin 223)=i := Fin.ext (by change i.val-220+220=i.val; omega)
                                              simpa only [he] using (profile_fiber_cert_chunk220 ⟨i.val-220,hh⟩ q)
#print axioms profile_fiber_cert
theorem profile_fiber_step (a : Fin 223) (b : Fin 4) (q : Nat) (h : b∈profileFiber a) :
    min1.step b q∈profileFiber (compact.step a q) := by
  by_cases hq : q<19
  · exact profile_fiber_cert a ⟨q,hq⟩ b h
  · change arrStep (by decide : 0<4) minTr1 1 b q∈profileFiber (arrStep (by decide : 0<223) compactTr 1 a q)
    simp only [arrStep,if_neg hq]
    decide +kernel

theorem profile_fiber_run (a : Fin 223) (b : Fin 4) (xs : List Nat) (h : b∈profileFiber a) :
    min1.run b xs ∈ profileFiber (compact.run a xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons q qs ih => rw [DFA.run_cons,DFA.run_cons]; exact ih _ _ (profile_fiber_step a b q h)

theorem profile_real_pairs (x : FinalCell (223*4)) (h : RealizedCell profile226 x) :
    ∃ a : Fin 223, ∃ b : Fin 4, x.1=pack a b ∧ b∈profileFiber a := by
  obtain ⟨xs,he⟩ := h
  refine ⟨compact.run compact.start xs,min1.run min1.start xs,?_,profile_fiber_run _ _ xs profile_fiber_init⟩
  rw [←he]
  exact (congrArg (fun s => profile226.run s xs) (join_start compact min1)).trans (join_run compact min1 _ _ xs)

def profileSpecial (x : FinalCell (223*4)) : Prop := profileProject x.1=6 ∨ profileProject x.1=22

theorem profile_special_bad (x : FinalCell (223*4)) (hr : RealizedCell profile226 x) (hs : profileSpecial x) : CofinalBad profile226 x := by
  obtain ⟨a,b,he,hb⟩ := profile_real_pairs x hr
  have hp : profileProject x.1=a := by rw [he]; exact congrArg Prod.fst (unpack_pack min1.positive a b)
  unfold profileSpecial at hs
  rw [hp] at hs
  rcases hs with rfl|rfl
  · have H : b=1 ∨ b=2 ∨ b=3 := by simpa [profileFiber] using hb
    rcases H with rfl|rfl|rfl
    · rw [show x=(25,x.2) from Prod.ext he rfl]; exact profile_special25_bad _
    · rw [show x=(26,x.2) from Prod.ext he rfl]; exact profile_special26_bad _
    · rw [show x=(27,x.2) from Prod.ext he rfl]; exact profile_special27_bad _
  · have H : b=1 ∨ b=3 := by simpa [profileFiber] using hb
    rcases H with rfl|rfl
    · rw [show x=(89,x.2) from Prod.ext he rfl]; exact profile_special89_bad _
    · rw [show x=(91,x.2) from Prod.ext he rfl]; exact profile_special91_bad _

theorem profile_unique (x y : FinalCell (223*4)) (hx : RealizedCell profile226 x) (hy : RealizedCell profile226 y)
    (hs : ¬ profileSpecial x) (he : cellProject profileProject x=cellProject profileProject y) : x=y := by
  obtain ⟨a,b,hx1,hb⟩ := profile_real_pairs x hx
  obtain ⟨a',b',hy1,hb'⟩ := profile_real_pairs y hy
  have hp : profileProject x.1=a := by rw [hx1]; exact congrArg Prod.fst (unpack_pack min1.positive a b)
  have hp' : profileProject y.1=a' := by rw [hy1]; exact congrArg Prod.fst (unpack_pack min1.positive a' b')
  have ha : a=a' := hp.symm.trans ((congrArg Prod.fst he).trans hp')
  rw [←ha] at hy1 hb'
  have hz : x.2=y.2 := congrArg (fun z : FinalCell 223 => z.2) he
  unfold profileSpecial at hs
  rw [hp] at hs
  have h6 : a≠6 := fun h => hs (Or.inl h)
  have h22 : a≠22 := fun h => hs (Or.inr h)
  have hbb : b=b' := by
    simp [profileFiber,h6,h22] at hb hb'
    exact hb.trans hb'.symm
  apply Prod.ext
  · rw [hx1,hy1,hbb]
  · exact hz

#print axioms profile_fiber_step
#print axioms profile_fiber_run
#print axioms profile_real_pairs
#print axioms profile_special_bad
#print axioms profile_unique
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
