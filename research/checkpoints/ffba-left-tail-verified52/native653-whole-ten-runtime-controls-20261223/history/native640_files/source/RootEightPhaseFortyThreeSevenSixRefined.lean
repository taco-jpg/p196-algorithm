import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEvenOpening
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineExclusion
import Lean.PrivateName

/-! Remove the actual second6/W-head5 alternative using the same complete
phase44 terminal16 and phase46 maps. The old terminal16 factor is reused. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_six_phase50_nine_zero_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineExclusion
    `UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.phase50_nine_zero_factor))
macro "ffba_six_zero_reverse_nine_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineExclusion
    `UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.zero_reverse_nine_lower))
macro "ffba_six_fixed_eighteen_carry" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyNineSevenNineExclusion
    `UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion.fixed_eighteen_carry))

namespace PhaseFortyThreeSevenSixRefined

private theorem opening_five_source (l t m u w : Nat)
    (hrows : SevenSevenOpeningRows l t m u w) (hw : w=5) :
    m=9 ∧ u=0 := by
  rcases hrows with h | h | h | h | h | h <;> omega

private theorem opening_seven_source (l t m u w : Nat)
    (hrows : SevenSevenOpeningRows l t m u w) (hw : w=7) :
    l=10 ∨ l=15 := by
  rcases hrows with h | h | h | h | h | h <;> omega

private theorem six_five_row (w q n r y e h : Nat)
    (hrows : SevenEvenOpeningRows w q n r y e h)
    (hw : w=5) (hh : h=6) : q=0 ∧ n=10 ∧ r=0 := by
  rcases hrows with ⟨hvalue,hrow | hrow⟩ <;> omega

private theorem six_seven_row (w q n r y e h : Nat)
    (hrows : SevenEvenOpeningRows w q n r y e h)
    (hw : w=7) (hh : h=6) :
    q=0 ∧ n=14 ∧ r=1 ∧ y=10 ∧ e=1 := by
  rcases hrows with ⟨hvalue,hrow | hrow⟩ <;> omega


/-- The existing terminal16 factor forces P.head9. Its aligned image
has head18, so the complete phase46 map forces K.head10, contradicting
the zero reverse1 outlet of that SAME K. -/
theorem five_zero_even_source_impossible
    (B P A K : List Nat)
    (hP : bounded P) (hA : bounded A)
    (hPne : P≠[]) (hKne : K≠[])
    (hBr : exitCarry B.reverse 0=0)
    (hPr : exitCarry P.reverse 1=0)
    (hKr : exitCarry K.reverse 1=0)
    (hAword : A=aligned P 0 1)
    (h44 : sevenFollowingResidual (9::B) 1=(5::P)++[16])
    (h46 : 10::K=sevenPhase46Residual (10::A) 1 0) : False := by
  have hfactor := ffba_six_phase50_nine_zero_factor B hBr
  have hcut : nineZeroFiftyTail B=P++[16] := by
    calc
      nineZeroFiftyTail B=(twoFiftyResidual (9::B)).tail := by
        simpa only [List.tail_cons] using (congrArg List.tail hfactor).symm
      _=(sevenFollowingResidual (9::B) 1).tail := rfl
      _=P++[16] := by
        simpa only [List.cons_append,List.tail_cons] using congrArg List.tail h44
  have hlen : B.length=P.length := by
    have hh : B.length+1=P.length+1 := by
      simpa [nineZeroFiftyTail,digits_length] using congrArg List.length hcut
    exact Nat.add_right_cancel hh
  have hBne : B≠[] := by
    intro he
    apply hPne
    apply List.length_eq_zero.mp
    simpa only [he,List.length_nil] using hlen.symm
  obtain ⟨b,B0,hBword⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨p,T,hPword⟩ := List.exists_cons_of_ne_nil hPne
  have hquot : (p+exitCarry T.reverse 1)/10=0 := by
    simpa only [hPword,List.reverse_cons,exit_append,exitCarry] using hPr
  have hhead : (b+1)%10+9=p := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    simpa only [hBword,hPword,nineZeroFiftyTail,digits,
      List.cons_append,List.zipWith_cons_cons,List.headD_cons] using hh
  have hp := ffba_six_zero_reverse_nine_lower
    p (exitCarry T.reverse 1) ((b+1)%10) hquot hhead
  have hP9 : P=9::T := by simpa only [hp.1] using hPword
  let E := aligned T 0 1
  have hAshape : A=18::E := by
    have hh := hAword.trans ((congrArg (fun X : List Nat => aligned X 0 1) hP9).trans (aligned_cons 9 T 0 1))
    simpa only [E,hp.2,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
  have hE : bounded E := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 18 hx
  have hEr : exitCarry E.reverse 1≤1 :=
    exit_bound E.reverse 1 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
  have hAr : exitCarry A.reverse 1=1 := by
    rw [hAshape,List.reverse_cons,exit_append]
    change (18+exitCarry E.reverse 1)/10=1
    exact ffba_six_fixed_eighteen_carry (exitCarry E.reverse 1) hEr
  have hNrev : exitCarry (10::A).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hAr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hhi : (digits (10::A).reverse 1).reverse=
      1::(digits A.reverse 1).reverse := by
    simpa only [hAr,Nat.reduceAdd,Nat.reduceMod] using
      (ffba_phase53_seven_raw_reverse_digits_cons 10 A 1)
  have hKhead : K.headD 0=10 := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) h46
    unfold sevenPhase46Residual at hh
    rw [hNrev,hhi] at hh
    simpa only [hAshape,digits,exitCarry,List.cons_append,
      List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,
      Nat.add_zero] using hh
  have hKquot : (K.headD 0+exitCarry K.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head K 1 hKne).symm.trans hKr
  have hbad := ffba_six_zero_reverse_nine_lower
    10 (exitCarry K.tail.reverse 1) 1
    (by simpa only [hKhead] using hKquot) (by decide)
  exact (by decide : (10:Nat)≠9) hbad.1


/-- The earlier and even records are joined by their literal Q45 word. -/
theorem seven_six_five_impossible
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hEven : SevenEvenOpeningTrace Q)
    (h6 : (Q 49).tail.headD 0=6)
    (h5 : (Q 45).tail.tail.headD 0=5) : False := by
  have hFacts := (seven_seven_earlier_opening Q hEarlier).2
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,h45,h46word,h47,h48word,h49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hq,hr,he,hPf,hKf,hRf,hAdef,hDdef,
    hfull46,hfull48,hAP,hKP,hDK,hRK,hrows⟩ := hEven
  have hw5 : w=5 := by
    simpa only [h45,List.tail_cons,List.headD_cons] using h5
  have hh6 : h=6 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using h6
  obtain ⟨hq0,hn10,hr0⟩ := six_five_row w q n r y e h hrows hw5 hh6
  have hPr : exitCarry P.reverse 1=0 := hqdef.symm.trans hq0
  have hKr : exitCarry K.reverse 1=0 := hrdef.symm.trans hr0
  obtain ⟨L,M,W,N,Z,Y,H,h43E,h44E,h45E,h46E,h47E,h48E,h49E,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44,h46,h48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hWsame : W=w::P :=
    (List.cons.inj (List.cons.inj (h45E.symm.trans h45)).2).2
  have hW5 : W=5::P := by simpa only [hw5] using hWsame
  have hRowsActual : SevenSevenOpeningRows
      (L.headD 0) (exitCarry L.tail.reverse 0)
      (M.headD 0) (exitCarry M.reverse 0) 5 := by
    simpa only [h43E,h44E,h45E,hW5,List.tail_cons,List.headD_cons]
      using hFacts.1
  have hMports := opening_five_source
    (L.headD 0) (exitCarry L.tail.reverse 0)
    (M.headD 0) (exitCarry M.reverse 0) 5 hRowsActual rfl
  obtain ⟨m,B,hMword⟩ := List.exists_cons_of_ne_nil hMne
  have hm9 : m=9 := by simpa only [hMword,List.headD_cons] using hMports.1
  have hM9 : M=9::B := by simpa only [hm9] using hMword
  have hBquot : (9+exitCarry B.reverse 0)/10=0 := by
    simpa only [hM9,List.reverse_cons,exit_append,exitCarry] using hMports.2
  have hBr : exitCarry B.reverse 0=0 :=
    (ffba_six_zero_reverse_nine_lower
      9 (exitCarry B.reverse 0) 0 hBquot (by decide)).2
  have hmap44 : sevenFollowingResidual (9::B) 1=(5::P)++[16] := by
    simpa only [hM9,hW5] using h44
  have hmap46 : 10::K=sevenPhase46Residual (10::A) 1 0 := by
    simpa only [hn10] using hfull46
  exact five_zero_even_source_impossible B P A K
    hP hA hPne hKne hBr hPr hKr hAdef hmap44 hmap46

abbrev SevenSixRefinedFacts (Q : Nat → List Nat) : Prop :=
  (Q 45).tail.tail.headD 0=7 ∧
  ((Q 43).tail.tail.headD 0=10 ∨ (Q 43).tail.tail.headD 0=15) ∧
  exitCarry (Q 45).tail.tail.tail.reverse 1=0 ∧
  (Q 47).tail.headD 0=14 ∧ exitCarry (Q 47).tail.tail.reverse 1=1 ∧
  (Q 48).tail.headD 0=10 ∧ exitCarry (Q 48).tail.reverse 0=1

/-- Preserve the complete shared producer and append the surviving
actual word and port data. -/
theorem seven_six_refined_sources
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (h6 : (Q 49).tail.headD 0=6) :
    (SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q ∧
      SevenEvenOpeningTrace Q) ∧ SevenSixRefinedFacts Q := by
  have hkeep := seven_even_opening_sources Q hEarlier (Or.inl h6)
  have hnot5 : (Q 45).tail.tail.headD 0≠5 := by
    intro h5
    exact seven_six_five_impossible Q hEarlier hkeep.2.2 h6 h5
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,h45,h46word,h47,h48word,h49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hq,hr,he,hPf,hKf,hRf,hAdef,hDdef,
    hfull46,hfull48,hAP,hKP,hDK,hRK,hrows⟩ := hkeep.2.2
  have hw7 : w=7 := by
    rcases hrows.2 with h5 | h7
    · apply False.elim
      apply hnot5
      simp only [h45,List.tail_cons,List.headD_cons,h5.1]
    · exact h7.1
  have hh6 : h=6 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using h6
  obtain ⟨hq0,hn14,hr1,hy10,he1⟩ := six_seven_row w q n r y e h hrows hw7 hh6
  have hwActual : (Q 45).tail.tail.headD 0=7 := by
    simp only [h45,List.tail_cons,List.headD_cons,hw7]
  have hLActual := opening_seven_source
    ((Q 43).tail.tail.headD 0) (exitCarry (Q 43).tail.tail.tail.reverse 0)
    ((Q 44).tail.tail.headD 0) (exitCarry (Q 44).tail.tail.reverse 0)
    ((Q 45).tail.tail.headD 0) hkeep.2.1.1 hwActual
  refine ⟨hkeep,hwActual,hLActual,?_,?_,?_,?_,?_⟩
  · simpa only [h45,List.tail_cons] using hqdef.symm.trans hq0
  · simp only [h47,List.tail_cons,List.headD_cons,hn14]
  · simpa only [h47,List.tail_cons] using hrdef.symm.trans hr1
  · simp only [h48word,List.tail_cons,List.headD_cons,hy10]
  · simpa only [h48word,List.tail_cons] using hedef.symm.trans he1


theorem returning_phase43_seven_six_refined
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
    ((SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q ∧
      SevenEvenOpeningTrace Q) ∧ SevenSixRefinedFacts Q) := by
  have hkeep := returning_phase43_seven_seven_earlier Q h hsix hp hk7
  exact ⟨hkeep,seven_six_refined_sources Q hkeep.2 h6⟩

theorem returning_phase12_two_second9_seven_six_refined
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
    ((SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q ∧
      SevenEvenOpeningTrace Q) ∧ SevenSixRefinedFacts Q) := by
  have hkeep := returning_phase12_two_second9_seven_seven_earlier Q h P hrow12 h9 hk7
  exact ⟨hkeep,seven_six_refined_sources Q hkeep.2 h6⟩

#print axioms five_zero_even_source_impossible
#print axioms seven_six_five_impossible
#print axioms seven_six_refined_sources
#print axioms returning_phase43_seven_six_refined
#print axioms returning_phase12_two_second9_seven_six_refined
end PhaseFortyThreeSevenSixRefined
end UniformCapLeftTailDynamics
