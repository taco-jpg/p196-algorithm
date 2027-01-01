import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEvenOpening
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtyRefined
import Lean.PrivateName

/-! The actual second8 branch cannot use the phase45 source head7.
Complete terminal16/4 equations and computed low inlets are retained.
This source has not been compiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeThreeSameJ
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_seven_eight_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

namespace PhaseFortyThreeSevenEightOpeningSources

private theorem phase44_small_pad_bound (m b c p : Nat)
    (hm : m=1 ∨ m=10) (hc : c≤1)
    (hp : p=(b+(m+1)/10)%10+(m+c)%10) : p≤11 := by
  have hd : (b+(m+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hm with rfl | rfl <;> omega

private theorem fifteen_remainder (c : Nat) (hc : c≤1) :
    (15+c)%10=5+c := by omega

private theorem zero_head_quotient (c : Nat) (hc : c≤1) :
    (0+c)/10=0 := by omega

private theorem three_head_not_one (c : Nat) (hc : c≤1)
    (h : (3+c)/10=1) : False := by omega

/-- Only the scalar premises are present during this arithmetic. -/
private theorem phase46_fifteen_following_scalar
    (p c a v k r : Nat)
    (hp : p≤11) (hc : c≤1) (hv : v≤1) (hr : r≤1)
    (hPr : (p+c)/10=1)
    (ha : a=p%10+(p+c)%10)
    (hk : k=(a+1)%10+5+(a+v)/10)
    (hKr : (k+r)/10=1) :
    p=11 ∧ c=1 ∧ a=3 ∧ k=9 ∧ r=1 := by
  have hp9 : 9≤p := by omega
  by_cases h9 : p=9
  · have hc1 : c=1 := by omega
    have ha9 : a=9 := by
      simpa only [h9,hc1,Nat.reduceAdd,Nat.reduceMod] using ha
    have hk6 : k≤6 := by rw [ha9] at hk; omega
    exact False.elim (by omega)
  · have hp10 : 10≤p := by omega
    have hpm : p%10=p-10 := by omega
    have hpcm : (p+c)%10=p+c-10 := by omega
    rw [hpm,hpcm] at ha
    have ha3 : a≤3 := by omega
    have ham : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have haq : (a+v)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [ham,haq] at hk
    exact ⟨by omega,by omega,by omega,by omega,by omega⟩

private theorem eight_row_carry (d x j c : Nat)
    (h : SevenTailSourceRows 8 d x j c) :
    d=1 ∧ x=17 ∧ j=14 ∧ c=1 := by
  rcases h with h4 | h60 | h61 | h7 | h8 | h9
  all_goals omega

private theorem opening_seven_source (l t m u w : Nat)
    (h : SevenSevenOpeningRows l t m u w) (hw : w=7) :
    m=1 ∨ m=10 := by
  rcases h with h9 | h10 | h11 | h14 | h150 | h151
  all_goals omega

private theorem opening_five_source (l t m u w : Nat)
    (h : SevenSevenOpeningRows l t m u w) (hw : w=5) :
    (l=9 ∨ l=14) ∧ m=9 ∧ u=0 := by
  rcases h with h9 | h10 | h11 | h14 | h150 | h151
  all_goals omega

private theorem even_eight_carry (w q n r y e h : Nat)
    (hrows : SevenEvenOpeningRows w q n r y e h) (hh : h=8) :
    q=1 := by
  have he := hrows.1
  omega

private theorem even_eight_seven_row (w q n r y e h : Nat)
    (hrows : SevenEvenOpeningRows w q n r y e h)
    (hh : h=8) (hw : w=7) :
    q=1 ∧ n=15 ∧ r=1 ∧ y=12 ∧ e=1 := by
  have hq := even_eight_carry w q n r y e h hrows hh
  rcases hrows.2 with h5 | h7 <;> omega

private theorem even_eight_five_row (w q n r y e h : Nat)
    (hrows : SevenEvenOpeningRows w q n r y e h)
    (hh : h=8) (hw : w=5) :
    q=1 ∧ n=11 ∧ r=0 ∧ y=3 ∧ e=0 := by
  have hq := even_eight_carry w q n r y e h hrows hh
  rcases hrows.2 with h5 | h7 <;> omega

/-- The full phase44 map bounds the actual following source. Equal
length and nonempty P establish a genuine second source cell before
the complete terminal16 equation is projected. -/
theorem phase44_seven_tail_head_le_eleven
    (M P : List Nat) (hM : bounded M) (hPne : P≠[])
    (hHeads : M.headD 0=1 ∨ M.headD 0=10)
    (hlen : M.length=P.length+1)
    (hmap : sevenFollowingResidual M 1=(7::P)++[16]) :
    P.headD 0≤11 := by
  have hMne : M≠[] := by
    intro hm
    have hz : (0:Nat)=P.length+1 := by
      simpa only [hm,List.length_nil] using hlen
    exact Nat.succ_ne_zero P.length hz.symm
  obtain ⟨m,B,hMshape⟩ := List.exists_cons_of_ne_nil hMne
  have hBP : B.length=P.length := by
    have ht := hlen
    simp only [hMshape,List.length_cons] at ht
    exact Nat.add_right_cancel ht
  have hBne : B≠[] := by
    intro hb
    exact hPne (List.length_eq_zero_iff.mp
      (hBP.symm.trans (by simp only [hb,List.length_nil])))
  have hB : bounded B := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem m hx
  have hc : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hm : m=1 ∨ m=10 := by
    simpa only [hMshape,List.headD_cons] using hHeads
  obtain ⟨b,E,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨p,C,hPshape⟩ := List.exists_cons_of_ne_nil hPne
  have hfull := hmap
  rw [hMshape] at hfull
  unfold sevenFollowingResidual at hfull
  rw [ffba_seven_eight_reverse_digits_cons m B 0] at hfull
  have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
  have hp : P.headD 0=(B.headD 0+(m+1)/10)%10+
      (m+exitCarry B.reverse 0)%10 := by
    simpa only [hBshape,hPshape,digits,List.cons_append,
      List.zipWith_cons_cons,List.tail_cons,List.headD_cons] using hh.symm
  exact phase44_small_pad_bound m (B.headD 0)
    (exitCarry B.reverse 0) (P.headD 0) hm hc hp

/-- The exact phase46 residual determines the actual following ports.
The source aligned word retains low inlet0 and high inlet1. -/
theorem phase46_fifteen_following_forced
    (P A K : List Nat) (hP : bounded P) (hA : bounded A) (hK : bounded K)
    (hPne : P≠[]) (hAne : A≠[]) (hKne : K≠[])
    (hp11 : P.headD 0≤11)
    (hPr : exitCarry P.reverse 1=1)
    (hKr : exitCarry K.reverse 1=1)
    (hAword : A=aligned P 0 1)
    (hmap : 15::K=sevenPhase46Residual (15::A) 1 0) :
    P.headD 0=11 ∧ exitCarry P.tail.reverse 1=1 ∧
      A.headD 0=3 ∧ K.headD 0=9 ∧ exitCarry K.tail.reverse 1=1 := by
  have hc : exitCarry P.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound P 1 hP (by decide)
  have hv : exitCarry A.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound A 1 hA (by decide)
  have hr : exitCarry K.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound K 1 hK (by decide)
  have hAr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hPquot : (P.headD 0+exitCarry P.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head P 1 hPne).symm.trans hPr
  have hKquot : (K.headD 0+exitCarry K.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head K 1 hKne).symm.trans hKr
  have ha : A.headD 0=P.headD 0%10+
      (P.headD 0+exitCarry P.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using
      ffba_seven_even_aligned_head P A 0 1 hPne hAword
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have hfull := hmap
  unfold sevenPhase46Residual at hfull
  rw [ffba_seven_eight_reverse_digits_cons 15 A 1] at hfull
  have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
  have hkRaw : K.headD 0=(A.headD 0+1)%10+
      (15+exitCarry A.reverse 1)%10 := by
    simpa only [hAshape,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv] using hh
  have hk : K.headD 0=(A.headD 0+1)%10+5+
      (A.headD 0+exitCarry A.tail.reverse 1)/10 := by
    rw [fifteen_remainder (exitCarry A.reverse 1) hAr,
      ffba_seven_even_reverse_head A 1 hAne] at hkRaw
    simpa only [Nat.add_assoc] using hkRaw
  exact phase46_fifteen_following_scalar
    (P.headD 0) (exitCarry P.tail.reverse 1) (A.headD 0)
    (exitCarry A.tail.reverse 1) (K.headD 0) (exitCarry K.tail.reverse 1)
    hp11 hc hv hr hPquot ha hk hKquot

/-- The aligned 9/high1 cell is zero. At the true phase48 low inlet1
this makes the following target head3, contradicting the same target's
required reverse-zero outlet1. Both following words are actual tails. -/
theorem phase48_twelve_zero_following_impossible
    (K D R : List Nat) (hK : bounded K) (hD : bounded D) (hR : bounded R)
    (hKne : K≠[]) (hDne : D≠[]) (hRne : R≠[])
    (hK9 : K.headD 0=9) (hKtail : exitCarry K.tail.reverse 1=1)
    (hDword : D=aligned K 1 1)
    (hmap : sevenPhase48Residual (12::D) 14=(8::R)++[4])
    (hRr : exitCarry R.reverse 0=1) : False := by
  have hDhead : D.headD 0=0 := by
    have hh := ffba_seven_even_aligned_head K D 1 1 hKne hDword
    simpa only [hK9,hKtail,Nat.reduceAdd,Nat.reduceMod] using hh
  have hd : exitCarry D.tail.reverse 0≤1 :=
    ffba_seven_even_tail_bound D 0 hD (by decide)
  have hDr : exitCarry D.reverse 0=0 := by
    have hh := ffba_seven_even_reverse_head D 0 hDne
    rw [hDhead,zero_head_quotient (exitCarry D.tail.reverse 0) hd] at hh
    exact hh
  obtain ⟨d,E,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hd0 : d=0 := by simpa only [hDshape,List.headD_cons] using hDhead
  have hDzero : D=0::E := by simpa only [hd0] using hDshape
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hfull := hmap
  unfold sevenPhase48Residual at hfull
  rw [ffba_seven_eight_reverse_digits_cons 12 D 0,hDr] at hfull
  have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
  have hRhead : R.headD 0=3 := by
    simpa only [hDzero,hRshape,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hh.symm
  have ht : exitCarry R.tail.reverse 0≤1 :=
    ffba_seven_even_tail_bound R 0 hR (by decide)
  have hquot : (3+exitCarry R.tail.reverse 0)/10=1 := by
    have hq := (ffba_seven_even_reverse_head R 0 hRne).symm.trans hRr
    simpa only [hRhead] using hq
  exact three_head_not_one (exitCarry R.tail.reverse 0) ht hquot

/-- Projection of the existing same-J row on the literal Q49 tail. -/
theorem seven_eight_following_reverse_one
    (Q : Nat → List Nat) (hSame : SevenSevenSameJTrace Q)
    (h8 : (Q 49).tail.headD 0=8) :
    SevenSevenSameJTrace Q ∧ exitCarry (Q 49).tail.tail.reverse 0=1 := by
  have hkeep := hSame
  obtain ⟨z,R,X,J,Y,S,h49,h50,h51,h52,h53,
    hR,hRne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
    hXword,hYword,hfull50,hfull52,hmap50,hmap52,hrows52,hrows50,hS9⟩ := hSame
  have hz : z=8 := by simpa only [h49,List.tail_cons,List.headD_cons] using h8
  have hrow : SevenTailSourceRows 8 (exitCarry R.reverse 0) (X.headD 0)
      (J.headD 0) (exitCarry J.tail.reverse 1) := by
    simpa only [hz] using hrows50
  have hone := (eight_row_carry (exitCarry R.reverse 0) (X.headD 0)
    (J.headD 0) (exitCarry J.tail.reverse 1) hrow).1
  exact ⟨hkeep,by simpa only [h49,List.tail_cons] using hone⟩

abbrev SevenEightOpeningFacts (Q : Nat → List Nat) : Prop :=
  (Q 45).tail.tail.headD 0=5 ∧
  ((Q 43).tail.tail.headD 0=9 ∨ (Q 43).tail.tail.headD 0=14) ∧
  (Q 44).tail.tail.headD 0=9 ∧ exitCarry (Q 44).tail.tail.reverse 0=0 ∧
  exitCarry (Q 45).tail.tail.tail.reverse 1=1 ∧
  (Q 46).tail.headD 0=11 ∧ (Q 47).tail.headD 0=11 ∧
  exitCarry (Q 47).tail.tail.reverse 1=0 ∧
  (Q 48).tail.headD 0=3 ∧ exitCarry (Q 48).tail.reverse 0=0 ∧
  exitCarry (Q 49).tail.tail.reverse 0=1

/-- The phase44, phase46, phase48, and same-J records refer to the
same literal tails. The head7 source alternative is eliminated while
both head5 preimages, L.head9 and L.head14, remain explicit. -/
theorem seven_eight_opening_five
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hSame : SevenSevenSameJTrace Q)
    (h8 : (Q 49).tail.headD 0=8) :
    SevenSevenEarlierTrace Q ∧ SevenSevenSameJTrace Q ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q := by
  have hEarlierKeep := hEarlier
  have hSameKeep := hSame
  have hOpen := seven_even_opening_sources Q hEarlier (Or.inr h8)
  have hFacts := hOpen.2.1
  have hEvenKeep := hOpen.2.2
  have hRactual := (seven_eight_following_reverse_one Q hSame h8).2
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,hQ45,hQ46,hQ47,hQ48,hQ49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,hqdef,hrdef,hedef,
    hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,hMap46,hMap48,
    hAP,hKP,hDK,hRK,hrows⟩ := hOpen.2.2
  have hh8 : h=8 := by simpa only [hQ49,List.tail_cons,List.headD_cons] using h8
  have hRr : exitCarry R.reverse 0=1 := by
    simpa only [hQ49,List.tail_cons] using hRactual
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44word,h45,h46word,h47,h48word,h49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    h44,h46,h48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hWsame : W=w::P :=
    (List.cons.inj (List.cons.inj (h45.symm.trans hQ45)).2).2
  have hOpening :
      SevenSevenOpeningRows (L.headD 0) (exitCarry L.tail.reverse 0)
        (M.headD 0) (exitCarry M.reverse 0) w := by
    simpa only [h43,h44word,hQ45,List.tail_cons,List.headD_cons] using hFacts.1
  have hMlen : M.length=P.length+1 := by
    have hh := hML.trans hWL.symm
    simpa only [hWsame,List.length_cons] using hh
  have hw7impossible : w=7 → False := by
    intro hw7
    have hselected := even_eight_seven_row w q n r y e h hrows hh8 hw7
    have hq1 : q=1 := hselected.1
    have hn15 : n=15 := hselected.2.1
    have hr1 : r=1 := hselected.2.2.1
    have hy12 : y=12 := hselected.2.2.2.1
    have hMheads : M.headD 0=1 ∨ M.headD 0=10 :=
      opening_seven_source (L.headD 0) (exitCarry L.tail.reverse 0)
        (M.headD 0) (exitCarry M.reverse 0) w hOpening hw7
    have hMap44 : sevenFollowingResidual M 1=(7::P)++[16] := by
      simpa only [hWsame,hw7] using h44
    have hp11 := phase44_seven_tail_head_le_eleven M P hM hPne
      hMheads hMlen hMap44
    have hPr : exitCarry P.reverse 1=1 := hqdef.symm.trans hq1
    have hKr : exitCarry K.reverse 1=1 := hrdef.symm.trans hr1
    have h46actual : 15::K=sevenPhase46Residual (15::A) 1 0 := by
      simpa only [hn15] using hMap46
    have hforced := phase46_fifteen_following_forced P A K hP hA hK
      hPne hAne hKne hp11 hPr hKr hAword h46actual
    have h48actual : sevenPhase48Residual (12::D) 14=(8::R)++[4] := by
      simpa only [hy12,hh8] using hMap48
    exact phase48_twelve_zero_following_impossible K D R hK hD hR
      hKne hDne hRne hforced.2.2.2.1 hforced.2.2.2.2
      hDword h48actual hRr
  have hw5 : w=5 := by
    rcases hrows.2 with h5 | h7
    · exact h5.1
    · exact False.elim (hw7impossible h7.1)
  have hfive := even_eight_five_row w q n r y e h hrows hh8 hw5
  have hsource := opening_five_source (L.headD 0) (exitCarry L.tail.reverse 0)
    (M.headD 0) (exitCarry M.reverse 0) w hOpening hw5
  have hnew : SevenEightOpeningFacts Q := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hRactual⟩
    · simpa only [hQ45,List.tail_cons,List.headD_cons] using hw5
    · simpa only [h43,List.tail_cons] using hsource.1
    · simpa only [h44word,List.tail_cons] using hsource.2.1
    · simpa only [h44word,List.tail_cons] using hsource.2.2
    · simpa only [hQ45,List.tail_cons] using hqdef.symm.trans hfive.1
    · simpa only [hQ46,List.cons_append,List.tail_cons,List.headD_cons] using hfive.2.1
    · simpa only [hQ47,List.tail_cons,List.headD_cons] using hfive.2.1
    · simpa only [hQ47,List.tail_cons] using hrdef.symm.trans hfive.2.2.1
    · simpa only [hQ48,List.tail_cons,List.headD_cons] using hfive.2.2.2.1
    · simpa only [hQ48,List.tail_cons] using hedef.symm.trans hfive.2.2.2.2
  exact ⟨hEarlierKeep,hSameKeep,hFacts,hEvenKeep,hnew⟩

/-- Preserve the entire same-J, uniform54--60, and refined physical
producer before appending the new same-word second8 restriction. -/
theorem returning_phase43_seven_eight_opening_five
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q := by
  have hkeep := returning_phase43_seven_seven_sixty_refined Q h hsix hp hk7
  have hnew := seven_eight_opening_five Q hkeep.1.1.1.2 hkeep.1.1.2 h8
  exact ⟨hkeep,hnew.2.2⟩

theorem returning_phase12_two_second9_seven_eight_opening_five
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q := by
  have hkeep := returning_phase12_two_second9_seven_seven_sixty_refined Q h P hrow12 h9 hk7
  have hnew := seven_eight_opening_five Q hkeep.1.1.1.2 hkeep.1.1.2 h8
  exact ⟨hkeep,hnew.2.2⟩

#print axioms phase44_seven_tail_head_le_eleven
#print axioms phase46_fifteen_following_forced
#print axioms phase48_twelve_zero_following_impossible
#print axioms seven_eight_following_reverse_one
#print axioms seven_eight_opening_five
#print axioms returning_phase43_seven_eight_opening_five
#print axioms returning_phase12_two_second9_seven_eight_opening_five
end PhaseFortyThreeSevenEightOpeningSources
end UniformCapLeftTailDynamics
