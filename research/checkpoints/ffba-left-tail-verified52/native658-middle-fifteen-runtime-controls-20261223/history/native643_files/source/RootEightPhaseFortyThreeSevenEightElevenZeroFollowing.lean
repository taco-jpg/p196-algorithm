import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixRemainingRows

/-! The remaining r11/c0 row retains the complete inner phase50 and
phase52 maps. The same phase49 following source has a head at most7
and a nonempty tail. All original physical conclusions remain literal.
This source is uncompiled and has not received independent review. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenZeroFollowing

def eightElevenPhase50Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[8+exitCarry B 0])
    ((2+exitCarry B.reverse 0)::(digits B.reverse 0).reverse)

def eightElevenPhase52Tail (G : List Nat) : List Nat :=
  List.zipWith (·+·) (digits G 0++[4+exitCarry G 0])
    ((1+exitCarry G.reverse 1)::(digits G.reverse 1).reverse)

private theorem eleven_zero_row_projection
    (r c x u z f s d : Nat) (h : EightLeadingRows r c x u z f s d)
    (hr : r=11) (hc : c=0) (hz : z=0) :
    x=2 ∧ u=10 ∧ f=1 ∧ s=11 := by
  rcases h with h10 | h11a | h11b | h11c | h11d |
    h12a | h12b | h12c | h12d | h13
  · omega
  · exact ⟨h11a.2.2.1,h11a.2.2.2.1,
      h11a.2.2.2.2.2.1,h11a.2.2.2.2.2.2⟩
  all_goals omega

private theorem small_pad_remainder
    (p e : Nat) (hp : p≤2) (he : e≤1) : (p+e)%10=p+e := by
  apply Nat.mod_eq_of_lt
  omega

/-- Only scalar ports enter the arithmetic; actual words remain outside. -/
private theorem inner_source_arithmetic
    (t c b d a q : Nat) (hc : c≤1) (hd : d≤1) (hq : q≤1)
    (htr : (t+c)/10=0)
    (hb : b=(t+1)%10+(t+c)%10)
    (ha : a=b%10+2+(b+d)/10)
    (har : (a+q)/10=0) :
    t≤7 ∧ (t+1)/10=0 ∧ b=2*t+1+c ∧ 3≤a ∧ a≤9 ∧
      ((b≤7 ∧ (b+d)/10=0 ∧ a=b+2) ∨
        (10≤b ∧ b≤16 ∧ (b+d)/10=1 ∧ a+7=b)) := by
  have ht : t≤9 := by omega
  have ht8 : t≤8 := by omega
  have hmodt : (t+1)%10=t+1 := by omega
  have hmodtc : (t+c)%10=t+c := by omega
  have hb' : b=2*t+1+c := by omega
  have ha9 : a≤9 := by omega
  have hbcut : b≤7 ∨ (10≤b ∧ b≤16) := by omega
  refine ⟨?_,?_,hb',?_,ha9,?_⟩
  · omega
  · omega
  · omega
  · rcases hbcut with hlo | hhi
    · exact Or.inl ⟨hlo,by omega,by omega⟩
    · exact Or.inr ⟨hhi.1,hhi.2,by omega,by omega⟩

private theorem singleton_terminal_scalar
    (b : Nat) (hb : b≤7 ∨ (10≤b ∧ b≤16))
    (h : 8+b/10+b%10=16) : False := by
  rcases hb with hb | hb <;> omega

/-- The leading2 changes the forward inlet from1 to0. -/
theorem phase50_two_complete_factor
    (B : List Nat) (hB : bounded B) :
    eightPhase50Inner (2::B)=10::eightElevenPhase50Tail B := by
  have he : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hdiv : (2+exitCarry B.reverse 0)/10=0 :=
    ffba_seven_eight_ten_small_reverse 2 (exitCarry B.reverse 0) (by decide) he
  have hmod := small_pad_remainder 2 (exitCarry B.reverse 0) (by decide) he
  unfold eightPhase50Inner eightElevenPhase50Tail
  rw [ffba_seven_six_zero_reverse_digits_cons 2 B 0]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hdiv,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- A singleton source would make the retained terminal16 at most15. -/
theorem phase50_two_singleton_impossible
    (b : Nat) (A : List Nat) (hb : b≤7 ∨ (10≤b ∧ b≤16))
    (hmap : eightElevenPhase50Tail [b]=A++[16]) : False := by
  have hh := congrArg (fun W : List Nat => W.reverse.headD 0) hmap
  have hlast : 8+b/10+b%10=16 := by
    simpa only [eightElevenPhase50Tail,digits,exitCarry,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.cons_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,List.reverse_append,List.headD_cons,
      Nat.add_zero] using hh
  exact singleton_terminal_scalar b hb hlast

/-- The phase52 reflected inlet stays1 after peeling the leading1. -/
theorem phase52_one_complete_factor
    (G : List Nat) (hG : bounded G) :
    List.zipWith (·+·) (digits (1::G) 1++[4+exitCarry (1::G) 1])
      (9::(digits (1::G).reverse 1).reverse)=11::eightElevenPhase52Tail G := by
  have he : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hmod := small_pad_remainder 1 (exitCarry G.reverse 1) (by decide) he
  unfold eightElevenPhase52Tail
  rw [ffba_seven_six_zero_reverse_digits_cons 1 G 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hmod,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

abbrev SevenEightElevenZeroFollowingTrace (Q : Nat → List Nat) : Prop :=
  ∃ (t b : Nat) (T E B D A G V : List Nat),
    Q 49=7::8::11::T ∧ Q 50=15::17::2::B ∧
    Q 51=7::14::10::A ∧ Q 52=15::9::1::G ∧ Q 53=9::5::11::V ∧
    T=t::E ∧ B=b::D ∧ B=aligned T 1 0 ∧ D=aligned E 0 0 ∧ G=aligned A 1 1 ∧
    bounded T ∧ bounded E ∧ bounded B ∧ bounded D ∧
    bounded A ∧ bounded G ∧ bounded V ∧
    T≠[] ∧ E≠[] ∧ B≠[] ∧ D≠[] ∧ A≠[] ∧ G≠[] ∧ V≠[] ∧
    exitCarry T.reverse 0=0 ∧ exitCarry T 1=0 ∧ exitCarry E 0=0 ∧
    exitCarry A.reverse 1=0 ∧ t≤7 ∧ b=2*t+1+exitCarry E.reverse 0 ∧
    3≤A.headD 0 ∧ A.headD 0≤9 ∧
    ((b≤7 ∧ exitCarry B.reverse 0=0 ∧ A.headD 0=b+2) ∨
      (10≤b ∧ b≤16 ∧ exitCarry B.reverse 0=1 ∧ A.headD 0+7=b)) ∧
    G.headD 0=(A.headD 0+1)%10+
      (A.headD 0+exitCarry A.tail.reverse 1)%10 ∧
    V.headD 0=G.headD 0%10+1+exitCarry G.reverse 1 ∧ V.headD 0≤11 ∧
    exitCarry V 1=1 ∧
    A.length=B.length ∧ G.length=A.length ∧ V.length=G.length ∧ D.length=E.length ∧
    eightPhase50Inner (2::B)=(10::A)++[16] ∧
    eightElevenPhase50Tail B=A++[16] ∧
    List.zipWith (·+·) (digits (1::G) 1++[4+exitCarry (1::G) 1])
      (9::(digits (1::G).reverse 1).reverse)=(11::V)++[10] ∧
    eightElevenPhase52Tail G=V++[10]

theorem seven_eight_eleven_zero_following_sources
    (Q : Nat → List Nat) (hLeading : SevenEightLeadingTrace Q)
    (hSix : SevenEightSixRemainingRowsFacts Q)
    (h11 : (Q 49).tail.tail.headD 0=11)
    (hzero : exitCarry (Q 49).tail.tail.tail.reverse 0=0) :
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenZeroFollowingTrace Q ∧
      (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[] := by
  have hKeep := hLeading
  have hSixKeep := hSix
  have hActualPort := hSix.2.1 h11
  obtain ⟨r,x,T,B,U,F,W,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hW,hTne,hBne,hUne,hFne,hWne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hWr,hWf,hBT,hUB,hFU,hWF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hWhead,hLeadingRows⟩ := hLeading
  have hr11 : r=11 := by simpa only [h49,List.tail_cons,List.headD_cons] using h11
  have hTr : exitCarry T.reverse 0=0 := by
    simpa only [h49,List.tail_cons] using hzero
  have hAtailr : exitCarry U.tail.reverse 1=0 := by
    simpa only [h51,List.tail_cons] using hActualPort
  obtain ⟨hx2,hu10,hf1,hw11⟩ := eleven_zero_row_projection r
    (exitCarry T.reverse 0) x (U.headD 0) (exitCarry U.tail.reverse 1)
    (F.headD 0) (W.headD 0) (exitCarry F.tail.reverse 1)
    hLeadingRows hr11 hTr hAtailr
  obtain ⟨u,A,hUcons⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u=10 := by simpa only [hUcons,List.headD_cons] using hu10
  have hUshape : U=10::A := by simpa only [hu] using hUcons
  have hA : bounded A := by
    intro a ha
    apply hU a
    rw [hUshape]
    exact List.mem_cons_of_mem 10 ha
  have hAr : exitCarry A.reverse 1=0 := by
    simpa only [hUshape,List.tail_cons] using hAtailr
  have hAB : A.length=B.length := by
    have hh : A.length+1=B.length+1 := by
      simpa only [hUshape,List.length_cons] using hUB
    exact Nat.add_right_cancel hh
  have hAne : A≠[] := by
    intro hz
    have hb0 : B.length=0 := by
      simpa only [hz,List.length_nil] using hAB.symm
    exact hBne (List.length_eq_zero.mp hb0)
  have hCut50actual : eightPhase50Inner (2::B)=(10::A)++[16] := by
    simpa only [hx2,hUshape] using hCut50
  have hTail50 : eightElevenPhase50Tail B=A++[16] := by
    have hh := hCut50actual
    rw [phase50_two_complete_factor B hB] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have hAfirst := ffba_seven_even_padded_head B A 0 0
    (2+exitCarry B.reverse 0) (8+exitCarry B 0) 16 hBne hAne hTail50
  have hAhead : A.headD 0=B.headD 0%10+2+exitCarry B.reverse 0 := by
    simpa only [Nat.add_zero,Nat.add_assoc] using hAfirst.symm
  obtain ⟨t,E,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have hE : bounded E := by
    intro a ha
    apply hT a
    rw [hTshape]
    exact List.mem_cons_of_mem t ha
  let b := B.headD 0
  have hc : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun a ha => hE a (List.mem_reverse.mp ha))
  have hd := ffba_seven_even_tail_bound B 0 hB (by decide)
  have hq := ffba_seven_even_tail_bound A 1 hA (by decide)
  have htr : (t+exitCarry E.reverse 0)/10=0 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry] using hTr
  have hb : b=(t+1)%10+(t+exitCarry E.reverse 0)%10 := by
    have hh := ffba_seven_even_aligned_head T B 1 0 hTne hBdef
    simpa only [b,hTshape,List.tail_cons,List.headD_cons] using hh
  have hBr : exitCarry B.reverse 0=(b+exitCarry B.tail.reverse 0)/10 :=
    ffba_seven_even_reverse_head B 0 hBne
  have hha : A.headD 0=b%10+2+(b+exitCarry B.tail.reverse 0)/10 := by
    simpa only [b,hBr] using hAhead
  have hArq : (A.headD 0+exitCarry A.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head A 1 hAne).symm.trans hAr
  obtain ⟨ht7,htdiv,hbformula,hAlo,hAhi,hbrows⟩ := inner_source_arithmetic t
    (exitCarry E.reverse 0) b (exitCarry B.tail.reverse 0) (A.headD 0)
    (exitCarry A.tail.reverse 1) hc hd hq htr hb hha hArq
  have hBRows : (b≤7 ∧ exitCarry B.reverse 0=0 ∧ A.headD 0=b+2) ∨
      (10≤b ∧ b≤16 ∧ exitCarry B.reverse 0=1 ∧ A.headD 0+7=b) := by
    simpa only [hBr] using hbrows
  have hBcut : b≤7 ∨ (10≤b ∧ b≤16) := by
    rcases hBRows with hlo | hhi
    · exact Or.inl hlo.1
    · exact Or.inr ⟨hhi.1,hhi.2.1⟩
  let D := aligned E 0 0
  have hDdef : D=aligned E 0 0 := rfl
  have hBshape : B=b::D := by
    have hBcons : B=aligned (t::E) 1 0 := by
      simpa only [hTshape] using hBdef
    have hh := hBcons.trans (aligned_cons t E 1 0)
    rw [← hb,htdiv] at hh
    exact hh
  have hD : bounded D := by
    intro a ha
    apply hB a
    rw [hBshape]
    exact List.mem_cons_of_mem b ha
  have hDE : D.length=E.length := by
    have hh : D.length+1=E.length+1 := by
      simpa only [hBshape,hTshape,List.length_cons] using hBT
    exact Nat.add_right_cancel hh
  have hEne : E≠[] := by
    intro hz
    have hBsingle : B=[b] := by
      simpa only [D,hz,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hBshape
    exact phase50_two_singleton_impossible b A hBcut (by simpa only [hBsingle] using hTail50)
  have hDne : D≠[] := by
    intro hz
    have he0 : E.length=0 := by
      simpa only [hz,List.length_nil] using hDE.symm
    exact hEne (List.length_eq_zero.mp he0)
  have hEf : exitCarry E 0=0 := by
    simpa only [hTshape,exitCarry,htdiv] using hTf
  let G := aligned A 1 1
  have hGdef : G=aligned A 1 1 := rfl
  have hFshape : F=1::G := by
    change F=1::aligned A 1 1
    simpa only [hUshape,aligned_cons,hAr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hFdef
  have hG : bounded G := by
    intro a ha
    apply hF a
    rw [hFshape]
    exact List.mem_cons_of_mem 1 ha
  have hGA : G.length=A.length := by
    have hh : G.length+1=A.length+1 := by
      simpa only [hFshape,hUshape,List.length_cons] using hFU
    exact Nat.add_right_cancel hh
  have hGne : G≠[] := by
    intro hz
    have ha0 : A.length=0 := by
      simpa only [hz,List.length_nil] using hGA.symm
    exact hAne (List.length_eq_zero.mp ha0)
  have hGhead := ffba_seven_even_aligned_head A G 1 1 hAne hGdef
  obtain ⟨w,V,hWcons⟩ := List.exists_cons_of_ne_nil hWne
  have hw : w=11 := by simpa only [hWcons,List.headD_cons] using hw11
  have hWshape : W=11::V := by simpa only [hw] using hWcons
  have hV : bounded V := by
    intro a ha
    apply hW a
    rw [hWshape]
    exact List.mem_cons_of_mem 11 ha
  have hVG : V.length=G.length := by
    have hh : V.length+1=G.length+1 := by
      simpa only [hWshape,hFshape,List.length_cons] using hWF
    exact Nat.add_right_cancel hh
  have hVne : V≠[] := by
    intro hz
    have hg0 : G.length=0 := by
      simpa only [hz,List.length_nil] using hVG.symm
    exact hGne (List.length_eq_zero.mp hg0)
  have hCut52actual :
      List.zipWith (·+·) (digits (1::G) 1++[4+exitCarry (1::G) 1])
        (9::(digits (1::G).reverse 1).reverse)=(11::V)++[10] := by
    simpa only [hFshape,hWshape] using hCut52
  have hTail52 : eightElevenPhase52Tail G=V++[10] := by
    have hh := hCut52actual
    rw [phase52_one_complete_factor G hG] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have hVfirst := ffba_seven_even_padded_head G V 0 1
    (1+exitCarry G.reverse 1) (4+exitCarry G 0) 10 hGne hVne hTail52
  have hVhead : V.headD 0=G.headD 0%10+1+exitCarry G.reverse 1 := by
    simpa only [Nat.add_zero,Nat.add_assoc] using hVfirst.symm
  have hVupper : V.headD 0≤11 := by
    exact phase52_zero_two_following_bound 1 G V hG (by decide) hCut52actual
  have hVf : exitCarry V 1=1 := by
    simpa only [hWshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWf
  have hQ49 : Q 49=7::8::11::T := by simpa only [hr11] using h49
  have hQ50 : Q 50=15::17::2::B := by simpa only [hx2] using h50
  have hQ51 : Q 51=7::14::10::A := by simpa only [hUshape] using h51
  have hQ52 : Q 52=15::9::1::G := by simpa only [hFshape] using h52
  have hQ53 : Q 53=9::5::11::V := by simpa only [hWshape] using h53
  refine ⟨hKeep,hSixKeep,?_,?_,?_⟩
  · exact ⟨t,b,T,E,B,D,A,G,V,hQ49,hQ50,hQ51,hQ52,hQ53,
      hTshape,hBshape,hBdef,hDdef,hGdef,hT,hE,hB,hD,hA,hG,hV,
      hTne,hEne,hBne,hDne,hAne,hGne,hVne,hTr,hTf,hEf,hAr,ht7,hbformula,
      hAlo,hAhi,hBRows,hGhead,hVhead,hVupper,hVf,hAB,hGA,hVG,hDE,
      hCut50actual,hTail50,hCut52actual,hTail52⟩
  · simpa only [hQ49,hTshape,List.tail_cons,List.headD_cons] using ht7
  · simpa only [hQ49,hTshape,List.tail_cons] using hEne

theorem returning_phase43_seven_eight_eleven_zero_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[]) := by
  have hKeep := returning_phase43_seven_eight_six_remaining_rows Q h hsix hp hk7 h8
  have hLeadingParent := hKeep.1.1.1
  have hLeading : SevenEightLeadingTrace Q := hLeadingParent.2.1
  refine ⟨hKeep,?_⟩
  intro h11 hzero
  exact (seven_eight_eleven_zero_following_sources Q hLeading hKeep.2 h11 hzero).2.2

theorem returning_phase12_two_second9_seven_eight_eleven_zero_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[]) := by
  have hKeep := returning_phase12_two_second9_seven_eight_six_remaining_rows Q h P hrow12 h9 hk7 h8
  have hLeadingParent := hKeep.1.1.1
  have hLeading : SevenEightLeadingTrace Q := hLeadingParent.2.1
  refine ⟨hKeep,?_⟩
  intro h11 hzero
  exact (seven_eight_eleven_zero_following_sources Q hLeading hKeep.2 h11 hzero).2.2

end PhaseFortyThreeSevenEightElevenZeroFollowing
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroFollowing.phase50_two_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroFollowing.phase50_two_singleton_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroFollowing.phase52_one_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroFollowing.seven_eight_eleven_zero_following_sources

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroFollowing.returning_phase43_seven_eight_eleven_zero_following

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenZeroFollowing.returning_phase12_two_second9_seven_eight_eleven_zero_following
