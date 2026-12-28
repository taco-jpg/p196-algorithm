import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightTwelveBound
import Lean.PrivateName

/-! The actual second8/r10 row has a small following word at phase53.
The complete terminal16 and terminal10 residuals retain the same
suffixes and their true low inlets. This source has not been compiled. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads

open PhaseFortyThreeSevenEightTwelveBound

macro "ffba_seven_eight_ten_small_reverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightLeadingSources.small_reverse_quotient))

namespace PhaseFortyThreeSevenEightTenFollowing

def eightTenPhase50Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[8+exitCarry B 0])
    ((1+exitCarry B.reverse 0)::(digits B.reverse 0).reverse)

def eightTenPhase52Tail (G : List Nat) : List Nat :=
  List.zipWith (·+·) (digits G 0++[4+exitCarry G 0])
    (0::(digits G.reverse 1).reverse)

/-- Project the existing correlated row without the actual-word context. -/
private theorem ten_row_projection
    (r c x u z f s d : Nat) (h : EightLeadingRows r c x u z f s d)
    (hr : r=10) : x=1 ∧ u=9 ∧ z=1 ∧ f=0 ∧ s=10 := by
  rcases h with h10 | h11a | h11b | h11c | h11d |
    h12a | h12b | h12c | h12d | h13
  · exact ⟨h10.2.2.1,h10.2.2.2.1,h10.2.2.2.2.1,
      h10.2.2.2.2.2.1,h10.2.2.2.2.2.2⟩
  all_goals omega

private theorem one_reverse_remainder
    (e : Nat) (he : e≤1) : (1+e)%10=1+e := by
  apply Nat.mod_eq_of_lt
  omega

private theorem one_padding_head_bound
    (b e : Nat) (he : e≤1) : b%10+(1+e)≤11 := by
  have hm := Nat.mod_lt b (by decide : 0<10)
  omega

private theorem aligned_small_head_scalar
    (a c g : Nat) (ha : a≤11) (hc : c≤1)
    (hquot : (a+c)/10=1)
    (hg : g=(a+1)%10+(a+c)%10) : 9≤a ∧ g≤4 := by
  constructor <;> omega

/-- The leading1 changes the actual phase50 forward inlet from1 to0. -/
theorem phase50_one_complete_factor
    (B : List Nat) (hB : bounded B) :
    eightPhase50Inner (1::B)=9::eightTenPhase50Tail B := by
  have he : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hdiv : (1+exitCarry B.reverse 0)/10=0 :=
    ffba_seven_eight_ten_small_reverse 1 (exitCarry B.reverse 0) (by decide) he
  have hmod := one_reverse_remainder (exitCarry B.reverse 0) he
  unfold eightPhase50Inner eightTenPhase50Tail
  rw [ffba_seven_six_zero_reverse_digits_cons 1 B 0]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,hdiv,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- The complete terminal16 equation bounds the actual following head. -/
theorem phase50_one_following_head
    (B A : List Nat) (hB : bounded B) (hBne : B≠[]) (hAne : A≠[])
    (hmap : eightTenPhase50Tail B=A++[16]) :
    A.headD 0=B.headD 0%10+(1+exitCarry B.reverse 0) ∧ A.headD 0≤11 := by
  have he : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hh := ffba_seven_even_padded_head B A 0 0
    (1+exitCarry B.reverse 0) (8+exitCarry B 0) 16 hBne hAne hmap
  have hhead : A.headD 0=B.headD 0%10+(1+exitCarry B.reverse 0) := by
    simpa only [Nat.add_zero] using hh.symm
  refine ⟨hhead,?_⟩
  simpa only [hhead] using one_padding_head_bound (B.headD 0) (exitCarry B.reverse 0) he

/-- The same aligned word has a small head and reverse outlet0. -/
theorem aligned_eleven_reverse_one
    (A G : List Nat) (hA : bounded A) (hG : bounded G)
    (hAne : A≠[]) (hGne : G≠[]) (ha : A.headD 0≤11)
    (hAr : exitCarry A.reverse 1=1) (hGdef : G=aligned A 1 1) :
    9≤A.headD 0 ∧ G.headD 0≤4 ∧ exitCarry G.reverse 1=0 := by
  have hc := ffba_seven_even_tail_bound A 1 hA (by decide)
  have hquot : (A.headD 0+exitCarry A.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head A 1 hAne).symm.trans hAr
  have hhead := ffba_seven_even_aligned_head A G 1 1 hAne hGdef
  have hs := aligned_small_head_scalar (A.headD 0) (exitCarry A.tail.reverse 1)
    (G.headD 0) ha hc hquot hhead
  have hgc := ffba_seven_even_tail_bound G 1 hG (by decide)
  have hg7 : G.headD 0≤7 := Nat.le_trans hs.2 (by decide)
  have hgq := ffba_seven_eight_ten_small_reverse
    (G.headD 0) (exitCarry G.tail.reverse 1) hg7 hgc
  exact ⟨hs.1,hs.2,(ffba_seven_even_reverse_head G 1 hGne).trans hgq⟩

/-- The leading0 changes the actual phase52 forward inlet from1 to0;
the reverse inlet of the retained suffix remains1. -/
theorem phase52_zero_complete_factor
    (G : List Nat) (hGr : exitCarry G.reverse 1=0) :
    List.zipWith (·+·) (digits (0::G) 1++[4+exitCarry (0::G) 1])
      (9::(digits (0::G).reverse 1).reverse)=10::eightTenPhase52Tail G := by
  unfold eightTenPhase52Tail
  rw [ffba_seven_six_zero_reverse_digits_cons 0 G 1]
  simp only [digits,exitCarry,hGr,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- A complete terminal10 map is used only after both suffixes are nonempty. -/
theorem phase52_zero_following_head
    (G V : List Nat) (hGne : G≠[]) (hVne : V≠[]) (hG4 : G.headD 0≤4)
    (hmap : eightTenPhase52Tail G=V++[10]) :
    V.headD 0=G.headD 0 ∧ V.headD 0≤4 := by
  have hh := ffba_seven_even_padded_head G V 0 1 0 (4+exitCarry G 0) 10
    hGne hVne hmap
  have hglt : G.headD 0<10 := Nat.lt_of_le_of_lt hG4 (by decide)
  have hhead : V.headD 0=G.headD 0 := by
    simpa only [Nat.add_zero,Nat.mod_eq_of_lt hglt] using hh.symm
  refine ⟨hhead,?_⟩
  simpa only [hhead] using hG4

abbrev SevenEightTenFollowingTrace (Q : Nat → List Nat) : Prop :=
  ∃ (B A G V : List Nat),
    Q 50=15::17::1::B ∧ Q 51=7::14::9::A ∧
    Q 52=15::9::0::G ∧ Q 53=9::5::10::V ∧
    bounded B ∧ bounded A ∧ bounded G ∧ bounded V ∧
    B≠[] ∧ A≠[] ∧ G≠[] ∧ V≠[] ∧
    G=aligned A 1 1 ∧ exitCarry A.reverse 1=1 ∧
    9≤A.headD 0 ∧ A.headD 0≤11 ∧ G.headD 0≤4 ∧ exitCarry G.reverse 1=0 ∧
    V.headD 0=G.headD 0 ∧ V.headD 0≤4 ∧
    exitCarry V 1=1 ∧ exitCarry V.reverse 1=0 ∧
    A.length=B.length ∧ G.length=A.length ∧ V.length=G.length ∧
    eightPhase50Inner (1::B)=(9::A)++[16] ∧
    eightTenPhase50Tail B=A++[16] ∧
    List.zipWith (·+·) (digits (0::G) 1++[4+exitCarry (0::G) 1])
      (9::(digits (0::G).reverse 1).reverse)=(10::V)++[10] ∧
    eightTenPhase52Tail G=V++[10]

theorem seven_eight_ten_following_sources
    (Q : Nat → List Nat) (hLeading : SevenEightLeadingTrace Q)
    (h10 : (Q 49).tail.tail.headD 0=10) :
    SevenEightLeadingTrace Q ∧ SevenEightTenFollowingTrace Q ∧
      (Q 53).tail.tail.tail.headD 0≤4 ∧
      exitCarry (Q 53).tail.tail.tail.reverse 1=0 := by
  have hKeep := hLeading
  obtain ⟨r,x,T,B,U,F,W,h49,h50,h51,h52,h53,hBdef,hFdef,
    hT,hB,hU,hF,hW,hTne,hBne,hUne,hFne,hWne,hrlo,hrhi,hx7,
    hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hWr,hWf,hBT,hUB,hFU,hWF,
    hMap50,hMap52,hCut50,hCut52,hFhead,hWhead,hLeadingRows⟩ := hLeading
  have hr10 : r=10 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using h10
  obtain ⟨hx1,hu9,hAr1,hf0,hw10⟩ := ten_row_projection r
    (exitCarry T.reverse 0) x (U.headD 0) (exitCarry U.tail.reverse 1)
    (F.headD 0) (W.headD 0) (exitCarry F.tail.reverse 1) hLeadingRows hr10
  obtain ⟨u,A,hUcons⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u=9 := by simpa only [hUcons,List.headD_cons] using hu9
  have hUshape : U=9::A := by simpa only [hu] using hUcons
  have hA : bounded A := by
    intro a ha
    apply hU a
    rw [hUshape]
    exact List.mem_cons_of_mem 9 ha
  have hAr : exitCarry A.reverse 1=1 := by
    simpa only [hUshape,List.tail_cons] using hAr1
  have hAB : A.length=B.length := by
    have hh : A.length+1=B.length+1 := by
      simpa only [hUshape,List.length_cons] using hUB
    exact Nat.add_right_cancel hh
  have hAne : A≠[] := by
    intro hz
    have hb0 : B.length=0 := by
      simpa only [hz,List.length_nil] using hAB.symm
    exact hBne (List.length_eq_zero.mp hb0)
  have hCut50actual : eightPhase50Inner (1::B)=(9::A)++[16] := by
    simpa only [hx1,hUshape] using hCut50
  have hTail50 : eightTenPhase50Tail B=A++[16] := by
    have hh := hCut50actual
    rw [phase50_one_complete_factor B hB] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have hAhead := phase50_one_following_head B A hB hBne hAne hTail50
  let G := aligned A 1 1
  have hGdef : G=aligned A 1 1 := rfl
  have hFshape : F=0::G := by
    change F=0::aligned A 1 1
    simpa only [hUshape,aligned_cons,hAr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hFdef
  have hG : bounded G := by
    intro a ha
    apply hF a
    rw [hFshape]
    exact List.mem_cons_of_mem 0 ha
  have hGA : G.length=A.length := by
    have hh : G.length+1=A.length+1 := by
      simpa only [hFshape,hUshape,List.length_cons] using hFU
    exact Nat.add_right_cancel hh
  have hGne : G≠[] := by
    intro hz
    have ha0 : A.length=0 := by
      simpa only [hz,List.length_nil] using hGA.symm
    exact hAne (List.length_eq_zero.mp ha0)
  obtain ⟨hA9,hG4,hGr⟩ := aligned_eleven_reverse_one A G hA hG hAne hGne
    hAhead.2 hAr hGdef
  obtain ⟨w,V,hWcons⟩ := List.exists_cons_of_ne_nil hWne
  have hw : w=10 := by simpa only [hWcons,List.headD_cons] using hw10
  have hWshape : W=10::V := by simpa only [hw] using hWcons
  have hV : bounded V := by
    intro a ha
    apply hW a
    rw [hWshape]
    exact List.mem_cons_of_mem 10 ha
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
      List.zipWith (·+·) (digits (0::G) 1++[4+exitCarry (0::G) 1])
        (9::(digits (0::G).reverse 1).reverse)=(10::V)++[10] := by
    simpa only [hFshape,hWshape] using hCut52
  have hTail52 : eightTenPhase52Tail G=V++[10] := by
    have hh := hCut52actual
    rw [phase52_zero_complete_factor G hGr] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  have hVhead := phase52_zero_following_head G V hGne hVne hG4 hTail52
  have hVf : exitCarry V 1=1 := by
    simpa only [hWshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hWf
  have hvc := ffba_seven_even_tail_bound V 1 hV (by decide)
  have hv7 : V.headD 0≤7 := Nat.le_trans hVhead.2 (by decide)
  have hvq := ffba_seven_eight_ten_small_reverse
    (V.headD 0) (exitCarry V.tail.reverse 1) hv7 hvc
  have hVr : exitCarry V.reverse 1=0 :=
    (ffba_seven_even_reverse_head V 1 hVne).trans hvq
  have hQ50 : Q 50=15::17::1::B := by simpa only [hx1] using h50
  have hQ51 : Q 51=7::14::9::A := by simpa only [hUshape] using h51
  have hQ52 : Q 52=15::9::0::G := by simpa only [hFshape] using h52
  have hQ53 : Q 53=9::5::10::V := by simpa only [hWshape] using h53
  refine ⟨hKeep,?_,?_,?_⟩
  · exact ⟨B,A,G,V,hQ50,hQ51,hQ52,hQ53,hB,hA,hG,hV,hBne,hAne,hGne,hVne,
      hGdef,hAr,hA9,hAhead.2,hG4,hGr,hVhead.1,hVhead.2,hVf,hVr,hAB,hGA,hVG,
      hCut50actual,hTail50,hCut52actual,hTail52⟩
  · simpa only [hQ53,List.tail_cons] using hVhead.2
  · simpa only [hQ53,List.tail_cons] using hVr

theorem returning_phase43_seven_eight_ten_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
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
          exitCarry (Q 53).tail.tail.tail.reverse 1=0) := by
  have hKeep := returning_phase43_seven_eight_twelve Q h hsix hp hk7 h8
  have hLeading : SevenEightLeadingTrace Q := hKeep.1.2.1
  refine ⟨hKeep,?_⟩
  intro h10
  exact (seven_eight_ten_following_sources Q hLeading h10).2

theorem returning_phase12_two_second9_seven_eight_ten_following
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    ((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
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
          exitCarry (Q 53).tail.tail.tail.reverse 1=0) := by
  have hKeep := returning_phase12_two_second9_seven_eight_twelve Q h P hrow12 h9 hk7 h8
  have hLeading : SevenEightLeadingTrace Q := hKeep.1.2.1
  refine ⟨hKeep,?_⟩
  intro h10
  exact (seven_eight_ten_following_sources Q hLeading h10).2

end PhaseFortyThreeSevenEightTenFollowing
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTenFollowing.phase50_one_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTenFollowing.phase50_one_following_head
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTenFollowing.aligned_eleven_reverse_one
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTenFollowing.phase52_zero_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTenFollowing.phase52_zero_following_head
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTenFollowing.seven_eight_ten_following_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTenFollowing.returning_phase43_seven_eight_ten_following
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightTenFollowing.returning_phase12_two_second9_seven_eight_ten_following
