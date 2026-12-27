import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixReverseZero
import Lean.PrivateName

/-! The surviving second8 branch has an actual following head between10
and13. The existing complete phase50 contradiction is reused at source17.
All source words, quotient inlets and full terminal maps remain literal.
This source has not been compiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_seven_eight_following_row" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightOpeningSources.eight_row_carry))

namespace PhaseFortyThreeSevenEightFollowingSources

private theorem nine_high_following_bit (t : Nat) (ht : t≤1)
    (h : (9+t)/10=1) : t=1 := by omega

private theorem high_non_nine_head_lower (r t : Nat) (ht : t≤1)
    (h : (r+t)/10=1) (h9 : r≠9) : 10≤r := by omega

private theorem three_pad_head_bound (d e r : Nat) (he : e≤1)
    (hr : r=d%10+(3+e)%10) : r≤13 := by
  have hm : d%10<10 := Nat.mod_lt _ (by decide)
  have hp : (3+e)%10=3+e := by omega
  rw [hp] at hr
  omega

/-- This attachment uses the existing b17 phase50 theorem on the same
actual R/X/J. Its actual aligned tail after source8 has inlet0. -/
theorem phase50_eight_nine_following_impossible
    (R X J : List Nat) (hR : bounded R) (hX : bounded X) (hJ : bounded J)
    (hRne : R≠[]) (hJne : J≠[])
    (hR9 : R.headD 0=9) (hRr : exitCarry R.reverse 0=1)
    (hXword : X=aligned (8::R) 0 0)
    (hmap : phase50SevenResidual X 15=J++[16])
    (hJtail : exitCarry J.tail.reverse 1=1) : False := by
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hr9 : r=9 := by simpa only [hRshape,List.headD_cons] using hR9
  have hRword : R=9::T := by simpa only [hr9] using hRshape
  have hT : bounded T := by
    intro x hx
    apply hR x
    rw [hRword]
    exact List.mem_cons_of_mem 9 hx
  have ht : exitCarry T.reverse 0≤1 := exit_bound T.reverse 0 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hquot : (9+exitCarry T.reverse 0)/10=1 := by
    simpa only [hRword,List.reverse_cons,exit_append,exitCarry] using hRr
  have hTr : exitCarry T.reverse 0=1 :=
    nine_high_following_bit (exitCarry T.reverse 0) ht hquot
  let B := aligned T 0 0
  have hAword : aligned R 0 0=9::B := by
    have hh := (congrArg (fun L : List Nat => aligned L 0 0) hRword).trans
      (aligned_cons 9 T 0 0)
    simpa only [B,hTr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hXshape : X=17::9::B := by
    have hh := hXword.trans (aligned_cons 8 R 0 0)
    simpa only [hRr,hAword,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hA : bounded (9::B) := by
    intro x hx
    apply hX x
    rw [hXshape]
    exact List.mem_cons_of_mem 17 hx
  have hfull : phase50SevenResidual (17::9::B) 15=J++[16] := by
    simpa only [hXshape] using hmap
  exact phase50_nine_following_impossible 17 B J (Or.inr rfl)
    hA hJ hJne hfull hJtail

/-- The existing same-J row supplies both actual reverse outlets.
The full same-J record remains in the result. -/
theorem seven_eight_following_head_ne_nine
    (Q : Nat → List Nat) (hSame : SevenSevenSameJTrace Q)
    (h8 : (Q 49).tail.headD 0=8) :
    SevenSevenSameJTrace Q ∧ (Q 49).tail.tail.headD 0≠9 := by
  have hkeep := hSame
  obtain ⟨z,R,X,J,Y,S,h49,h50,h51,h52,h53,
    hR,hRne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
    hXword,hYword,hfull50,hfull52,hmap50,hmap52,hrows52,hrows50,hS9⟩ := hSame
  have hz : z=8 := by simpa only [h49,List.tail_cons,List.headD_cons] using h8
  have hrow : SevenTailSourceRows 8 (exitCarry R.reverse 0) (X.headD 0)
      (J.headD 0) (exitCarry J.tail.reverse 1) := by
    simpa only [hz] using hrows50
  have hports := ffba_seven_eight_following_row (exitCarry R.reverse 0)
    (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1) hrow
  have hXactual : X=aligned (8::R) 0 0 := by simpa only [hz] using hXword
  refine ⟨hkeep,?_⟩
  intro h9
  have hR9 : R.headD 0=9 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using h9
  exact phase50_eight_nine_following_impossible R X J hR hX hJ
    hRne hJne hR9 hports.1 hXactual hmap50 hports.2.2.2

/-- The full terminal4 equation is retained before projecting its second
cell. The actual low inlet after the leading3 is (3+1)/10=0. -/
theorem phase48_three_following_head_bound
    (D R : List Nat) (hD : bounded D) (hDne : D≠[]) (hRne : R≠[])
    (hmap : sevenPhase48Residual (3::D) 14=(8::R)++[4]) :
    R.headD 0≤13 := by
  have he : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  obtain ⟨d,E,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hfull := hmap
  unfold sevenPhase48Residual at hfull
  rw [ffba_seven_six_zero_reverse_digits_cons 3 D 0] at hfull
  have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
  have hr : R.headD 0=(D.headD 0)%10+(3+exitCarry D.reverse 0)%10 := by
    simpa only [hDshape,hRshape,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hh.symm
  exact three_pad_head_bound (D.headD 0) (exitCarry D.reverse 0) (R.headD 0) he hr

/-- All three assertions concern the literal following word of Q49. -/
abbrev SevenEightFollowingHeadFacts (Q : Nat → List Nat) : Prop :=
  10≤(Q 49).tail.tail.headD 0 ∧ (Q 49).tail.tail.headD 0≤13 ∧
    (Q 49).tail.tail.headD 0≠9

/-- Preserve the complete earlier/opening producer, then constrain its
same R using the complete phase48 and phase50 equations. -/
theorem seven_eight_following_head_bounds
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hSame : SevenSevenSameJTrace Q)
    (h8 : (Q 49).tail.headD 0=8) :
    (SevenSevenEarlierTrace Q ∧ SevenSevenSameJTrace Q ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q := by
  have hKeep := seven_eight_opening_five Q hEarlier hSame h8
  have hNoNine := (seven_eight_following_head_ne_nine Q hSame h8).2
  have hEven : SevenEvenOpeningTrace Q := hKeep.2.2.2.1
  have hEight : SevenEightOpeningFacts Q := hKeep.2.2.2.2
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,
    hQ45,hQ46,hQ47,hQ48,hQ49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAP,hKP,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3Actual,hYr0,hRrActual⟩ := hEight
  have hy3 : y=3 := by
    simpa only [hQ48,List.tail_cons,List.headD_cons] using hy3Actual
  have hh8 : h=8 := by
    simpa only [hQ49,List.tail_cons,List.headD_cons] using h8
  have hRr : exitCarry R.reverse 0=1 := by
    simpa only [hQ49,List.tail_cons] using hRrActual
  have hR9 : R.headD 0≠9 := by
    intro h9
    apply hNoNine
    simpa only [hQ49,List.tail_cons,List.headD_cons] using h9
  have hfull : sevenPhase48Residual (3::D) 14=(8::R)++[4] := by
    simpa only [hy3,hh8] using hMap48
  have hUpper : R.headD 0≤13 :=
    phase48_three_following_head_bound D R hD hDne hRne hfull
  have ht : exitCarry R.tail.reverse 0≤1 :=
    ffba_seven_even_tail_bound R 0 hR (by decide)
  have hquot : (R.headD 0+exitCarry R.tail.reverse 0)/10=1 :=
    (ffba_seven_even_reverse_head R 0 hRne).symm.trans hRr
  have hLower : 10≤R.headD 0 :=
    high_non_nine_head_lower (R.headD 0) (exitCarry R.tail.reverse 0) ht hquot hR9
  refine ⟨hKeep,?_⟩
  simpa only [SevenEightFollowingHeadFacts,hQ49,List.tail_cons,List.headD_cons]
    using And.intro hLower (And.intro hUpper hR9)

/-- The entire original physical producer is retained as the first conjunct. -/
theorem returning_phase43_seven_eight_following_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q := by
  have hKeep := returning_phase43_seven_eight_opening_five Q h hsix hp hk7 h8
  have hNew := seven_eight_following_head_bounds Q
    hKeep.1.1.1.1.2 hKeep.1.1.1.2 h8
  exact ⟨hKeep,hNew.2⟩

/-- The original terminal2 witness and second9 hypothesis remain literal. -/
theorem returning_phase12_two_second9_seven_eight_following_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q := by
  have hKeep := returning_phase12_two_second9_seven_eight_opening_five Q h P hrow12 h9 hk7 h8
  have hNew := seven_eight_following_head_bounds Q
    hKeep.1.1.1.1.2 hKeep.1.1.1.2 h8
  exact ⟨hKeep,hNew.2⟩

#print axioms phase50_eight_nine_following_impossible
#print axioms seven_eight_following_head_ne_nine
#print axioms phase48_three_following_head_bound
#print axioms seven_eight_following_head_bounds
#print axioms returning_phase43_seven_eight_following_heads
#print axioms returning_phase12_two_second9_seven_eight_following_heads
end PhaseFortyThreeSevenEightFollowingSources
end UniformCapLeftTailDynamics
