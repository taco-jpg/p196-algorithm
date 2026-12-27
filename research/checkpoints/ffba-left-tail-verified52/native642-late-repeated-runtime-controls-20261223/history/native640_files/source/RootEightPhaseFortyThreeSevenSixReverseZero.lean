import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixRefined
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtyRefined
import Lean.PrivateName

/-! The surviving second6 branch has actual following reverse-zero outlet0.
The complete phase48 and phase50 maps refer to the same source words.
This source is uncompiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_seven_six_zero_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

namespace PhaseFortyThreeSevenSixReverseZero

private theorem fourteen_following_bound (a e k : Nat)
    (he : e≤1) (hk : k=(a+1)%10+(14+e)%10) : k≤14 := by
  have hm : (a+1)%10<10 := Nat.mod_lt _ (by decide)
  have hp : (14+e)%10=4+e := by omega
  rw [hp] at hk
  omega

private theorem ten_following_reverse_one_scalar (k c d u e r t : Nat)
    (hk : k≤14) (hc : c≤1) (hu : u≤1) (ht : t≤1)
    (hK : (k+c)/10=1)
    (hd : d=(k+1)%10+(k+c)%10)
    (he : e=(d+u)/10)
    (hr : r=(d+1)%10+(10+e)%10)
    (hR : (r+t)/10=1) : r=9 ∧ t=1 := by
  have hk9 : 9≤k := by omega
  have hkcases : k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega
  have hccases : c=0 ∨ c=1 := by omega
  have hucases : u=0 ∨ u=1 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rcases hccases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hd
  all_goals subst d
  all_goals rcases hucases with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv] at he
  all_goals subst e
  all_goals simp only [Nat.reduceAdd,Nat.reduceMod] at hr
  all_goals subst r
  all_goals constructor <;> omega

private theorem phase50_nine_pad_not_sixteen (b e : Nat)
    (hb : b=13 ∨ b=17) (he : e≤1)
    (h : (b+e)%10=16) : False := by
  rcases hb with rfl | rfl <;> omega

private theorem phase50_nine_pad_reverse_one_impossible (b e t c : Nat)
    (hb : b=13 ∨ b=17) (he : e≤1) (hc : c≤1)
    (ht : t=(b+e)%10) (h : (t+c)/10=1) : False := by
  rcases hb with rfl | rfl <;> omega

private theorem phase50_nine_low_inlet (b : Nat) (hb : b=13 ∨ b=17) :
    (b+1)/10=1 := by
  rcases hb with rfl | rfl <;> decide

private theorem sixty_six_one_following (z r x j c : Nat)
    (h : ThreeSixtyPhase50Rows z r x j c) (hz : z=6) (hr : r=1) :
    c=1 := by
  rcases h with h4 | h60 | h61 | h8 | h9 <;> omega

/-- The true phase46 low inlet after14 is1. Only the complete map
is projected; no independent next coefficient is supplied. -/
theorem phase46_fourteen_next_head_bound
    (A K : List Nat) (hA : bounded A) (hAne : A≠[])
    (hmap : 14::K=sevenPhase46Residual (14::A) 1 0) :
    K.headD 0≤14 := by
  have he : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have hfull := hmap
  unfold sevenPhase46Residual at hfull
  rw [ffba_seven_six_zero_reverse_digits_cons 14 A 1] at hfull
  have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
  have hk : K.headD 0=(A.headD 0+1)%10+
      (14+exitCarry A.reverse 1)%10 := by
    simpa only [hAshape,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv] using hh
  exact fourteen_following_bound (A.headD 0) (exitCarry A.reverse 1)
    (K.headD 0) he hk

/-- If the actual target R had reverse-zero outlet1, the complete
phase48 map would force its first cell9 and its following outlet1. -/
theorem phase48_ten_reverse_one_head_nine
    (K D R : List Nat) (hK : bounded K) (hD : bounded D) (hR : bounded R)
    (hKne : K≠[]) (hDne : D≠[]) (hRne : R≠[])
    (hk : K.headD 0≤14) (hKr : exitCarry K.reverse 1=1)
    (hDword : D=aligned K 1 1)
    (hmap : sevenPhase48Residual (10::D) 14=(6::R)++[4])
    (hRr : exitCarry R.reverse 0=1) :
    R.headD 0=9 ∧ exitCarry R.tail.reverse 0=1 := by
  have hc : exitCarry K.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound K 1 hK (by decide)
  have hu : exitCarry D.tail.reverse 0≤1 :=
    ffba_seven_even_tail_bound D 0 hD (by decide)
  have ht : exitCarry R.tail.reverse 0≤1 :=
    ffba_seven_even_tail_bound R 0 hR (by decide)
  have hKquot : (K.headD 0+exitCarry K.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head K 1 hKne).symm.trans hKr
  have hd := ffba_seven_even_aligned_head K D 1 1 hKne hDword
  have he := ffba_seven_even_reverse_head D 0 hDne
  have hRquot : (R.headD 0+exitCarry R.tail.reverse 0)/10=1 :=
    (ffba_seven_even_reverse_head R 0 hRne).symm.trans hRr
  obtain ⟨d,E,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hfull := hmap
  unfold sevenPhase48Residual at hfull
  rw [ffba_seven_six_zero_reverse_digits_cons 10 D 0] at hfull
  have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
  have hr : R.headD 0=(D.headD 0+1)%10+
      (10+exitCarry D.reverse 0)%10 := by
    simpa only [hDshape,hRshape,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv] using hh.symm
  exact ten_following_reverse_one_scalar (K.headD 0) (exitCarry K.tail.reverse 1)
    (D.headD 0) (exitCarry D.tail.reverse 0) (exitCarry D.reverse 0)
    (R.headD 0) (exitCarry R.tail.reverse 0) hk hc hu ht hKquot hd he hr hRquot

/-- The terminal16 remains decisive when J is a singleton. For longer
J, its true following reverse-one outlet cannot start with3 or4. -/
theorem phase50_nine_following_impossible
    (b : Nat) (B J : List Nat) (hb : b=13 ∨ b=17) (hA : bounded (9::B)) (hJ : bounded J) (hJne : J≠[])
    (hmap : phase50SevenResidual (b::9::B) 15=J++[16])
    (hJtail : exitCarry J.tail.reverse 1=1) : False := by
  have hinlet : (b+1)/10=1 := phase50_nine_low_inlet b hb
  have he : exitCarry (9::B).reverse 0≤1 :=
    exit_bound (9::B).reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  obtain ⟨j,T,hJshape⟩ := List.exists_cons_of_ne_nil hJne
  have hfull := hmap
  unfold phase50SevenResidual at hfull
  rw [ffba_seven_six_zero_reverse_digits_cons b (9::B) 0] at hfull
  have hh := congrArg (fun X : List Nat => X.tail.headD 0) hfull
  cases T with
  | nil =>
      have hbad : (b+exitCarry (9::B).reverse 0)%10=16 := by
        simpa only [hJshape,digits,hinlet,List.cons_append,List.nil_append,
          List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add] using hh
      exact phase50_nine_pad_not_sixteen b (exitCarry (9::B).reverse 0) hb he hbad
  | cons t V =>
      have ht : t=(b+exitCarry (9::B).reverse 0)%10 := by
        simpa only [hJshape,digits,hinlet,List.cons_append,List.zipWith_cons_cons,
          List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,Nat.zero_add] using hh.symm
      have hV : bounded V := by
        intro x hx
        apply hJ x
        rw [hJshape]
        exact List.mem_cons_of_mem j (List.mem_cons_of_mem t hx)
      have hc : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
        (fun x hx => hV x (List.mem_reverse.mp hx))
      have hquot : (t+exitCarry V.reverse 1)/10=1 := by
        simpa only [hJshape,List.tail_cons,List.reverse_cons,exit_append,
          exitCarry] using hJtail
      exact phase50_nine_pad_reverse_one_impossible b (exitCarry (9::B).reverse 0)
        t (exitCarry V.reverse 1) hb he hc ht hquot

/-- At the literal source6::R, head9 and following reverse-zero outlet1
give X=13::9::B with the actual aligned B. -/
theorem phase50_six_nine_following_impossible
    (R X J : List Nat) (hX : bounded X) (hJ : bounded J)
    (hRne : R≠[]) (hJne : J≠[])
    (hR9 : R.headD 0=9) (hRt : exitCarry R.tail.reverse 0=1)
    (hRr : exitCarry R.reverse 0=1)
    (hXword : X=aligned (6::R) 0 0)
    (hmap : phase50SevenResidual X 15=J++[16])
    (hJtail : exitCarry J.tail.reverse 1=1) : False := by
  obtain ⟨r,T,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hr9 : r=9 := by simpa only [hRshape,List.headD_cons] using hR9
  have hRword : R=9::T := by simpa only [hr9] using hRshape
  have hTr : exitCarry T.reverse 0=1 := by
    simpa only [hRword,List.tail_cons] using hRt
  let B := aligned T 0 0
  have hAword : aligned R 0 0=9::B := by
    have hh := (congrArg (fun L : List Nat => aligned L 0 0) hRword).trans
      (aligned_cons 9 T 0 0)
    simpa only [B,hTr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hXshape : X=13::9::B := by
    have hh := hXword.trans (aligned_cons 6 R 0 0)
    simpa only [hRr,hAword,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hA : bounded (9::B) := by
    intro x hx
    apply hX x
    rw [hXshape]
    exact List.mem_cons_of_mem 13 hx
  have hfull : phase50SevenResidual (13::9::B) 15=J++[16] := by
    simpa only [hXshape] using hmap
  exact phase50_nine_following_impossible 13 B J (Or.inl rfl) hA hJ hJne hfull hJtail

private theorem bit_nonzero_is_one (r : Nat) (hr : r≤1) (h0 : r≠0) :
    r=1 := by omega

abbrev SevenSixZeroFollowingTrace (Q : Nat → List Nat) : Prop :=
  ((SevenSevenEarlierTrace Q ∧ SevenSevenOpeningFacts Q ∧
    SevenEvenOpeningTrace Q) ∧ SevenSixRefinedFacts Q) ∧
    exitCarry (Q 49).tail.tail.reverse 0=0

/-- The complete earlier, same-J and phase50--60 records use one Q.
The conclusion preserves all supplied records and the full second6
producer, while excluding only the following reverse-zero outlet1. -/
theorem seven_six_following_reverse_zero
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hSame : SevenSevenSameJTrace Q) (hSixty : ThreeSixtySourceTrace Q)
    (h6 : (Q 49).tail.headD 0=6) :
    SevenSevenSameJTrace Q ∧ ThreeSixtySourceTrace Q ∧
      SevenSixZeroFollowingTrace Q := by
  have hSameKeep := hSame
  have hSixtyKeep := hSixty
  have hSixKeep := seven_six_refined_sources Q hEarlier h6
  have hFacts := hSixKeep.2
  obtain ⟨hw7,hLset,hPzero,hQ4714,hKrActual,hQ4810,hYrActual⟩ := hFacts
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,hQ45,hQ46,hQ47,hQ48,hQ49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,hqdef,hrdef,hedef,
    hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,hMap46,hMap48,
    hAP,hKP,hDK,hRK,hrows⟩ := hSixKeep.1.2.2
  have hn14 : n=14 := by
    simpa only [hQ47,List.tail_cons,List.headD_cons] using hQ4714
  have hy10 : y=10 := by
    simpa only [hQ48,List.tail_cons,List.headD_cons] using hQ4810
  have hh6 : h=6 := by
    simpa only [hQ49,List.tail_cons,List.headD_cons] using h6
  have hKr : exitCarry K.reverse 1=1 := by
    simpa only [hQ47,List.tail_cons] using hKrActual
  have h46 : 14::K=sevenPhase46Residual (14::A) 1 0 := by
    simpa only [hn14] using hMap46
  have hk14 := phase46_fourteen_next_head_bound A K hA hAne h46
  have h48 : sevenPhase48Residual (10::D) 14=(6::R)++[4] := by
    simpa only [hy10,hh6] using hMap48
  obtain ⟨z0,R0,X,J,Y,S,h49s,h50s,h51s,h52s,h53s,
    hR0b,hR0ne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
    hXword,hYword,hfull50,hfull52,hmap50,hmap52,hrows52,hrows50,hS9⟩ := hSame
  have hz6 : z0=6 := by
    simpa only [h49s,List.tail_cons,List.headD_cons] using h6
  have hR0 : R0=R :=
    (List.cons.inj (List.cons.inj (h49s.symm.trans hQ49)).2).2
  have hXactual : X=aligned (6::R) 0 0 := by
    simpa only [hz6,hR0] using hXword
  obtain ⟨z60,s60,t60,q60,a60,d60,R60,X60,J60,Y60,S60,T60,V60,B60,
    h49c,h50c,h51c,h52c,h53c,hSTc,h54c,h55c,h56c,
    hRc,hXc,hJc,hYc,hSc,hTc,hTnec,hVc,hBc,hBnec,
    htc,hqc,hSrc,hTfc,hBfc,hVdefc,hac,hdc,h54mapc,hBlenc,
    h50mapc,h52mapc,hrow60,hrow52,hrow50⟩ := hSixty
  have hz60 : z60=6 := by
    simpa only [h49c,List.tail_cons,List.headD_cons] using h6
  have hR60 : R60=R :=
    (List.cons.inj (List.cons.inj (h49c.symm.trans hQ49)).2).2
  have hJ60 : J60=J := (List.cons.inj (h51c.symm.trans h51s)).2
  have hrowNow : ThreeSixtyPhase50Rows 6 (exitCarry R.reverse 0)
      (X60.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1) := by
    simpa only [hz60,hR60,hJ60] using hrow50
  have hRbound : exitCarry R.reverse 0≤1 := exit_bound R.reverse 0 (by decide)
    (fun x hx => hR x (List.mem_reverse.mp hx))
  have hRzero : exitCarry R.reverse 0=0 := by
    by_cases hz : exitCarry R.reverse 0=0
    · exact hz
    · have hRone := bit_nonzero_is_one (exitCarry R.reverse 0) hRbound hz
      have hfirst := phase48_ten_reverse_one_head_nine K D R hK hD hR
        hKne hDne hRne hk14 hKr hDword h48 hRone
      have hJtail := sixty_six_one_following 6 (exitCarry R.reverse 0)
        (X60.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1)
        hrowNow rfl hRone
      exact False.elim (phase50_six_nine_following_impossible R X J
        hX hJ hRne hJne hfirst.1 hfirst.2 hRone hXactual hmap50 hJtail)
  exact ⟨hSameKeep,hSixtyKeep,hSixKeep,
    by simpa only [hQ49,List.tail_cons] using hRzero⟩

theorem returning_phase43_seven_six_reverse_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    ((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q := by
  have hkeep := returning_phase43_seven_seven_sixty_refined Q h hsix hp hk7
  have hnew := seven_six_following_reverse_zero Q hkeep.1.1.1.2
    hkeep.1.1.2 hkeep.2.2.2 h6
  exact ⟨hkeep,hnew.2.2⟩

theorem returning_phase12_two_second9_seven_six_reverse_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    ((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_seven_sixty_refined Q h P hrow12 h9 hk7
  have hnew := seven_six_following_reverse_zero Q hkeep.1.1.1.2
    hkeep.1.1.2 hkeep.2.2.2 h6
  exact ⟨hkeep,hnew.2.2⟩

#print axioms phase46_fourteen_next_head_bound
#print axioms phase48_ten_reverse_one_head_nine
#print axioms phase50_nine_following_impossible
#print axioms phase50_six_nine_following_impossible
#print axioms seven_six_following_reverse_zero
#print axioms returning_phase43_seven_six_reverse_zero
#print axioms returning_phase12_two_second9_seven_six_reverse_zero
end PhaseFortyThreeSevenSixReverseZero
end UniformCapLeftTailDynamics
