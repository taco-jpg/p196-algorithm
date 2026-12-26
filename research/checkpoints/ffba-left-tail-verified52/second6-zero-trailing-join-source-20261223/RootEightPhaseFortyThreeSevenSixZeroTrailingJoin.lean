import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroTerminal

/-! The phase50 and phase52 trailing records are obtained from the actual
shared words. The phase48 restriction then removes the18,8 row on that
same R. The last8/Jlast16 arm remains conditional; in that arm its actual
preceding source is14 and its prefix is nonempty by the retained leading
rows. No new scalar classification or generic carry theorem is proved. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeSevenSixZeroLeading
open PhaseFortyThreeSevenSixZeroTerminal
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortySixFiftyComplete PhaseFiftyOneFiftyThreeComplete
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeTrailingSources PhaseFortyThreeThreeTrailingPairs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenSixZeroTrailingJoin

/-- This is only a projection of the existing seven correlated rows. -/
private theorem leading_source_head_upper
    (k c d r t x v j z : Nat)
    (h : SixZeroLeadingRows k c d r t x v j z) : r≤9 := by
  rcases h with h | h | h | h | h | h | h
  all_goals omega

/-- The existing row with preceding coefficient6 requires carry1.
Thus the prefix preceding the literal source6 cannot be empty. -/
private theorem trailing_pair_six_zero_impossible
    (d a x j : Nat) (h : TrailingPairRows d 6 0 a x j) : False := by
  rcases h with h | h | h | h | h | h | h | h
  all_goals omega

abbrev SixZeroWholeTrailingJoin (D R X J Y S : List Nat) : Prop :=
  bounded D ∧ bounded R ∧ bounded X ∧ bounded J ∧ bounded Y ∧
  R.headD 0≤9 ∧ exitCarry R 0=0 ∧ exitCarry J 0=1 ∧
  X=aligned (6::R) 0 0 ∧ Y=aligned J 0 1 ∧
  (List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    (0::(digits D.reverse 0).reverse)=R++[4]) ∧
  phase50SevenResidual X 15=J++[16] ∧
  phase52FifteenResidual Y=S++[10] ∧
  Phase50TrailingSources (6::R) X ∧ Phase52TrailingSources J Y ∧
  Phase50TrailingPairs (6::R) X J ∧
  ∃ (F B G : List Nat) (p d a x j : Nat),
    R=F++[p,d] ∧ X=B++[a,x] ∧ J=G++[j] ∧
    B=aligned (6::F) 0 (p/10) ∧
    TrailingPairRows d p (exitCarry F 0) a x j ∧
    ((j=12 ∧ exitCarry G 0=0) ∨ (j=16 ∧ exitCarry G 0=1)) ∧
    ¬(d=8 ∧ p=18) ∧
    (d=8 → j=16 →
      p=14 ∧ exitCarry F 0=0 ∧ a=8 ∧ x=17 ∧ F≠[])

/-- Accepted trailing suppliers consume the complete terminal16/10
equations on the identical X/J/Y words. Stripping the leading6 uses the
whole source equality and retains the real p/10 reflected inlet. -/
theorem six_zero_complete_trailing_join
    (D R X J Y S : List Nat)
    (hD : bounded D) (hR : bounded R) (hX : bounded X)
    (hJ : bounded J) (hY : bounded Y)
    (hRhead : R.headD 0≤9) (hRf : exitCarry R 0=0)
    (hJf : exitCarry J 0=1)
    (hXword : X=aligned (6::R) 0 0) (hYword : Y=aligned J 0 1)
    (h48 : List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
      (0::(digits D.reverse 0).reverse)=R++[4])
    (h50 : phase50SevenResidual X 15=J++[16])
    (h52 : phase52FifteenResidual Y=S++[10]) :
    SixZeroWholeTrailingJoin D R X J Y S := by
  have h6R : bounded (6::R) := by
    intro n hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · decide
    · exact hR n hn
  have h6Rf : exitCarry (6::R) 0=0 := by
    simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
  have hraw50 := phase50_complete_trailing_sources
    (6::R) X J h6R hX h6Rf hXword h50
  have hraw52 := phase52_complete_trailing_sources
    J Y S hJ hY hJf hYword h52
  have hrawPairs := phase50_complete_trailing_pairs
    (6::R) X J Y h6R hX hraw50.2.2.2 hraw52.2.2.2 h50
  have hPairsKeep := hrawPairs.2.2.2
  obtain ⟨P,B,G,p,d,a,x,j,hSource,hXshape,hJshape,hBword,hRows,hGrows⟩ :=
    hrawPairs.2.2.2
  have hPne : P≠[] := by
    intro hnil
    have hp : p=6 := by
      have hh := congrArg (fun A : List Nat => A.headD 0) hSource.symm
      simpa only [hnil,List.nil_append,List.headD_cons] using hh
    have hbad : TrailingPairRows d 6 0 a x j := by
      simpa only [hnil,hp,exitCarry] using hRows
    exact trailing_pair_six_zero_impossible d a x j hbad
  obtain ⟨p0,F,hPshape⟩ := List.exists_cons_of_ne_nil hPne
  have hCons : 6::R=p0::(F++[p,d]) := by
    simpa only [hPshape,List.cons_append] using hSource
  have hp0 : p0=6 := (List.cons.inj hCons).1.symm
  have hRshape : R=F++[p,d] := (List.cons.inj hCons).2
  have hCarry : exitCarry P 0=exitCarry F 0 := by
    simp only [hPshape,hp0,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
  have hBactual : B=aligned (6::F) 0 (p/10) := by
    simpa only [hPshape,hp0] using hBword
  have hRowsActual : TrailingPairRows d p (exitCarry F 0) a x j := by
    simpa only [hCarry] using hRows
  have hNo := phase48_zero_pad_no_eighteen_eight D R hD h48
  have hNotLast : ¬(d=8 ∧ p=18) := by
    rintro ⟨hd,hp⟩
    exact hNo F (by simpa only [hd,hp] using hRshape)
  have hConditional : d=8 → j=16 →
      p=14 ∧ exitCarry F 0=0 ∧ a=8 ∧ x=17 ∧ F≠[] := by
    intro hd hj
    have hR8 : R=F++[p,8] := by simpa only [hd] using hRshape
    have hRows8 : TrailingPairRows 8 p (exitCarry F 0) a x 16 := by
      simpa only [hd,hj] using hRowsActual
    have h14 := phase48_eight_sixteen_preceding_fourteen
      D R F p a x hD h48 hR8 hRows8
    refine ⟨h14.1,h14.2.1,h14.2.2.1,h14.2.2.2,?_⟩
    intro hnil
    have hh : R.headD 0=14 := by
      simp only [hRshape,hnil,List.nil_append,h14.1,List.headD_cons]
    omega
  exact ⟨hD,hR,hX,hJ,hY,hRhead,hRf,hJf,hXword,hYword,h48,h50,h52,
    hraw50.2.2.2,hraw52.2.2.2,hPairsKeep,
    F,B,G,p,d,a,x,j,hRshape,hXshape,hJshape,hBactual,
    hRowsActual,hGrows,hNotLast,hConditional⟩

/-- The full physical words identify both the preceding D and the same
R/X/J/Y/S suffixes. The two original full prefix equations are retained
in addition to all terminal residuals and the actual trailing rows. -/
abbrev SevenSixZeroTrailingJoinTrace (Q : Nat → List Nat) : Prop :=
  ∃ D R X J Y S : List Nat,
    Q 48=14::10::D ∧ Q 49=7::6::R ∧ Q 50=15::X ∧
    Q 51=7::J ∧ Q 52=15::Y ∧ Q 53=9::S ∧
    phase50Prefix (15::X)=(7::J)++[16] ∧
    phase52Prefix (15::Y)=(9::S)++[10] ∧
    SixZeroWholeTrailingJoin D R X J Y S

theorem seven_six_zero_actual_trailing_join
    (Q : Nat → List Nat) (hZero : SevenSixZeroFollowingTrace Q)
    (hSame : SevenSevenSameJTrace Q)
    (hLeading : SevenSixZeroLeadingTrace Q) :
    SevenSixZeroFollowingTrace Q ∧ SevenSevenSameJTrace Q ∧
      SevenSixZeroLeadingTrace Q ∧ SevenSixZeroTrailingJoinTrace Q := by
  have hZeroKeep := hZero
  have hSameKeep := hSame
  have hLeadingKeep := hLeading
  obtain ⟨w,q,n,r,y,e,h,P0,A0,K0,D0,R0,h45z,h46z,h47z,h48z,h49z,
    hP0,hA0,hK0,hD0,hR0,hPne0,hAne0,hKne0,hDne0,hRne0,
    hqdef,hrdef,hedef,hqb,hrb,heb,hPf,hKf,hRf0,hEvenRest⟩ := hZero.1.1.2.2
  obtain ⟨L,M,P,A,K,D,R,E,U,F,T,h43,h44,h45,h46,h47,h48,h49,
    h50,h51,h52,h53,hMdef,hAdef,hDdef,hEdef,hFdef,hE,hU,hF,hT,
    hEne,hUne,hFne,hTne,hDr,hUr,hFr,hTr,hmap44,hmap46,hmap48,
    hmap50,hmap52,hcut46,hcut48,hcut50,hcut52,hLeadingRows,
    hPrecedingRows,hLset,hFhead,hThead,hTlo,hThi⟩ := hLeading
  obtain ⟨z,Rs,X,J,Y,S,h49s,h50s,h51s,h52s,h53s,
    hRsb,hRsne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
    hXdef,hYdef,hfull50,hfull52,hmap50s,hmap52s,hrows52,hrows50,hS9⟩ := hSame
  have hz : z=6 := by
    have hh := congrArg (fun A : List Nat => A.tail.headD 0) (h49s.symm.trans h49)
    simpa only [List.tail_cons,List.headD_cons] using hh
  have hDsame : D0=D :=
    (List.cons.inj (List.cons.inj (h48z.symm.trans h48)).2).2
  have hR0same : R0=R :=
    (List.cons.inj (List.cons.inj (h49z.symm.trans h49)).2).2
  have hRssame : Rs=R :=
    (List.cons.inj (List.cons.inj (h49s.symm.trans h49)).2).2
  have hD : bounded D := by simpa only [hDsame] using hD0
  have hR : bounded R := by simpa only [hRssame] using hRsb
  have hRf : exitCarry R 0=0 := by simpa only [hR0same] using hRf0
  have hXword : X=aligned (6::R) 0 0 := by
    simpa only [hz,hRssame] using hXdef
  have hRhead : R.headD 0≤9 := leading_source_head_upper
    (K.headD 0) (exitCarry K.tail.reverse 1) (D.headD 0)
    (R.headD 0) (exitCarry R.tail.reverse 0) (E.headD 0)
    (exitCarry E.reverse 0) (U.headD 0) (exitCarry U.tail.reverse 1)
    hLeadingRows
  have hJoined := six_zero_complete_trailing_join D R X J Y S
    hD hR hX hJ hY hRhead hRf hJf hXword hYdef hcut48 hmap50s hmap52s
  exact ⟨hZeroKeep,hSameKeep,hLeadingKeep,D,R,X,J,Y,S,h48,h49,
    h50s,h51s,h52s,h53s,hfull50,hfull52,hJoined⟩

theorem returning_phase43_seven_six_zero_trailing_join
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q) ∧
      SevenSixZeroTerminalTrace Q) ∧ SevenSixZeroTrailingJoinTrace Q := by
  have hkeep := returning_phase43_seven_six_zero_terminal Q h hsix hp hk7 h6
  have hnew := seven_six_zero_actual_trailing_join Q hkeep.1.1.2
    hkeep.1.1.1.1.1.2 hkeep.1.2
  exact ⟨hkeep,hnew.2.2.2⟩

theorem returning_phase12_two_second9_seven_six_zero_trailing_join
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q) ∧
      SevenSixZeroTerminalTrace Q) ∧ SevenSixZeroTrailingJoinTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_six_zero_terminal
    Q h P hrow12 h9 hk7 h6
  have hnew := seven_six_zero_actual_trailing_join Q hkeep.1.1.2
    hkeep.1.1.1.1.1.2 hkeep.1.2
  exact ⟨hkeep,hnew.2.2.2⟩

#print axioms six_zero_complete_trailing_join
#print axioms seven_six_zero_actual_trailing_join
#print axioms returning_phase43_seven_six_zero_trailing_join
#print axioms returning_phase12_two_second9_seven_six_zero_trailing_join

end PhaseFortyThreeSevenSixZeroTrailingJoin
end UniformCapLeftTailDynamics
