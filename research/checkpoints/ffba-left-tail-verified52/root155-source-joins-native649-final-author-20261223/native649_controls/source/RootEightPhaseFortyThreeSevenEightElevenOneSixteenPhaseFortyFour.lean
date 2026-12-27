import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenRemaining

/-! The complete earlier phase44 equation removes the actual t16
source row with Q45 fourth13 and fifth0. Both complete physical parents,
all terminal equations and the actual carry identities remain. -/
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
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen

open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ

namespace PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

private theorem thirteen_output_three_source (b r : Nat) (hr : r≤1)
    (hquot : (b+r)/10=0) (hhead : (b+1)%10+9=13) : b=3 := by
  have hb : b≤9 := by omega
  have hbnine : b≠9 := by
    intro hn
    have hh : (9:Nat)=13 := by
      simpa only [hn,Nat.reduceAdd,Nat.reduceMod] using hhead
    exact (by decide : (9:Nat)≠13) hh
  have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hhead
  omega

private theorem three_lower_scalar (a r t : Nat)
    (h : a%10+(3+r)=t) : 3≤t := by
  omega

def thirteenPhase44Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[8+exitCarry B 0])
    ((3+exitCarry B.reverse 0)::(digits B.reverse 0).reverse)

/-- The old nine-zero residual passes low0 to the actual suffix.
The reflected leading coefficient is retained, as is the terminal pad. -/
theorem phase44_three_complete_factor (B : List Nat) (hB : bounded B) :
    nineZeroFiftyTail (3::B)=13::thirteenPhase44Tail B := by
  have hr : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hm : (3+exitCarry B.reverse 0)%10=3+exitCarry B.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  unfold nineZeroFiftyTail thirteenPhase44Tail
  rw [ffba_seven_eight_reverse_digits_cons 3 B 0,hm]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

/-- Empty B contributes11. A nonempty B contributes a decimal digit
plus the actual reflected coefficient3+r. No nonempty premise is added. -/
theorem phase44_thirteen_tail_head_lower
    (B V : List Nat) (t : Nat)
    (hmap : thirteenPhase44Tail B=(t::V)++[16]) : 3≤t := by
  have hh := congrArg (fun X : List Nat => X.headD 0) hmap
  cases B with
  | nil =>
    have ht : (11:Nat)=t := by
      simpa only [thirteenPhase44Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] using hh
    simpa only [←ht] using (by decide : (3:Nat)≤11)
  | cons b C =>
    have ht : b%10+(3+exitCarry (b::C).reverse 0)=t := by
      simpa only [thirteenPhase44Tail,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
    exact three_lower_scalar b (exitCarry (b::C).reverse 0) t ht

/-- The full same-M terminal16 equation determines9::3::B and the
entire following residual, rather than only its first two coefficients. -/
theorem phase44_five_thirteen_sources
    (M V : List Nat) (t : Nat) (hM : bounded M)
    (hM9 : M.headD 0=9) (hMr : exitCarry M.reverse 0=0)
    (hmap : sevenFollowingResidual M 1=(5::13::t::V)++[16]) :
    ∃ B : List Nat, M=9::3::B ∧ bounded B ∧
      thirteenPhase44Tail B=(t::V)++[16] ∧ 3≤t := by
  have hMne : M≠[] := by
    intro hn
    have hh : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hM9
    exact (by decide : (0:Nat)≠9) hh
  obtain ⟨m,A,hMcons⟩ := List.exists_cons_of_ne_nil hMne
  have hm : m=9 := by simpa only [hMcons,List.headD_cons] using hM9
  have hMshape : M=9::A := by simpa only [hm] using hMcons
  have hA : bounded A := by
    intro x hx
    apply hM x
    rw [hMshape]
    exact List.mem_cons_of_mem 9 hx
  have hquot : (9+exitCarry A.reverse 0)/10=0 := by
    simpa only [hMshape,List.reverse_cons,exit_append,exitCarry] using hMr
  have hAr : exitCarry A.reverse 0=0 :=
    (ffba_six_zero_reverse_nine_lower 9 (exitCarry A.reverse 0) 0
      hquot (by decide)).2
  have hfactor := ffba_six_phase50_nine_zero_factor A hAr
  have hmap9 : sevenFollowingResidual (9::A) 1=(5::13::t::V)++[16] := by
    simpa only [hMshape] using hmap
  have hcut : nineZeroFiftyTail A=(13::t::V)++[16] := by
    calc
      nineZeroFiftyTail A=(twoFiftyResidual (9::A)).tail := by
        simpa only [List.tail_cons] using (congrArg List.tail hfactor).symm
      _=(sevenFollowingResidual (9::A) 1).tail := rfl
      _=(13::t::V)++[16] := by
        simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hmap9
  have hAne : A≠[] := by
    intro hn
    have hh : (18:Nat)=13 := by
      simpa only [hn,nineZeroFiftyTail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.reduceAdd] using
          congrArg (fun X : List Nat => X.headD 0) hcut
    exact (by decide : (18:Nat)≠13) hh
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem a hx
  have hr : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hAquot : (a+exitCarry B.reverse 0)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry] using hAr
  have hhead : (a+1)%10+9=13 := by
    simpa only [hAshape,nineZeroFiftyTail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hcut
  have ha3 : a=3 := thirteen_output_three_source a (exitCarry B.reverse 0)
    hr hAquot hhead
  have hAthree : A=3::B := by simpa only [ha3] using hAshape
  have hcut3 : thirteenPhase44Tail B=(t::V)++[16] := by
    have hh : nineZeroFiftyTail (3::B)=(13::t::V)++[16] := by
      simpa only [hAthree] using hcut
    rw [phase44_three_complete_factor B hB] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  exact ⟨B,by simpa only [hAthree] using hMshape,hB,hcut3,
    phase44_thirteen_tail_head_lower B V t hcut3⟩

def SixteenPhase45Phase44Rows (o t c b a : Nat) : Prop :=
  (o=13 ∧ t=5 ∧ c=0 ∧ b=11 ∧ a=6) ∨
  (o=17 ∧ t=10 ∧ c=1 ∧ b=2 ∧ a=15) ∨
  (o=17 ∧ t=15 ∧ c=0 ∧ b=11 ∧ a=15)

private theorem sixteen_rows_after_phase44 (o t c b a : Nat)
    (hRows : SixteenPhase45DeepRows o t c b a)
    (hLower : o=13 → 3≤t) : SixteenPhase45Phase44Rows o t c b a := by
  rcases hRows with hzero | hfive | hten | hfifteen
  · have hh := hLower hzero.1
    have hbad : (3:Nat)≤0 := by simpa only [hzero.2.1] using hh
    exact False.elim ((by decide : ¬((3:Nat)≤0)) hbad)
  · exact Or.inl hfive
  · exact Or.inr (Or.inl hten)
  · exact Or.inr (Or.inr hfifteen)

abbrev SixteenPhase44ActualRows (Q : Nat → List Nat) : Prop :=
  SixteenPhase45Phase44Rows ((Q 45).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.tail.headD 0) ((Q 46).tail.tail.headD 0)

abbrev SixteenPhase44Trace (Q : Nat → List Nat) : Prop :=
  SixteenPhase44ActualRows Q ∧
    ((Q 45).tail.tail.tail.headD 0=13 →
      ∃ M B V : List Nat,
        Q 44=12::15::M ∧ Q 45=8::9::5::13::5::V ∧
        bounded M ∧ bounded B ∧ M=9::3::B ∧
        sevenFollowingResidual M 1=(5::13::5::V)++[16] ∧
        thirteenPhase44Tail B=(5::V)++[16])

/-- The old full t16 and earlier producers are returned literally.
The impossible zero row and the retained phase44 factor use the SAME Q45. -/
theorem sixteen_phase44_remaining_sources
    (Q : Nat → List Nat) (hKeep : ElevenOneSixteenRemainingJoinedTrace Q)
    (hEarlier : SevenSevenEarlierTrace Q) :
    ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
      SixteenPhase44Trace Q := by
  have hEarlierKeep := hEarlier
  have hEarlierSources : ElevenOneEarlierSources Q := hKeep.1.2.1.1
  have hEight : SevenEightOpeningFacts Q := hEarlierSources.2.2.1
  obtain ⟨o,t,a,b,V,C,J,E,S,h45new,h46new,h47new,h48new,h49new,
    hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,hDeep,hRest⟩ := hKeep.2
  obtain ⟨L,M,W,N,Z,Y,H,h43,h44word,h45,h46word,h47,h48word,h49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMdef,hNdef,hYdef,
    hMap44,hMap46,hMap48,hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  have hWword : W=5::o::t::V :=
    (List.cons.inj (List.cons.inj (h45.symm.trans h45new)).2).2
  have hM9 : M.headD 0=9 := by
    simpa only [h44word,List.tail_cons] using hEight.2.2.1
  have hMr : exitCarry M.reverse 0=0 := by
    simpa only [h44word,List.tail_cons] using hEight.2.2.2.1
  have hfull : sevenFollowingResidual M 1=(5::o::t::V)++[16] := by
    simpa only [hWword] using hMap44
  have hLower : o=13 → 3≤t := by
    intro ho
    have hh : sevenFollowingResidual M 1=(5::13::t::V)++[16] := by
      simpa only [ho] using hfull
    obtain ⟨B,hMshape,hB,hcut,hbound⟩ :=
      phase44_five_thirteen_sources M V t hM hM9 hMr hh
    exact hbound
  have hRows : SixteenPhase45Phase44Rows o t (exitCarry V.reverse 1) b a :=
    sixteen_rows_after_phase44 o t (exitCarry V.reverse 1) b a hDeep hLower
  have hRowsActual : SixteenPhase44ActualRows Q := by
    simpa only [SixteenPhase44ActualRows,h45new,h46new,List.cons_append,
      List.tail_cons,List.headD_cons] using hRows
  have hFactor : (Q 45).tail.tail.tail.headD 0=13 →
      ∃ M B V : List Nat,
        Q 44=12::15::M ∧ Q 45=8::9::5::13::5::V ∧
        bounded M ∧ bounded B ∧ M=9::3::B ∧
        sevenFollowingResidual M 1=(5::13::5::V)++[16] ∧
        thirteenPhase44Tail B=(5::V)++[16] := by
    intro h13
    have ho : o=13 := by
      simpa only [h45new,List.tail_cons,List.headD_cons] using h13
    have ht5 : t=5 := by
      rcases hRows with hfive | hten | hfifteen
      · exact hfive.2.1
      · exact False.elim ((by decide : (17:Nat)≠13) (hten.1.symm.trans ho))
      · exact False.elim ((by decide : (17:Nat)≠13) (hfifteen.1.symm.trans ho))
    have hh : sevenFollowingResidual M 1=(5::13::5::V)++[16] := by
      simpa only [ho,ht5] using hfull
    obtain ⟨B,hMshape,hB,hcut,hbound⟩ :=
      phase44_five_thirteen_sources M V 5 hM hM9 hMr hh
    exact ⟨M,B,V,h44word,by simpa only [ho,ht5] using h45new,
      hM,hB,hMshape,hh,hcut⟩
  exact ⟨hKeep,hEarlierKeep,hRowsActual,hFactor⟩

theorem returning_phase43_seven_eight_eleven_one_sixteen_phase44
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (((((
    (
    (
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
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_sixteen_remaining Q h hsix hp hk7 h8
  have hOpen := returning_phase43_seven_eight_opening_five Q h hsix hp hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hOpen.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht16
  exact sixteen_phase44_remaining_sources Q (hKeep.2 h11 hc1 ht16) hEarlier

theorem returning_phase12_two_second9_seven_eight_eleven_one_sixteen_phase44
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (((((
    (
    (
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
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_sixteen_remaining Q h P hrow12 h9 hk7 h8
  have hOpen := returning_phase12_two_second9_seven_eight_opening_five Q h P hrow12 h9 hk7 h8
  have hEarlier : SevenSevenEarlierTrace Q := hOpen.1.1.1.1.2
  refine ⟨hKeep,?_⟩
  intro h11 hc1 ht16
  exact sixteen_phase44_remaining_sources Q (hKeep.2 h11 hc1 ht16) hEarlier

#print axioms phase44_three_complete_factor
#print axioms phase44_thirteen_tail_head_lower
#print axioms phase44_five_thirteen_sources
#print axioms sixteen_phase44_remaining_sources
#print axioms returning_phase43_seven_eight_eleven_one_sixteen_phase44
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_sixteen_phase44
end PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
end UniformCapLeftTailDynamics
