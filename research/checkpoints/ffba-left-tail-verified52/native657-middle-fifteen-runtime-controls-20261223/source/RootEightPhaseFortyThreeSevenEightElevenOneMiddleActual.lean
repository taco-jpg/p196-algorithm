import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddlePreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPreimages

/-! Same-Q physical adapters for the actual phase49 fourth11/14/15 rows.
The complete old producers, terminal14/4/16/10 maps and actual suffix
carries remain attached. This source is uncompiled. -/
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
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages

namespace PhaseFortyThreeSevenEightElevenOneMiddleActual

def MiddleTargets (Q : Nat → List Nat) : Prop :=
  (Q 49).tail.tail.tail.headD 0=11 ∨
    (Q 49).tail.tail.tail.headD 0=14 ∨
    (Q 49).tail.tail.tail.headD 0=15

/-- The o10 row survives only at target11. Every original scalar field
of the o13/o17 rows remains attached. -/
def MiddlePhase46SourceRows (t o u a k r d : Nat) : Prop :=
  (t=11 ∧ o=10 ∧ u=1 ∧ a=1 ∧ k=3 ∧ r=1 ∧ d=8) ∨
  (o=13 ∧ u=0 ∧ a=6 ∧ k=8 ∧ r=0 ∧ d=17) ∨
  (o=17 ∧ u=1 ∧ a=15 ∧ k=8 ∧ r=0 ∧ d=17)

abbrev MiddlePhase46ActualRows (Q : Nat → List Nat) : Prop :=
  MiddlePhase46SourceRows ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1) ((Q 48).tail.tail.headD 0)

abbrev ElevenOneMiddleActualTrace (Q : Nat → List Nat) : Prop :=
  ElevenOneThirteenJoinedTrace Q ∧
    (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
    MiddleTargets Q ∧ MiddlePhase46ActualRows Q ∧
    (Q 45).tail.tail.tail.headD 0≠15 ∧
    (((Q 49).tail.tail.tail.headD 0=14 ∨ (Q 49).tail.tail.tail.headD 0=15) →
      (Q 45).tail.tail.tail.headD 0≠10)

/-- Both complete maps identify the same L. The reused phase46 bounds
include B=[]; L is proved nonempty through its alignment with actual U. -/
theorem phase46_middle_eight_impossible
    (A K D U T : List Nat) (t : Nat)
    (hA : bounded A) (hK : bounded K) (hU : bounded U)
    (hAne : A≠[]) (hKne : K≠[]) (hUne : U≠[])
    (hAhead : A.headD 0=10 ∨ (A.headD 0=1 ∧ (t=14 ∨ t=15)))
    (hKhead : K.headD 0=3) (hKr : exitCarry K.tail.reverse 1=1)
    (hDword : D=aligned K 1 1) (hDshape : D=8::U)
    (h46 : 11::K=sevenPhase46Residual (11::A) 1 0)
    (h48 : eightElevenPhase48Tail 8 U=(t::T)++[4])
    (ht : t=11 ∨ t=14 ∨ t=15) : False := by
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk : k=3 := by simpa only [hKcons,List.headD_cons] using hKhead
  have hKshape : K=3::L := by simpa only [hk] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 3 hx
  have hLr : exitCarry L.reverse 1=1 := by
    simpa only [hKshape,List.tail_cons] using hKr
  have hUword : U=aligned L 0 1 := by
    have hh : D=aligned (3::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 3 L 1 1)
    have hDfull : D=8::aligned L 0 1 := by
      simpa only [hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hDshape.symm.trans hDfull)).2
  have hLne : L≠[] := by
    intro hn
    apply hUne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hUword
  have hLower := middle_eight_source_bounds L U T t hL hU hLne hUne
    hUword hLr h48 ht
  have hKmap : K=elevenPhase46Tail A := by
    exact (List.cons.inj (h46.trans (phase46_eleven_complete_factor A hA))).2
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAcons]
    exact List.mem_cons_of_mem a hx
  rcases hAhead with hTen | ⟨hOne,hHigh⟩
  · have ha : a=10 := by simpa only [hAcons,List.headD_cons] using hTen
    have hAshape : A=10::B := by simpa only [ha] using hAcons
    have hh : 3::L=elevenPhase46Tail (10::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_ten_complete_factor B hB] at hh
    have hUpper := ten_phase46_tail_head_upper B L hB (List.cons.inj hh).2
    exact (by decide : ¬((11:Nat)≤10)) (Nat.le_trans hLower.1 hUpper)
  · have ha : a=1 := by simpa only [hAcons,List.headD_cons] using hOne
    have hAshape : A=1::B := by simpa only [ha] using hAcons
    have hh : 3::L=elevenPhase46Tail (1::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_one_complete_factor B hB] at hh
    have hUpper := one_phase46_tail_head_upper B L hB (List.cons.inj hh).2
    exact (by decide : ¬((13:Nat)≤11)) (Nat.le_trans (hLower.2 hHigh) hUpper)

theorem middle_phase46_rows_restrictions
    (t o u a k r d : Nat) (hRows : MiddlePhase46SourceRows t o u a k r d) :
    o≠15 ∧ ((t=14 ∨ t=15) → o≠10) := by
  rcases hRows with h10 | h13 | h17
  · simp only [h10.1,h10.2.1] <;> decide
  · exact ⟨fun h15 => (by decide : (13:Nat)≠15) (h13.1.symm.trans h15),
      fun _ h10 => (by decide : (13:Nat)≠10) (h13.1.symm.trans h10)⟩
  · exact ⟨fun h15 => (by decide : (17:Nat)≠15) (h17.1.symm.trans h15),
      fun _ h10 => (by decide : (17:Nat)≠10) (h17.1.symm.trans h10)⟩

/-- Both complete old producers stay attached. The row eliminations
consume identical K.tail, aligned U and the actual phase49 target. -/
theorem eleven_one_middle_actual_sources
    (Q : Nat → List Nat) (hJoin : ElevenOneThirteenJoinedTrace Q)
    (hMiddle : MiddleTargets Q) : ElevenOneMiddleActualTrace Q := by
  have hEarlier : ElevenOneEarlierSources Q := hJoin.2.1
  have hFour := eleven_one_phase46_actual_rows Q hEarlier
  have hOne : SevenEightElevenOneFollowingTrace Q := hEarlier.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  obtain ⟨t,b,T,E,B50,D50,A50,G,V,h49one,h50,h51,h52,h53,hTshape,_⟩ := hOne
  have ht : t=11 ∨ t=14 ∨ t=15 := by
    simpa only [MiddleTargets,h49one,hTshape,List.tail_cons,List.headD_cons] using hMiddle
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR,hOne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  obtain ⟨d,U,h48new,hU,hUne,hULen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::U := by
    have hh : 14::3::D=14::3::d::U := by simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have h48actual : eightElevenPhase48Tail d U=(t::E)++[4] := by
    simpa only [h49one,hTshape,List.tail_cons] using hCut48
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hAactual : (Q 46).tail.tail.headD 0=A.headD 0 := by
    obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
    simp only [h46,hAshape,List.cons_append,List.tail_cons,List.headD_cons]
  have hRawRows : ElevenPhase46SourceRows (O.headD 0)
      (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
      (exitCarry K.tail.reverse 1) (D.headD 0) := by
    have hh := hFour.2
    unfold ElevenPhase46ActualRows at hh
    simpa only [h45,h47,h48,List.tail_cons,hAactual] using hh
  have hReject
      (hAhead : A.headD 0=10 ∨ (A.headD 0=1 ∧ (t=14 ∨ t=15)))
      (hK3 : K.headD 0=3) (hLr : exitCarry K.tail.reverse 1=1)
      (hD8 : D.headD 0=8) : False := by
    have hd8 : d=8 := by simpa only [hDshape,List.headD_cons] using hD8
    have hDfull : D=8::U := by simpa only [hd8] using hDshape
    have h48eight : eightElevenPhase48Tail 8 U=(t::E)++[4] := by
      simpa only [hd8] using h48actual
    exact phase46_middle_eight_impossible A K D U E t hA hK hU
      hAne hKne hUne hAhead hK3 hLr hDword hDfull h46actual h48eight ht
  have hSurviving : MiddlePhase46SourceRows t (O.headD 0)
      (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
      (exitCarry K.tail.reverse 1) (D.headD 0) := by
    rcases hRawRows with h10 | h13 | h15 | h17
    · have ht11 : t=11 := by
        rcases ht with h11 | h14 | hTarget15
        · exact h11
        · exact False.elim (hReject (Or.inr ⟨h10.2.2.1,Or.inl h14⟩)
            h10.2.2.2.1 h10.2.2.2.2.1 h10.2.2.2.2.2)
        · exact False.elim (hReject (Or.inr ⟨h10.2.2.1,Or.inr hTarget15⟩)
            h10.2.2.2.1 h10.2.2.2.2.1 h10.2.2.2.2.2)
      exact Or.inl ⟨ht11,h10⟩
    · exact Or.inr (Or.inl h13)
    · exact False.elim (hReject (Or.inl h15.2.2.1)
        h15.2.2.2.1 h15.2.2.2.2.1 h15.2.2.2.2.2)
    · exact Or.inr (Or.inr h17)
  have hActual : MiddlePhase46ActualRows Q := by
    unfold MiddlePhase46ActualRows
    simpa only [h49one,hTshape,h45,h47,h48,List.tail_cons,List.headD_cons,hAactual] using hSurviving
  have hFacts := middle_phase46_rows_restrictions ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.headD 0) (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1) ((Q 48).tail.tail.headD 0) hActual
  exact ⟨hJoin,hFour,hMiddle,hActual,hFacts⟩


theorem returning_phase43_seven_eight_eleven_one_middle_actual
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_thirteen Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hMiddle
  exact eleven_one_middle_actual_sources Q (hKeep.2 h11 hone) hMiddle

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_actual
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_thirteen Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hMiddle
  exact eleven_one_middle_actual_sources Q (hKeep.2 h11 hone) hMiddle

end PhaseFortyThreeSevenEightElevenOneMiddleActual
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleActual.phase46_middle_eight_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleActual.middle_phase46_rows_restrictions
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleActual.eleven_one_middle_actual_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleActual.returning_phase43_seven_eight_eleven_one_middle_actual
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleActual.returning_phase12_two_second9_seven_eight_eleven_one_middle_actual
