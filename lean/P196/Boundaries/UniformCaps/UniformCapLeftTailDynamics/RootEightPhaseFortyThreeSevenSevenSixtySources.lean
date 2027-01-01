import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSameJ
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
import Lean.PrivateName

/-! The K7 head7 continuation retains the additional phase53 second5,
following0 case. The existing generic four-row theorem is used only
when its actual following premise is established. All physical parents
and the complete phase54--60 trace are preserved. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeThreeSameJ PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenSameJ
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_seven_seven_phase54_high_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeSixtySources.phase54_high_source_head))

namespace PhaseFortyThreeSevenSevenSixtySources

/-- The additional actual case has true reverse inlet1 in V and true
forward inlet1 in the aligned phase56 tail. Both phase54 maps remain. -/
abbrev FiftyThreeFiveZeroTrace (Q : Nat → List Nat) : Prop :=
  ∃ T V B : List Nat,
    Q 53=9::5::T ∧ Q 54=(10::V)++[2] ∧ Q 55=10::B ∧
    Q 56=1::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 ∧
    bounded T ∧ T≠[] ∧ bounded V ∧ V≠[] ∧ bounded B ∧ B≠[] ∧
    exitCarry T 0=1 ∧ exitCarry T.reverse 1=0 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned T 0 1 ∧
    V.length=T.length ∧ exitCarry B 1=0 ∧ exitCarry B.reverse 0=0 ∧
    phase54Prefix ((10::V)++[2])=(10::B)++[4] ∧
    phase54Prefix (10::V)=10::B ∧ B.length=V.length+1

abbrev SevenSevenSixtyAlternative (Q : Nat → List Nat) : Prop :=
  FiftyThreeFiveZeroTrace Q ∨ ThreeSixtySourceTrace Q

/-- This is a projection of generic actual-word data, not a physical K3
theorem. The original complete K7 predicate remains with its caller. -/
theorem seven_seven_generic_same_j
    (Q : Nat → List Nat) (hSame : SevenSevenSameJTrace Q) :
    ThreeSameJTrace Q ∧ bounded (Q 53).tail := by
  obtain ⟨z,R,X,J,Y,S,h49,h50,h51,h52,h53,
    hR,hRne,hX,hJ,hJne,hY,hYne,hS,hSne,hz4,hJf,hJr,hSr,hzr,
    hXword,hYword,hfull50,hfull52,hmap50,hmap52,hrows52,hrows50,hS9⟩ := hSame
  refine ⟨?_,?_⟩
  · exact ⟨z,R,X,J,Y,S,h49,h50,h51,h52,h53,
      hR,hRne,hX,hJ,hJne,hY,hYne,hS,hSne,hJf,hJr,hSr,hzr,
      hXword,hYword,hmap50,hmap52,hrows52,hrows50,hS9⟩
  · simpa only [h53,List.tail_cons] using hS

/-- The missing head5/following0 case is retained explicitly. The actual
phase56 head restriction forces B.reverse0=0 and Q56.head1. -/
theorem phase53_five_zero_sources
    (Q : Nat → List Nat)
    (h54 : FiftyFourFiftyFiveTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (h5 : (Q 53).tail.headD 0=5)
    (h0 : exitCarry (Q 53).tail.tail.reverse 1=0) :
    FiftyThreeFiveZeroTrace Q := by
  obtain ⟨hEdges,h54bounded,h55bounded,h56bounded,hmap54,h54f,h55f,
    h55r,h56aligned,T0,V0,h53T,hT0,hT0ne,hT0r,hT0f,hV0word,
    hV0,hV0ne,hV0len,h54V0,hV0map⟩ := h54
  have hT0head : T0.headD 0=5 := by
    simpa only [h53T,List.tail_cons] using h5
  obtain ⟨s,T,hT0shape⟩ := List.exists_cons_of_ne_nil hT0ne
  have hs : s=5 := by
    simpa only [hT0shape,List.headD_cons] using hT0head
  have hT0word : T0=5::T := by
    simpa only [hs] using hT0shape
  have h53word : Q 53=9::5::T := by
    simpa only [hT0word] using h53T
  have hT : bounded T := by
    intro x hx
    apply hT0 x
    rw [hT0word]
    exact List.mem_cons_of_mem 5 hx
  have hTr : exitCarry T.reverse 1=0 := by
    simpa only [h53word,List.tail_cons] using h0
  have hTf : exitCarry T 0=1 := by
    simpa only [hT0word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hT0f
  have hTne : T≠[] := by
    intro hn
    have hh : (0:Nat)=1 := by
      simpa only [hn,exitCarry] using hTf
    exact Nat.zero_ne_one hh
  let V := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
  have hV0shape : V0=10::V := by
    have hh : V0=N152CarrySeparation.NeutralRunInverse.aligned (5::T) 0 1 := by
      simpa only [hT0word] using hV0word
    have hstep := hh.trans (aligned_cons 5 T 0 1)
    simpa only [V,hTr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hstep
  have hV : bounded V := by
    intro x hx
    apply hV0 x
    rw [hV0shape]
    exact List.mem_cons_of_mem 10 hx
  have hVT : V.length=T.length := by
    have hh := hV0len
    simp only [hV0shape,hT0word,List.length_cons] at hh
    omega
  have hVne : V≠[] := by
    intro hn
    apply hTne
    apply List.length_eq_zero_iff.mp
    have hh := hVT
    simp only [hn,List.length_nil] at hh
    exact hh.symm
  have h54word : Q 54=(10::V)++[2] := by
    simpa only [hV0shape] using h54V0
  have hmapV : phase54Prefix (10::V)=Q 55 := by
    simpa only [hV0shape] using hV0map
  have h55head : (Q 55).headD 0=10 := by
    rw [←hmapV]
    exact ffba_seven_seven_phase54_high_head 10 V (by decide) (by decide) hV
  have h55ne : Q 55≠[] := by
    intro hn
    have hh := h55head
    simp only [hn,List.headD_nil] at hh
    omega
  obtain ⟨b,B,h55shape⟩ := List.exists_cons_of_ne_nil h55ne
  have hb : b=10 := by
    simpa only [h55shape,List.headD_cons] using h55head
  have h55word : Q 55=10::B := by
    simpa only [hb] using h55shape
  have hB : bounded B := by
    intro x hx
    apply h55bounded x
    rw [h55word]
    exact List.mem_cons_of_mem 10 hx
  have hBf : exitCarry B 1=0 := by
    simpa only [h55word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h55f
  have hBne : B≠[] := by
    intro hn
    have hh : (1:Nat)=0 := by
      simpa only [hn,exitCarry] using hBf
    exact (by decide : (1:Nat)≠0) hh
  have hmap : phase54Prefix (10::V)=10::B := hmapV.trans h55word
  have hfull54 : phase54Prefix ((10::V)++[2])=(10::B)++[4] := by
    simpa only [h54word,h55word] using hmap54
  have hBlen : B.length=V.length+1 := by
    have hh := congrArg List.length hmap
    simp only [phase54Prefix,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  let q := exitCarry B.reverse 0
  have hq : q≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hqm : (10+q)%10=q := by omega
  have h56base :
      Q 56=(1+q)::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 := by
    have hh :
        Q 56=N152CarrySeparation.NeutralRunInverse.aligned (10::B) 1 0 := by
      simpa only [h55word] using h56aligned
    have hstep := aligned_cons 10 B 1 0
    change N152CarrySeparation.NeutralRunInverse.aligned (10::B) 1 0=
      ((10+1)%10+(10+q)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned B ((10+1)/10) 0 at hstep
    simpa only [hqm,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh.trans hstep
  have hq0 : q=0 := by
    have hh := hHeads
    simp only [FiftySixSixtyHeadRows,FiftySixSixtyRows,h56base,List.headD_cons] at hh
    rcases hh with hh | hh | hh <;> omega
  have h56word :
      Q 56=1::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 := by
    simpa only [hq0,Nat.add_zero] using h56base
  have hBr : exitCarry B.reverse 0=0 := hq0
  exact ⟨T,V,B,h53word,h54word,h55word,h56word,hT,hTne,hV,hVne,hB,hBne,
    hTf,hTr,rfl,hVT,hBf,hBr,hfull54,hmap,hBlen⟩

/-- The four existing rows require a real following1 implication.
A finite case split on the actual head and actual carry preserves the
additional following0 case instead of importing that missing premise. -/
theorem seven_seven_sixty_alternatives
    (Q : Nat → List Nat)
    (hSame : SevenSevenSameJTrace Q)
    (h54 : FiftyFourFiftyFiveTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q) :
    SevenSevenSameJTrace Q ∧ FiftyFourFiftyFiveTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q := by
  have hgeneric := seven_seven_generic_same_j Q hSame
  have hkeepSame := hSame
  have hkeep54 := h54
  have hkeepHeads := hHeads
  have hresult : SevenSevenSixtyAlternative Q := by
    by_cases h5 : (Q 53).tail.headD 0=5
    · by_cases h1 : exitCarry (Q 53).tail.tail.reverse 1=1
      · have hFollowing : (Q 53).tail.headD 0=5 →
            exitCarry (Q 53).tail.tail.reverse 1=1 := by
          intro _
          exact h1
        exact Or.inr (three_same_j_sixty_sources Q hgeneric.1 hFollowing h54 hHeads)
      · have ht : exitCarry (Q 53).tail.tail.reverse 1≤1 :=
          exit_bound (Q 53).tail.tail.reverse 1 (by decide)
            (fun x hx => hgeneric.2 x
              (List.mem_of_mem_tail (List.mem_reverse.mp hx)))
        have h0 : exitCarry (Q 53).tail.tail.reverse 1=0 := by omega
        exact Or.inl (phase53_five_zero_sources Q h54 hHeads h5 h0)
    · have hFollowing : (Q 53).tail.headD 0=5 →
          exitCarry (Q 53).tail.tail.reverse 1=1 := by
        intro hh
        exact False.elim (h5 hh)
      exact Or.inr (three_same_j_sixty_sources Q hgeneric.1 hFollowing h54 hHeads)
  exact ⟨hkeepSame,hkeep54,hkeepHeads,hresult⟩

theorem returning_phase43_seven_seven_sixty_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q := by
  have hkeep := returning_phase43_seven_seven_same_j Q h hsix hp hk7
  have hfull := returning_phase56_sixty_head_rows Q h
  have h54 := hfull.2.2.2.1
  have h5660 := hfull.2.2.2.2.1
  have hHeads := hfull.2.2.2.2.2
  have hnew := seven_seven_sixty_alternatives Q hkeep.2 h54 hHeads
  exact ⟨hkeep,h54,h5660,hHeads,hnew.2.2.2⟩

theorem returning_phase12_two_second9_seven_seven_sixty_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q := by
  have hkeep := returning_phase12_two_second9_seven_seven_same_j Q h P hrow12 h9 hk7
  have hfull := returning_phase56_sixty_head_rows Q h
  have h54 := hfull.2.2.2.1
  have h5660 := hfull.2.2.2.2.1
  have hHeads := hfull.2.2.2.2.2
  have hnew := seven_seven_sixty_alternatives Q hkeep.2 h54 hHeads
  exact ⟨hkeep,h54,h5660,hHeads,hnew.2.2.2⟩

#print axioms seven_seven_generic_same_j
#print axioms phase53_five_zero_sources
#print axioms seven_seven_sixty_alternatives
#print axioms returning_phase43_seven_seven_sixty_sources
#print axioms returning_phase12_two_second9_seven_seven_sixty_sources
end PhaseFortyThreeSevenSevenSixtySources
end UniformCapLeftTailDynamics
