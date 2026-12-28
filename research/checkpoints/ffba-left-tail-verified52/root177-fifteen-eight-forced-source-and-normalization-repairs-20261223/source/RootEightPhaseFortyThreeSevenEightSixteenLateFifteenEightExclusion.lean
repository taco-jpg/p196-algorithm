import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateEarlierHeads

/-! Same-Q fifteen/eight reverse-zero arm exclusion.
Reuses the accepted phase38 lower bound and the full late-earlier trace.
Source draft; independent review and native verification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenSevenNoEight PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion

open PhaseFortyThreeSevenEightElevenOneSixteenSeventeenExclusion


open PhaseFortyThreeSevenEightSeventeenExclusion
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion


open PhaseFortyThreeSevenEightSixteenElevenThirteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion

open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources

open PhaseFortyThreeSevenEightSixteenLateOpeningSources

open PhaseFortyThreeSevenEightSixteenLateEarlierHeads

namespace PhaseFortyThreeSevenEightSixteenLateFifteenEightExclusion

/-- The zero reverse-port arm at the actual fifteen/eight prefix is impossible. -/
theorem fifteen_eight_reverse_zero_impossible
    (B G W : List Nat)
    (hB : bounded B) (hG : bounded G) (hWne : W≠[])
    (hBr : exitCarry B.reverse 1=0) (hB8 : 8≤B.headD 0)
    (hGword : G=aligned (8::B) 1 1)
    (h40 : elevenFollowingPhase40 8 (11::G)=(10::W)++[10])
    (hWtail : exitCarry W.tail.reverse 1=0) : False := by
  have hBne : B≠[] := by
    intro hnil
    have hh := hBr
    simp [hnil,exitCarry] at hh
  obtain ⟨b,C,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb8 : 8≤b := by simpa only [hBshape,List.headD_cons] using hB8
  have hC : bounded C := fun x hx =>
    hB x (by rw [hBshape]; exact List.mem_cons_of_mem b hx)
  have hr : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hbr : (b+exitCarry C.reverse 1)/10=0 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry] using hBr
  have hb10 : b<10 := by omega
  have hbr10 : b+exitCarry C.reverse 1<10 := by omega
  let c := b%10+(b+exitCarry C.reverse 1)%10
  let D := aligned C (b/10) 1
  have hc : c=b+(b+exitCarry C.reverse 1) := by
    dsimp only [c]
    rw [Nat.mod_eq_of_lt hb10,Nat.mod_eq_of_lt hbr10]
  have hc16 : 16≤c := by omega
  have hc18 : c≤18 := by omega
  have hGfirst : G=17::aligned B 0 1 := by
    simpa only [aligned_cons,hBr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hGword
  have hGshape : G=17::c::D := by
    simpa only [hBshape,aligned_cons,Nat.add_zero,c,D] using hGfirst
  have hD : bounded D := fun x hx =>
    hG x (by rw [hGshape]; exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem c hx))
  have hd : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hq1 : (c+exitCarry D.reverse 1)/10=1 := by omega
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hTr : exitCarry T.reverse 1=0 := by
    simpa only [hWshape,List.tail_cons] using hWtail
  have hTne : T≠[] := by
    intro hnil
    have hh := hTr
    simp [hnil,exitCarry] at hh
  obtain ⟨x,X,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have hxr : (x+exitCarry X.reverse 1)/10=0 := by
    simpa only [hTshape,List.reverse_cons,exit_append,exitCarry] using hTr
  have hx9 : x≤9 := by omega
  have hx : x=(c+1)%10+(17+(c+exitCarry D.reverse 1)/10)%10 := by
    have hh := congrArg (fun U : List Nat => U.tail.tail.headD 0) h40
    simpa only [hGshape,hWshape,hTshape,elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,exit_append,digits_append,List.reverse_append,List.reverse_nil,
      List.nil_append,List.append_nil,List.cons_append,List.singleton_append,
      List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hh.symm
  have hcmod : 7≤(c+1)%10 := by omega
  simp only [hq1,Nat.reduceAdd,Nat.reduceMod] at hx
  omega

/-- Accepted phase38 prefix lower bounds exclude a specific actual carry arm;
the complete prior same-Q trace remains in the conclusion. -/
theorem sixteen_late_fifteen_eight_reverse_one
    (Q : Nat → List Nat) (hTrace : SixteenElevenLateEarlierTrace Q)
    (h15 : (Q 39).tail.tail.tail.tail.headD 0=15)
    (h8 : (Q 39).tail.tail.tail.tail.tail.headD 0=8) :
    SixteenElevenLateEarlierTrace Q ∧
      exitCarry (Q 39).tail.tail.tail.tail.tail.tail.reverse 1=1 := by
  have hKeep := hTrace
  have hBase : SixteenElevenTenFifteenTrace Q := hTrace.1.1
  have hOpening : SixteenElevenThirteenOpeningTrace Q := hBase.1
  have h37 : PhaseThirtySevenFortyTerminalTrace Q := hOpening.2.1
  obtain ⟨u,f,A,G,W,Z,R,h39,h40,h41,h42,h43,hAid,hGid,hWid,hZid,hRid,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hWr,hUf,h40cut,h42cut⟩ := hBase.2
  obtain ⟨f0,G0,W0,Z0,R0,E0,V0,h40New,h41New,h42New,h43New,h44New,h45New,
    hG0,hW0,hZ0,hR0,hE0,hV0,hR0ne,hV0ne,hW0r,hR0f,hR0r,hV0f,hV0r,
    hF0,hRaw,hForced⟩ := hTrace.2
  have hWjoin : W0=W := by
    have hh := congrArg (fun U : List Nat => U.tail.tail.tail.tail.tail)
      (h41New.symm.trans h41)
    simpa only [List.tail_cons] using hh
  subst W0
  have hWne : W≠[] := hRaw.2.2.2.2.2.2.1
  have hWtail : exitCarry W.tail.reverse 1=0 := hRaw.2.2.2.2.2.2.2.2.1
  have hu15 : u=15 := by
    simpa only [h39,List.tail_cons,List.headD_cons] using h15
  have hf11 : f=11 := by
    rcases hUf with h10 | h15row
    · have hu10 : u=10 := h10.1
      omega
    · exact h15row.2.2
  have hA8 : A.headD 0=8 := by
    simpa only [h39,List.tail_cons,List.headD_cons] using h8
  have hAne : A≠[] := by
    intro hnil
    simp [hnil] at hA8
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have ha8 : a=8 := by simpa only [hAshape,List.headD_cons] using hA8
  have hAword : A=8::B := by simpa only [ha8] using hAshape
  have hB : bounded B := fun x hx =>
    hA x (by rw [hAword]; exact List.mem_cons_of_mem 8 hx)
  have hb : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hBexit : exitCarry B.reverse 1=1 := by
    have hbit : exitCarry B.reverse 1=0 ∨ exitCarry B.reverse 1=1 := by omega
    rcases hbit with hzero | hone
    · have hBne : B≠[] := by
        intro hnil
        have hh := hzero
        simp [hnil,exitCarry] at hh
      obtain ⟨b,C,hBshape⟩ := List.exists_cons_of_ne_nil hBne
      have hword : Q 39=11::6::11::13::15::8::b::C := by
        simpa only [hu15,hAword,hBshape] using h39
      obtain ⟨T38,R38,L39,h37word,hT38,hT38ne,hT38f,hT38r,hR38word,hR38,
        h38word,hL39word,hL39,h39word,hRest37⟩ := h37
      have hmap : phase8Prefix R38 8=11::6::11::13::15::8::b::C :=
        hL39word.symm.trans (h39word.symm.trans hword)
      have hb8 : 8≤b := (phase38_prefix_fifteen_eight_lower R38 C b hR38 hmap).2
      have hB8 : 8≤B.headD 0 := by simpa only [hBshape,List.headD_cons] using hb8
      have hGactual : G=aligned (8::B) 1 1 := by
        simpa only [hAword] using hGword
      have h40actual : elevenFollowingPhase40 8 (11::G)=(10::W)++[10] := by
        simpa only [hf11] using h40cut
      exact False.elim (fifteen_eight_reverse_zero_impossible B G W hB hG hWne
        hzero hB8 hGactual h40actual hWtail)
    · exact hone
  refine ⟨hKeep,?_⟩
  simpa only [h39,hAword,List.tail_cons] using hBexit

abbrev SixteenLateFifteenEightFacts (Q : Nat → List Nat) : Prop :=
  (Q 39).tail.tail.tail.tail.headD 0=15 →
  (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
  exitCarry (Q 39).tail.tail.tail.tail.tail.tail.reverse 1=1

theorem sixteen_late_fifteen_eight_facts
    (Q : Nat → List Nat) (hTrace : SixteenElevenLateEarlierTrace Q) :
    SixteenElevenLateEarlierTrace Q ∧ SixteenLateFifteenEightFacts Q := by
  refine ⟨hTrace,?_⟩
  intro h15 h8
  exact (sixteen_late_fifteen_eight_reverse_one Q hTrace h15 h8).2

end PhaseFortyThreeSevenEightSixteenLateFifteenEightExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightExclusion.fifteen_eight_reverse_zero_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightExclusion.sixteen_late_fifteen_eight_reverse_one
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightExclusion.sixteen_late_fifteen_eight_facts
