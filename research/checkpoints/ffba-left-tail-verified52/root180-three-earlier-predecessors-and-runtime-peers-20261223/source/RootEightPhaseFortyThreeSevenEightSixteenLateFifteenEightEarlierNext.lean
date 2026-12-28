import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateFifteenEightForced

/-! Three correlated actual predecessors of the surviving fifteen/eight branch.
The complete phase40 terminal word and the same actual suffix are retained.
Native verification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources
open PhaseFortyThreeSevenEightSixteenLateEarlierHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightForced

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext

def EarlierNextRows (b r d : Nat) : Prop :=
  (b=9 ∧ r=1 ∧ d=9) ∨
  (b=10 ∧ r=0 ∧ d=0) ∨
  (b=14 ∧ r=1 ∧ d=9)

private theorem aligned_next_scalar (b r d : Nat)
    (hb : b≤18) (hr : r≤1) (hport : (b+r)/10=1)
    (hd : d=b%10+(b+r)%10) (hdset : d=0 ∨ d=9) :
    EarlierNextRows b r d := by
  have hrset : r=0 ∨ r=1 := by omega
  rcases hrset with rfl | rfl <;> rcases hdset with hd0 | hd9
  all_goals simp only [EarlierNextRows]
  all_goals omega

/-- The next phase40 output bound selects three SAME-word aligned predecessors. -/
theorem phase40_fifteen_eight_next_sources
    (B W : List Nat)
    (hB : bounded B)
    (hD : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 0 1))
    (hBr : exitCarry B.reverse 1=1)
    (hW11 : W.headD 0=11)
    (hNext : W.tail.headD 0=8 ∨ W.tail.headD 0=9)
    (h40 : elevenFollowingPhase40 8
      (11::18::N152CarrySeparation.NeutralRunInverse.aligned B 0 1)=(10::W)++[10]) :
    EarlierNextRows (B.headD 0) (exitCarry B.tail.reverse 1)
      ((N152CarrySeparation.NeutralRunInverse.aligned B 0 1).headD 0) := by
  have hWne : W≠[] := by
    intro hnil
    simp [hnil] at hW11
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hw11 : w=11 := by
    simpa only [hWshape,List.headD_cons] using hW11
  have hTne : T≠[] := by
    intro hnil
    have hh := hNext
    simp [hWshape,hnil] at hh
  obtain ⟨x,X,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have hWword : W=11::x::X := by
    simpa only [hw11,hTshape] using hWshape
  have hxset : x=8 ∨ x=9 := by
    simpa only [hWword,List.tail_cons,List.headD_cons] using hNext
  have hx9 : x≤9 := by omega
  have hBne : B≠[] := by
    intro hnil
    have hh := congrArg (fun U : List Nat => U.tail.tail.headD 0) h40
    have hx14 : x=14 := by
      simpa only [hnil,hWword,N152CarrySeparation.NeutralRunInverse.aligned,
        elevenFollowingPhase40,digits,exitCarry,List.reverse_cons,
        List.reverse_nil,List.cons_append,List.nil_append,List.append_nil,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.tail_cons,List.headD_cons,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh.symm
    omega
  obtain ⟨b,C,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hC : bounded C := fun y hy =>
    hB y (by rw [hBshape]; exact List.mem_cons_of_mem b hy)
  have hr : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun y hy => hC y (List.mem_reverse.mp hy))
  have hport : (b+exitCarry C.reverse 1)/10=1 := by
    simpa only [hBshape,List.reverse_cons,exit_append,exitCarry] using hBr
  let d := b%10+(b+exitCarry C.reverse 1)%10
  let E := N152CarrySeparation.NeutralRunInverse.aligned C (b/10) 1
  have hDshape : N152CarrySeparation.NeutralRunInverse.aligned B 0 1=d::E := by
    simpa only [hBshape,aligned_cons,Nat.add_zero,d,E]
  have hd18 : d≤18 := hD d (by rw [hDshape]; exact List.mem_cons_self)
  have hE : bounded E := fun y hy =>
    hD y (by rw [hDshape]; exact List.mem_cons_of_mem d hy)
  have hq : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun y hy => hE y (List.mem_reverse.mp hy))
  have hx : x=(d+1)%10+(18+(d+exitCarry E.reverse 1)/10)%10 := by
    have hh := congrArg (fun U : List Nat => U.tail.tail.headD 0) h40
    simpa only [hDshape,hWword,elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,exit_append,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.append_nil,
      List.cons_append,List.singleton_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using hh.symm
  have hdset : d=0 ∨ d=9 := by omega
  have hrow := aligned_next_scalar b (exitCarry C.reverse 1) d
    hb hr hport rfl hdset
  simpa only [hBshape,aligned_cons,Nat.add_zero,List.headD_cons,List.tail_cons,d] using hrow

abbrev SixteenFifteenEightEarlierNextFacts (Q : Nat → List Nat) : Prop :=
  EarlierNextRows
    ((Q 39).tail.tail.tail.tail.tail.tail.headD 0)
    (exitCarry (Q 39).tail.tail.tail.tail.tail.tail.tail.reverse 1)
    ((Q 40).tail.tail.tail.tail.tail.tail.headD 0)

/-- Keep the whole trace and select the actual seventh Q39/Q40 coefficients. -/
theorem sixteen_late_fifteen_eight_earlier_next
    (Q : Nat → List Nat) (hTrace : SixteenElevenLateEarlierTrace Q)
    (h15 : (Q 39).tail.tail.tail.tail.headD 0=15)
    (h8 : (Q 39).tail.tail.tail.tail.tail.headD 0=8) :
    SixteenElevenLateEarlierTrace Q ∧ SixteenFifteenEightActualHeads Q ∧
      SixteenFifteenEightSecondFacts Q ∧ SixteenFifteenEightEarlierNextFacts Q := by
  have hKeep := hTrace
  have hStrong := sixteen_late_fifteen_eight_second_sources Q hTrace h15 h8
  have hHeads : SixteenFifteenEightActualHeads Q := hStrong.2.1
  have hSecond : SixteenFifteenEightSecondFacts Q := hStrong.2.2
  have hBase : SixteenElevenTenFifteenTrace Q := hTrace.1.1
  obtain ⟨u,f,A,G,W,Z,R,h39,h40,h41,h42,h43,hAid,hGid,hWid,hZid,hRid,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hWr,hUf,h40cut,h42cut⟩ := hBase.2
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
  obtain ⟨a,B,hAshape0⟩ := List.exists_cons_of_ne_nil hAne
  have ha8 : a=8 := by
    simpa only [hAshape0,List.headD_cons] using hA8
  have hAshape : A=8::B := by
    simpa only [ha8] using hAshape0
  have hB : bounded B := fun y hy =>
    hA y (by rw [hAshape]; exact List.mem_cons_of_mem 8 hy)
  have hBr : exitCarry B.reverse 1=1 := by
    simpa only [h39,hAshape,List.tail_cons] using hHeads.1
  have hGshape : G=18::N152CarrySeparation.NeutralRunInverse.aligned B 0 1 := by
    simpa only [hAshape,aligned_cons,hBr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hGword
  have hD : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 0 1) :=
    fun y hy => hG y (by rw [hGshape]; exact List.mem_cons_of_mem 18 hy)
  have hW11 : W.headD 0=11 := by
    simpa only [h41,List.tail_cons,List.headD_cons] using hHeads.2.2.1
  have hNext : W.tail.headD 0=8 ∨ W.tail.headD 0=9 := by
    simpa only [h41,List.tail_cons,List.headD_cons] using hSecond.1
  have h40actual : elevenFollowingPhase40 8
      (11::18::N152CarrySeparation.NeutralRunInverse.aligned B 0 1)=(10::W)++[10] := by
    simpa only [hf11,hGshape] using h40cut
  have hrow := phase40_fifteen_eight_next_sources B W hB hD hBr hW11 hNext h40actual
  refine ⟨hKeep,hHeads,hSecond,?_⟩
  simpa only [SixteenFifteenEightEarlierNextFacts,h39,h40,hAshape,hGshape,hf11,
    List.tail_cons,List.headD_cons] using hrow

end PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext.phase40_fifteen_eight_next_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext.sixteen_late_fifteen_eight_earlier_next
