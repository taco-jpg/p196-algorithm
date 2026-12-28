import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateFifteenEightExclusion

/-! The surviving actual fifteen/eight carry arm fixes the next head rows.
All suffixes are selected from the same complete trace. Native verification pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources
open PhaseFortyThreeSevenEightSixteenLateOpeningSources
open PhaseFortyThreeSevenEightSixteenLateEarlierHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightExclusion

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads

/-- A fixed actual source head18 in the complete terminal10 map fixes head11. -/
theorem phase40_eighteen_head_eleven
    (D W : List Nat) (hD : bounded D) (hWne : W≠[])
    (h40 : elevenFollowingPhase40 8 (11::18::D)=(10::W)++[10]) :
    W.headD 0=11 := by
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hr : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hq : (18+exitCarry D.reverse 1)/10=1 := by omega
  have hw : w=(18+1)%10+(11+(18+exitCarry D.reverse 1)/10)%10 := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) h40
    simpa only [hWshape,elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,exit_append,N152CarrySeparation.NeutralRunInverse.digits_append,
      List.reverse_append,List.reverse_nil,List.nil_append,List.append_nil,
      List.cons_append,List.singleton_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceDiv,Nat.reduceAdd,
      Nat.reduceMod,Nat.add_zero] using hh.symm
  have hw11 : w=11 := by
    simpa only [hq,Nat.reduceAdd,Nat.reduceMod] using hw
  simpa only [hWshape,List.headD_cons] using hw11

abbrev SixteenFifteenEightActualHeads (Q : Nat → List Nat) : Prop :=
  exitCarry (Q 39).tail.tail.tail.tail.tail.tail.reverse 1=1 ∧
  (Q 40).tail.tail.tail.tail.tail.headD 0=18 ∧
  (Q 41).tail.tail.tail.tail.tail.headD 0=11 ∧
  (Q 42).tail.tail.tail.tail.tail.headD 0=3 ∧
  (Q 43).tail.tail.tail.tail.tail.headD 0=5 ∧
  ((exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=0 ∧
    (Q 44).tail.tail.tail.tail.tail.headD 0=10 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0=3) ∨
   (exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=1 ∧
    (Q 44).tail.tail.tail.tail.tail.headD 0=11 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0=4))

/-- Full actual Q39 through Q45 correlation; no independent suffix is substituted. -/
theorem sixteen_late_fifteen_eight_heads
    (Q : Nat → List Nat) (hTrace : SixteenElevenLateEarlierTrace Q)
    (h15 : (Q 39).tail.tail.tail.tail.headD 0=15)
    (h8 : (Q 39).tail.tail.tail.tail.tail.headD 0=8) :
    SixteenElevenLateEarlierTrace Q ∧ SixteenFifteenEightActualHeads Q := by
  have hKeep := hTrace
  have hBr := (sixteen_late_fifteen_eight_reverse_one Q hTrace h15 h8).2
  have hBase : SixteenElevenTenFifteenTrace Q := hTrace.1.1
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
  obtain ⟨h40raw,hZraw,h42raw,hEraw,h44raw,hGne,hWne,hZne,hWtail,
    hRows,hWset,hZset,hRset,hForcedRaw⟩ := hRaw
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
  have hBexit : exitCarry B.reverse 1=1 := by
    simpa only [h39,hAword,List.tail_cons] using hBr
  have hGshape : G=18::aligned B 0 1 := by
    simpa only [hAword,aligned_cons,hBexit,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hGword
  have hD : bounded (aligned B 0 1) := fun x hx =>
    hG x (by rw [hGshape]; exact List.mem_cons_of_mem 18 hx)
  have h40actual :
      elevenFollowingPhase40 8 (11::18::aligned B 0 1)=(10::W)++[10] := by
    simpa only [hf11,hGshape] using h40cut
  have hW11 : W.headD 0=11 :=
    phase40_eighteen_head_eleven (aligned B 0 1) W hD hWne h40actual
  have hSelected : Z0.headD 0=3 ∧ R0.headD 0=5 ∧
      ((exitCarry R0.tail.reverse 0=0 ∧ E0.headD 0=10 ∧ V0.headD 0=3) ∨
       (exitCarry R0.tail.reverse 0=1 ∧ E0.headD 0=11 ∧ V0.headD 0=4)) := by
    rcases hRows with h10 | h110 | h111 | h12
    · have hw10 : W.headD 0=10 := h10.1
      omega
    · rcases h110 with ⟨_,hz,hr,hcarry,he,hv⟩
      exact ⟨hz,hr,Or.inl ⟨hcarry,he,hv⟩⟩
    · rcases h111 with ⟨_,hz,hr,hcarry,he,hv⟩
      exact ⟨hz,hr,Or.inr ⟨hcarry,he,hv⟩⟩
    · have hw12 : W.headD 0=12 := h12.1
      omega
  refine ⟨hKeep,hBr,?_,?_,?_,?_,?_⟩
  · simp only [h40,hGshape,List.tail_cons,List.headD_cons]
  · simpa only [h41,List.tail_cons,List.headD_cons] using hW11
  · simpa only [h42New,List.tail_cons,List.headD_cons] using hSelected.1
  · simpa only [h43New,List.tail_cons,List.headD_cons] using hSelected.2.1
  · simpa only [h43New,h44New,h45New,List.tail_cons,List.headD_cons]
      using hSelected.2.2

abbrev SixteenFifteenEightActualLateRows (Q : Nat → List Nat) : Prop :=
  ((exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=0 ∧
    (Q 44).tail.tail.tail.tail.tail.headD 0=10 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0=3 ∧
    exitCarry (Q 45).tail.tail.tail.tail.tail.tail.reverse 1=1 ∧
    (Q 46).tail.tail.tail.tail.headD 0=7 ∧
    (Q 47).tail.tail.tail.tail.headD 0=9 ∧
    exitCarry (Q 47).tail.tail.tail.tail.tail.reverse 1=1 ∧
    (Q 48).tail.tail.tail.tail.headD 0=9 ∧
    (Q 49).tail.tail.tail.tail.headD 0=
      7+exitCarry (Q 48).tail.tail.tail.tail.tail.reverse 0) ∨
   (exitCarry (Q 43).tail.tail.tail.tail.tail.tail.reverse 0=1 ∧
    (Q 44).tail.tail.tail.tail.tail.headD 0=11 ∧
    (Q 45).tail.tail.tail.tail.tail.headD 0=4 ∧
    exitCarry (Q 45).tail.tail.tail.tail.tail.tail.reverse 1=0 ∧
    (Q 46).tail.tail.tail.tail.headD 0=8 ∧
    (Q 47).tail.tail.tail.tail.headD 0=10 ∧
    (Q 48).tail.tail.tail.tail.headD 0=
      exitCarry (Q 47).tail.tail.tail.tail.tail.reverse 1 ∧
    (Q 49).tail.tail.tail.tail.headD 0=
      8+(Q 48).tail.tail.tail.tail.headD 0))

/-- The correlated Q44/Q45 alternatives attach to the identical complete late trace. -/
theorem sixteen_late_fifteen_eight_late_rows
    (Q : Nat → List Nat) (hTrace : SixteenElevenLateEarlierTrace Q)
    (h15 : (Q 39).tail.tail.tail.tail.headD 0=15)
    (h8 : (Q 39).tail.tail.tail.tail.tail.headD 0=8) :
    SixteenElevenLateEarlierTrace Q ∧ SixteenFifteenEightActualHeads Q ∧
      SixteenFifteenEightActualLateRows Q := by
  have hKeep := hTrace
  have hEarly := (sixteen_late_fifteen_eight_heads Q hTrace h15 h8).2
  have hCases := hEarly.2.2.2.2.2
  obtain ⟨V,C,J,E,S,h45,h46,h47,h48,h49,hVid,hCid,hJid,hEid,hSid,
    hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,hVf,hVr,hJf,hJr,
    hSf,hSr,hS7,hS9,hLate⟩ := hTrace.1.2
  obtain ⟨hCword,hJword,hEword,h48cut,h46Rows,h48Rows,hVset⟩ := hLate
  have h46Actual : SixteenPhase46HeadRows
      ((Q 45).tail.tail.tail.tail.tail.headD 0)
      (exitCarry (Q 45).tail.tail.tail.tail.tail.tail.reverse 1)
      ((Q 46).tail.tail.tail.tail.headD 0)
      ((Q 47).tail.tail.tail.tail.headD 0) := by
    obtain ⟨c,D,hCshape⟩ := List.exists_cons_of_ne_nil hCne
    simpa only [h45,h46,h47,hCshape,List.cons_append,List.tail_cons,
      List.headD_cons] using h46Rows
  have h48Actual : SixteenPhase48HeadRows
      ((Q 47).tail.tail.tail.tail.headD 0)
      (exitCarry (Q 47).tail.tail.tail.tail.tail.reverse 1)
      ((Q 48).tail.tail.tail.tail.headD 0)
      ((Q 49).tail.tail.tail.tail.headD 0)
      (exitCarry (Q 48).tail.tail.tail.tail.tail.reverse 0) := by
    simpa only [h47,h48,h49,List.tail_cons,List.headD_cons] using h48Rows
  refine ⟨hKeep,hEarly,?_⟩
  rcases hCases with h3 | h4
  · rcases h46Actual with hfirst | hsecond | hthird | hfourth
    · rcases h48Actual with hlate | hlate
      · exact Or.inl ⟨h3.1,h3.2.1,h3.2.2,hfirst.2.1,hfirst.2.2.1,
          hfirst.2.2.2,hlate.2.1,hlate.2.2.1,hlate.2.2.2⟩
      · have hj9 := hfirst.2.2.2
        have hj10 := hlate.1
        omega
    · have hp3 := h3.2.2
      have hp4 := hsecond.1
      omega
    · have hp3 := h3.2.2
      have hp8 := hthird.1
      omega
    · have hp3 := h3.2.2
      have hp8 := hfourth.1
      omega
  · rcases h46Actual with hfirst | hsecond | hthird | hfourth
    · have hp4 := h4.2.2
      have hp3 := hfirst.1
      omega
    · rcases h48Actual with hlate | hlate
      · have hj10 := hsecond.2.2.2
        have hj9 := hlate.1
        omega
      · have hn : (Q 49).tail.tail.tail.tail.headD 0=
            8+(Q 48).tail.tail.tail.tail.headD 0 := by
          rw [hlate.2.1]
          exact hlate.2.2
        exact Or.inr ⟨h4.1,h4.2.1,h4.2.2,hsecond.2.1,hsecond.2.2.1,
          hsecond.2.2.2,hlate.2.1,hn⟩
    · have hp4 := h4.2.2
      have hp8 := hthird.1
      omega
    · have hp4 := h4.2.2
      have hp8 := hfourth.1
      omega

end PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads.phase40_eighteen_head_eleven
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads.sixteen_late_fifteen_eight_heads
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads.sixteen_late_fifteen_eight_late_rows
