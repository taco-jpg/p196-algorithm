import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineFortySevenOneFollowing
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyHeadExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyOneFortyFiveComplete
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenElevenFollowing

/-! The same actual next1 ten arm through phases40,41,42.
The entire previous actual trace remains the first return. The complete
phase40 terminal10 map forces Q41=10,7,6,8,13,8,C; its actual forward
exit forces C to be nonempty with exitCarry C 0=1. The SAME C then gives
Q42=1,15,12,17,6,17+r,aligned C 0 1, with r=exitCarry C.reverse 1<=1.
All words and the terminal10 residual are retained, without a new
physical caller premise. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtySixThirtyEightTenThirteenSevenActual
open PhaseThirtyNineFortySevenOneFollowing
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseFortyThreeSevenEightSixteenElevenFollowing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyFortyTwoSevenOneFollowing

/-- This full factor keeps the terminal10-producing residual unchanged. -/
theorem phase40_seven_one_six_prefix_factor
    (Y : List Nat) (hY : bounded Y) :
    phase40Prefix (2::14::1::7::15::2::Y)=
      10::7::6::8::13::8::elevenFollowingPhase40 2 Y := by
  have hr : exitCarry Y.reverse 1<=1 :=
    exit_bound Y.reverse 1 (by decide)
      (fun x hx => hY x (List.mem_reverse.mp hx))
  have hq : (2+exitCarry Y.reverse 1)/10=0 := by omega
  have hlo : digits (2::14::1::7::15::2::Y) 1=
      [3,4,2,7,5,3]++digits Y 0 := by rfl
  have hex : exitCarry (2::14::1::7::15::2::Y) 1=exitCarry Y 0 := by rfl
  have hhi : (digits (2::14::1::7::15::2::Y).reverse 1).reverse=
      [3,4,1,8,5,(2+exitCarry Y.reverse 1)%10]++
        (digits Y.reverse 1).reverse := by
    simp [List.reverse_cons,List.reverse_append,digits_append,
      exit_append,digits,exitCarry,hq,List.append_assoc]
  have hrev : exitCarry (2::14::1::7::15::2::Y).reverse 1=0 := by
    simp [List.reverse_cons,exit_append,exitCarry,hq]
  unfold phase40Prefix elevenFollowingPhase40
  rw [hlo,hex,hhi,hrev]
  rfl

/-- The finite prefix cut includes every short output word. No terminal
coefficient is treated as a genuine output cell. -/
theorem phase40_seven_one_six_terminal_cut
    (Y A : List Nat) (hY : bounded Y)
    (hMap : phase40Prefix (2::14::1::7::15::2::Y)=A++[10]) :
    ∃ C : List Nat,
      A=10::7::6::8::13::8::C ∧
      elevenFollowingPhase40 2 Y=C++[10] := by
  have hCut : 10::7::6::8::13::8::elevenFollowingPhase40 2 Y=A++[10] :=
    (phase40_seven_one_six_prefix_factor Y hY).symm.trans hMap
  cases A with
  | nil => simp at hCut
  | cons a A =>
    cases A with
    | nil => simp at hCut
    | cons b B =>
      cases B with
      | nil => simp at hCut
      | cons c D =>
        cases D with
        | nil => simp at hCut
        | cons d E =>
          cases E with
          | nil => simp at hCut
          | cons e F =>
            cases F with
            | nil => simp at hCut
            | cons f C =>
              have hParts :
                  10=a ∧ 7=b ∧ 6=c ∧ 8=d ∧ 13=e ∧ 8=f ∧
                  elevenFollowingPhase40 2 Y=C++[10] := by
                simpa only [List.cons_append,List.cons.injEq] using hCut
              rcases hParts with ⟨ha,hb,hc,hd,he,hf,hRest⟩
              subst a
              subst b
              subst c
              subst d
              subst e
              subst f
              exact ⟨C,rfl,hRest⟩

/-- The reflected carry belongs to the SAME remaining C. The two cases
are only its established bit bound; no finite word census is used. -/
theorem phase41_seven_one_six_aligned
    (C : List Nat) (hC : bounded C) :
    N152CarrySeparation.NeutralRunInverse.aligned (10::7::6::8::13::8::C) 1 1=
      1::15::12::17::6::(17+exitCarry C.reverse 1)::
        N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
      exitCarry C.reverse 1<=1 := by
  have hr : exitCarry C.reverse 1<=1 :=
    exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
  refine ⟨?_,hr⟩
  change N152CarrySeparation.NeutralRunInverse.aligned
      ([10,7,6,8,13,8]++C) 1 1=_
  rw [aligned_append]
  have hCases : exitCarry C.reverse 1=0 ∨ exitCarry C.reverse 1=1 := by omega
  rcases hCases with hZero | hOne
  · rw [hZero]
    rfl
  · rw [hOne]
    rfl

abbrev SevenOneFortyTwoFollowingBounds (Q : Nat → List Nat) (W : List Nat) : Prop :=
  SevenOneFortyFollowingBounds Q W ∧
    ((Q 37).tail.tail.tail.tail.tail.headD 0=10 →
      ∃ (v : Nat) (Z Y C : List Nat),
        W=v::Z ∧ bounded Z ∧ v<=8 ∧
        Y=(2*v+exitCarry Z.reverse 1)::
          N152CarrySeparation.NeutralRunInverse.aligned Z 0 1 ∧
        bounded Y ∧
        Q 40=2::14::1::7::15::2::Y ∧
        Q 41=10::7::6::8::13::8::C ∧
        bounded C ∧ C≠[] ∧ exitCarry C 0=1 ∧
        elevenFollowingPhase40 2 Y=C++[10] ∧
        exitCarry C.reverse 1<=1 ∧
        Q 42=1::15::12::17::6::(17+exitCarry C.reverse 1)::
          N152CarrySeparation.NeutralRunInverse.aligned C 0 1 ∧
        (Q 38).tail.tail.tail.tail.tail.tail.headD 0=v ∧
        (Q 39).tail.tail.tail.tail.tail.tail.headD 0=v ∧
        (Q 40).tail.tail.tail.tail.tail.tail.headD 0=
          2*v+exitCarry Z.reverse 1 ∧
        (Q 42).tail.tail.tail.tail.tail.headD 0=17+exitCarry C.reverse 1)

theorem phase39_seven_one_following_fortytwo_bounds
    (Q : Nat → List Nat) (W : List Nat)
    (hKeep : SevenEarlierActualTrace Q 1 W) :
    SevenOneFortyTwoFollowingBounds Q W := by
  have hPrior := phase39_seven_one_following_forty_bounds Q W hKeep
  refine ⟨hPrior,?_⟩
  intro hTen
  obtain ⟨v,Z,hWword,hZ,hv,hWf,hZf,hZne,hWr,hZr,h39,h40,
    h38cell,h39cell,h40six,h40cell,h40upper⟩ := hPrior.2 hTen
  let Y := (2*v+exitCarry Z.reverse 1)::
    N152CarrySeparation.NeutralRunInverse.aligned Z 0 1
  have h40word : Q 40=2::14::1::7::15::2::Y := h40
  have hHead : FortyHeadTrace Q := hKeep.1.2.2.2.1
  have hY : bounded Y := by
    intro x hx
    apply hHead.1 x
    rw [h40word]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 14
      (List.mem_cons_of_mem 1 (List.mem_cons_of_mem 7
        (List.mem_cons_of_mem 15 (List.mem_cons_of_mem 2 hx)))))
  have hMap : phase40Prefix (2::14::1::7::15::2::Y)=Q 41++[10] := by
    simpa only [h40word] using hHead.2.2.1
  obtain ⟨C,h41word,hResidual⟩ :=
    phase40_seven_one_six_terminal_cut Y (Q 41) hY hMap
  have hC : bounded C := by
    intro x hx
    apply hHead.2.1 x
    rw [h41word]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 6 (List.mem_cons_of_mem 8
        (List.mem_cons_of_mem 13 (List.mem_cons_of_mem 8 hx)))))
  have hLate : FortyOneFortyFiveTrace Q := hKeep.1.2.2.2.2.1
  obtain ⟨hEdges,U,h42bounded,h43bounded,h44bounded,h45bounded,
    h41forward,h42map,hLateRest⟩ := hLate
  have hCf : exitCarry C 0=1 := by
    simpa only [h41word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h41forward
  have hCne : C≠[] := by
    intro hnil
    have hBad : (0:Nat)=1 := by simpa only [hnil,exitCarry] using hCf
    exact (by decide : (0:Nat)≠1) hBad
  obtain ⟨hAligned,hCr⟩ := phase41_seven_one_six_aligned C hC
  have h42word : Q 42=1::15::12::17::6::(17+exitCarry C.reverse 1)::
      N152CarrySeparation.NeutralRunInverse.aligned C 0 1 := by
    exact h42map.trans (by simpa only [h41word] using hAligned)
  have h42six : (Q 42).tail.tail.tail.tail.tail.headD 0=
      17+exitCarry C.reverse 1 := by
    simp only [h42word,List.tail_cons,List.headD_cons]
  exact ⟨v,Z,Y,C,hWword,hZ,hv,rfl,hY,h40word,h41word,hC,hCne,hCf,
    hResidual,hCr,h42word,h38cell,h39cell,h40cell,h42six⟩

theorem returning_phase39_seven_one_following_fortytwo_bounds
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (W : List Nat)
    (hPrefix : Q 39=11::6::10::13::7::1::W) :
    SevenOneFortyTwoFollowingBounds Q W := by
  exact phase39_seven_one_following_fortytwo_bounds Q W
    (returning_phase39_ten_thirteen_seven_actual Q h 1 W (Or.inl rfl) hPrefix)

#print axioms phase40_seven_one_six_prefix_factor
#print axioms phase40_seven_one_six_terminal_cut
#print axioms phase41_seven_one_six_aligned
#print axioms phase39_seven_one_following_fortytwo_bounds
#print axioms returning_phase39_seven_one_following_fortytwo_bounds

end PhaseFortyFortyTwoSevenOneFollowing
end UniformCapLeftTailDynamics
