import P196.UniformCapLeftTailDynamics.RootEightTerminalTenAppendedTenReverseZero

/-! In the Q9D head4/following4 continuation, phase8 state9 with
source reverse0=0 outputs15 or reaches the exact16 cut. The literal
trailing10 eliminates the deficit8 branch with zero following carry.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalTenAppendedTenReverseZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightNineZeroCut

structure PhaseEightNineZeroSixteenData (F E : List Nat) : Prop where
  tail_data :
    ∃ L C, F=9::L ∧ E=16::C ∧ bounded L ∧ bounded (aligned L 1 0) ∧
      Terminal16State (L++[10]) 0 ∧ exitCarry L.reverse 0=0 ∧
      exitCarry (aligned L 1 0).reverse 0=1 ∧
      paddedScan (aligned L 1 0) 0 0 0 8=C++[16]

theorem phase8_state_nine_zero_fifteen_or_sixteen
    (F E : List Nat)
    (hState : Terminal16State (F++[10]) 9)
    (hMap : AlignedPaddedState F (E++[16]) 1 0 0 6 8 0)
    (hExact : paddedScan (aligned F 1 0) 0 0
      (6+exitCarry (aligned F 1 0).reverse 0) 8=E++[16])
    (hEne : E≠[]) :
    E.headD 0=15 ∨ PhaseEightNineZeroSixteenData F E := by
  cases E with
  | nil => exact False.elim (hEne rfl)
  | cons e C =>
    cases F with
    | nil =>
      have hh := congrArg List.length hExact
      simp only [padded_scan_length,aligned_length,List.length_nil,
        List.length_cons,List.length_append] at hh
      omega
    | cons f L =>
      have hL : bounded L := fun z hz =>
        hMap.source_bounded z (List.mem_cons_of_mem f hz)
      let s := exitCarry L.reverse 0
      have hs : s≤1 := exit_bound L.reverse 0 (by decide)
        (fun z hz => hL z (List.mem_reverse.mp hz))
      have hSourceCell : (f+s)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s]
          using hMap.source_reverse
      have hfLower : 9≤f+1 := by
        have hh := (terminal16_head_bounds ((f::L)++[10]) 9 hState).1
        simpa only [List.cons_append,List.headD_cons] using hh
      let g := (f+1)%10+(f+s)%10
      let G := aligned L ((f+1)/10) 0
      have hForm : aligned (f::L) 1 0=g::G := by
        simp only [aligned_cons,g,G,s]
      have hG : bounded G := fun z hz => hMap.image_bounded z
        (by rw [hForm]; exact List.mem_cons_of_mem g hz)
      let v := exitCarry G.reverse 0
      have hv : v≤1 := exit_bound G.reverse 0 (by decide)
        (fun z hz => hG z (List.mem_reverse.mp hz))
      have hHead : g%10+(6+(g+v)/10)=e := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hExact
        simpa only [hForm,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,List.cons_append,List.headD_cons,Nat.add_zero,v] using hh
      have hg : g=(f+1)%10+(f+s)%10 := rfl
      by_cases hEightZero : f=8 ∧ s=0
      · have hDeficit : Terminal16State ((9-1)::(L++[10])) 9 := by
          simpa only [hEightZero.1,List.cons_append,Nat.reduceSub] using hState
        exact False.elim
          (terminal16_deficit_appended_ten_reverse_zero_impossible L 9
            (by decide) hDeficit hEightZero.2)
      · have hCases : e=15 ∨ (f=9 ∧ s=0 ∧ g=9 ∧ v=1 ∧ e=16) := by omega
        rcases hCases with heFifteen | ⟨hfNine,hsZero,hgNine,hvOne,heSixteen⟩
        · exact Or.inl (by simpa only [List.headD_cons] using heFifteen)
        · have hLState : Terminal16State (L++[10]) 0 :=
            terminal16_normal_step (L++[10]) 9 9
              (by simpa only [hfNine,List.cons_append] using hState)
              (by decide) (by decide)
          have hGWord : G=aligned L 1 0 := by
            simp only [G,hfNine,Nat.reduceAdd,Nat.reduceDiv]
          have hLImage : bounded (aligned L 1 0) := by
            simpa only [hGWord] using hG
          have hLImageReverse : exitCarry (aligned L 1 0).reverse 0=1 := by
            simpa only [v,hGWord] using hvOne
          have hVExact : exitCarry G.reverse 0=1 := hvOne
          have hNextG : paddedScan G 0 0 0 8=C++[16] := by
            have hh := congrArg List.tail hExact
            simpa only [hForm,padded_scan_cons,List.cons_append,List.tail_cons,
              Nat.add_zero,hgNine,hVExact,
              Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
          have hNext : paddedScan (aligned L 1 0) 0 0 0 8=C++[16] := by
            simpa only [hGWord] using hNextG
          exact Or.inr
            { tail_data := ⟨L,C,by rw [hfNine],by rw [heSixteen],
                hL,hLImage,hLState,hsZero,hLImageReverse,hNext⟩ }

end B581Row107PhaseEightNineZeroCut
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightNineZeroCut.phase8_state_nine_zero_fifteen_or_sixteen
