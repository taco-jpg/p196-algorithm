import P196.UniformCapLeftTailDynamics.RootEightB581U9ThreeMapHeadCases
import P196.UniformCapLeftTailDynamics.RootEightTerminalTenAppendedTenReverseZero

/-! The remaining U9 phase2 pair8,15 consumes its first SAME target cell.
The literal source10 border and the high0 inlet are retained, including
the crossing source9 alternatives with different exact residual pads.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open TerminalSixteenDeficitStep TerminalTenAppendedTenReverseZero
open B581U9ThreeMapHeadCases
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoU9EightFifteenHeadCut

def U9EightFifteenPhaseTwoHeadCase (x s d : Nat) : Prop :=
  (x=9 ∧ s=0 ∧ (d=0 ∨ d=1)) ∨
  (x=6 ∧ s=1 ∧ d=6) ∨
  (x=7 ∧ s=0 ∧ d=7) ∨
  (x=7 ∧ s=1 ∧ d=8)

theorem phase2_u9_eight_fifteen_complete_head_cut
    (H D Z F E : List Nat)
    (hState : Terminal16State (H++[10]) 7)
    (hMap : AlignedPaddedState H (D++[16]) 1 0 0 1 8 0)
    (hExact : paddedScan (aligned H 1 0) 1 0
      (exitCarry (aligned H 1 0).reverse 0) 8=D++[16])
    (hDMap : AlignedPaddedState D (Z++[10]) 0 1 1 9 4 0)
    (hZMap : AlignedPaddedState Z F 1 1 0 9 2 1)
    (hFMap : AlignedPaddedState F (5::(E++[16])) 1 0 0 3 8 1)
    (hEState : Terminal16State (E++[16,16]) 2) :
    ∃ x P d A z V f K s rD rZ rF,
      H=x::P ∧ D=d::A ∧ Z=z::V ∧ F=f::K ∧ K≠[] ∧
      U9EightFifteenPhaseTwoHeadCase x s d ∧ s≤1 ∧
      bounded P ∧ bounded (aligned P ((x+1)/10) 0) ∧
      exitCarry P.reverse 0=s ∧
      Terminal16State (P++[10]) (if x=6 then 10 else x-7) ∧
      paddedScan (aligned P ((x+1)/10) 0) 1 0
        (((x+1)%10+(x+s)%10+
          exitCarry (aligned P ((x+1)/10) 0).reverse 0)%10) 8=A++[16] ∧
      U9ThreeMapHeadCase d rD z rZ f rF ∧
      AlignedPaddedState A (V++[10]) 0 1 1 (z-9) 4 rD ∧
      AlignedPaddedState V K 1 1 0 (f-9) 2 rZ ∧
      AlignedPaddedState K (E++[16]) 1 0 0 2 8 rF := by
  obtain ⟨d,A,z,V,f,K,rD,rZ,rF,hDWord,hZWord,hFWord,hKNe,hThree,
      hATail,hVTail,hKTail⟩ :=
    phase4_phase6_phase8_u9_head_cases D Z F E hDMap hZMap hFMap hEState
  have hDHi : d≤8 := by
    unfold U9ThreeMapHeadCase at hThree
    omega
  have hHNe : H≠[] := by
    intro hn
    have hh := congrArg List.length hExact
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hh
    simp only [hn,hDWord,List.length_nil,List.length_append,List.length_cons] at hh
    omega
  obtain ⟨x,P,hWord⟩ : ∃ x P, H=x::P := by
    cases H with
    | nil => exact False.elim (hHNe rfl)
    | cons x P => exact ⟨x,P,rfl⟩
  have hLower : 7≤x+1 := by
    have hh := (terminal16_head_bounds (H++[10]) 7 hState).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hP : bounded P := fun a ha => hMap.source_bounded a
    (by rw [hWord]; exact List.mem_cons_of_mem x ha)
  let s := exitCarry P.reverse 0
  have hs : s≤1 := exit_bound P.reverse 0 (by decide)
    (fun a ha => hP a (List.mem_reverse.mp ha))
  have hSource : (x+s)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,s]
      using hMap.source_reverse
  let g := (x+1)%10+(x+s)%10
  let G := aligned P ((x+1)/10) 0
  have hForm : aligned H 1 0=g::G := by
    simp only [hWord,aligned_cons,g,G,s]
  have hG : bounded G := fun a ha => hMap.image_bounded a
    (by rw [hForm]; exact List.mem_cons_of_mem g ha)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hImage : exitCarry (aligned H 1 0).reverse 0=(g+u)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
  have hHead : (g+1)%10+(g+u)/10=d := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hExact
    rw [hImage,hForm,padded_scan_cons] at hh
    simpa only [u,hDWord,List.cons_append,List.headD_cons] using hh
  have hCandidates :
      (x=9 ∧ s=0 ∧ (d=0 ∨ d=1)) ∨
      (x=6 ∧ s=0 ∧ d=5) ∨
      (x=6 ∧ s=1 ∧ d=6) ∨
      (x=7 ∧ s=0 ∧ d=7) ∨
      (x=7 ∧ s=1 ∧ d=8) := by
    dsimp only [g] at *
    omega
  have hCases : U9EightFifteenPhaseTwoHeadCase x s d := by
    rcases hCandidates with hNine | hSixZero | hSixOne | hSevenZero | hSevenOne
    · exact Or.inl hNine
    · have hLiteral : Terminal16State ((7-1)::(P++[10])) 7 := by
        simpa only [hWord,hSixZero.1,List.cons_append,Nat.reduceSub] using hState
      have hPZero : exitCarry P.reverse 0=0 := hSixZero.2.1
      exact False.elim (terminal16_deficit_appended_ten_reverse_zero_impossible
        P 7 (by decide) hLiteral hPZero)
    · exact Or.inr (Or.inl hSixOne)
    · exact Or.inr (Or.inr (Or.inl hSevenZero))
    · exact Or.inr (Or.inr (Or.inr hSevenOne))
  have hXCases : x=9 ∨ x=6 ∨ x=7 := by
    unfold U9EightFifteenPhaseTwoHeadCase at hCases
    omega
  have hPState : Terminal16State (P++[10]) (if x=6 then 10 else x-7) := by
    rcases hXCases with hNine | hSix | hSeven
    · have hTail : Terminal16State (P++[10]) 2 :=
        terminal16_normal_step (P++[10]) 7 9
          (by simpa only [hWord,hNine,List.cons_append] using hState)
          (by decide) (by decide)
      simpa only [hNine,if_neg (by decide : (9 : Nat)≠6),Nat.reduceSub] using hTail
    · have hLiteral : Terminal16State ((7-1)::(P++[10])) 7 := by
        simpa only [hWord,hSix,List.cons_append,Nat.reduceSub] using hState
      have hTail : Terminal16State (P++[10]) 10 :=
        terminal16_deficit_step (P++[10]) 7 (by decide) hLiteral
      simpa only [hSix,if_pos rfl] using hTail
    · have hTail : Terminal16State (P++[10]) 0 :=
        terminal16_normal_step (P++[10]) 7 7
          (by simpa only [hWord,hSeven,List.cons_append] using hState)
          (by decide) (by decide)
      simpa only [hSeven,if_neg (by decide : (7 : Nat)≠6),Nat.reduceSub] using hTail
  have hForward : (g+1)/10=1 := by
    dsimp only [g] at *
    omega
  have hPExact : paddedScan (aligned P ((x+1)/10) 0) 1 0
      (((x+1)%10+(x+s)%10+
        exitCarry (aligned P ((x+1)/10) 0).reverse 0)%10) 8=A++[16] := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,hForward,hDWord,List.cons_append,
      List.tail_cons,g,G] using hh
  exact ⟨x,P,d,A,z,V,f,K,s,rD,rZ,rF,hWord,hDWord,hZWord,hFWord,hKNe,
    hCases,hs,hP,hG,rfl,hPState,hPExact,hThree,hATail,hVTail,hKTail⟩

#print axioms phase2_u9_eight_fifteen_complete_head_cut
end B581PhaseTwoU9EightFifteenHeadCut
end UniformCapLeftTailDynamics
