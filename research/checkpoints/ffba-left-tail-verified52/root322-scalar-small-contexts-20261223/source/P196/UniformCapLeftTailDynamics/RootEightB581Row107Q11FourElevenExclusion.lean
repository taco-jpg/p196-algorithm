import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenDeficitStep
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenCommonSixTerminalCut

/-! A complete-map obstruction for one original Q11 prefix below row107.
The source word and its actual reflected carry are retained. This is a
conditional exclusion, with no finite-cover claim. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenDeficitStep
open PhaseThirteenCommonSixTerminalCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11FourElevenExclusion

def q11FourElevenPrefix : List Nat := [9,13,1,8,7,9,13,10,4,11]
def q11FourElevenImage (r : Nat) : List Nat := [0,7,3,16,15,9,7,1,10,2+r]

theorem four_eleven_fixed_aligned (r : Nat) (hr : r≤1) :
    aligned q11FourElevenPrefix 1 r=q11FourElevenImage r := by
  have hBits : r=0 ∨ r=1 := by omega
  rcases hBits with rfl | rfl <;> rfl

theorem four_eleven_fixed_phase12
    (H : List Nat) (r : Nat) (hr : r≤1)
    (hH : exitCarry H.reverse 0≤1) :
    paddedScan (q11FourElevenImage r++H) 0 0
      (2+exitCarry (q11FourElevenImage r++H).reverse 0) 2=
      [2,7,10,10,13,5,17,8,2,3+r]++
        paddedScan H 0 0 (2+r+exitCarry H.reverse 0) 2 := by
  have hRBits : r=0 ∨ r=1 := by omega
  have hHBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hRBits with rfl | rfl <;> rcases hHBits with hs | hs <;>
    simp only [q11FourElevenImage,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem four_eleven_same_phase12_cut
    (K C : List Nat) (hK : bounded K) (hH : bounded (aligned K 1 1))
    (hMap : paddedScan (aligned (q11FourElevenPrefix++K) 1 1) 0 0
      (2+exitCarry (aligned (q11FourElevenPrefix++K) 1 1).reverse 0) 2=C++[4])
    (hC10 : C.take 10=q13B581Row107) :
    exitCarry K.reverse 1=1 ∧
      paddedScan (aligned K 1 1) 0 0
        (3+exitCarry (aligned K 1 1).reverse 0) 2=C.drop 10++[4] := by
  let r := exitCarry K.reverse 1
  let H := aligned K 1 1
  have hr : r≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hu : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hForward : exitCarry q11FourElevenPrefix 1=1 := by rfl
  have hImage : aligned (q11FourElevenPrefix++K) 1 1=
      q11FourElevenImage r++H := by
    rw [aligned_append,hForward,four_eleven_fixed_aligned r hr]
  have hMapImage : paddedScan (q11FourElevenImage r++H) 0 0
      (2+exitCarry (q11FourElevenImage r++H).reverse 0) 2=C++[4] := by
    simpa only [hImage] using hMap
  have hNormalized := four_eleven_fixed_phase12 H r hr hu
  rw [hMapImage] at hNormalized
  have hCsplit : C=q13B581Row107++C.drop 10 := by
    rw [←hC10,List.take_append_drop]
  rw [hCsplit] at hNormalized
  have hLast := congrArg (fun X : List Nat => (X.drop 9).headD 0) hNormalized
  have hScalar : 4=3+r := by
    simpa only [q13B581Row107,List.append_assoc,List.cons_append,
      List.nil_append,List.drop,List.headD_cons] using hLast
  have hrOne : r=1 := by omega
  have hCut := congrArg (fun X : List Nat => X.drop 10) hNormalized
  have hResidual : C.drop 10++[4]=
      paddedScan H 0 0 (3+exitCarry H.reverse 0) 2 := by
    simpa only [q13B581Row107,List.append_assoc,List.cons_append,
      List.nil_append,List.drop,hrOne,Nat.reduceAdd] using hCut
  exact ⟨hrOne,hResidual.symm⟩

theorem four_eleven_terminal_state_one
    (K : List Nat)
    (hState : Terminal16State ((q11FourElevenPrefix++K)++[10,13]) 6) :
    Terminal16State (K++[10,13]) 1 := by
  have h0 : Terminal16State
      (9::13::1::8::7::9::13::10::4::11::(K++[10,13])) 6 := by
    simpa only [q11FourElevenPrefix,List.append_assoc,List.cons_append,
      List.nil_append] using hState
  have h1 := terminal16_normal_step
    (13::1::8::7::9::13::10::4::11::(K++[10,13])) 6 9 h0 (by decide) (by decide)
  have h2 : Terminal16State (8::7::9::13::10::4::11::(K++[10,13])) 2 :=
    terminal16_excess_low_step
      (8::7::9::13::10::4::11::(K++[10,13])) 3 1 (by decide) (by decide) h1
  have h3 := terminal16_normal_step
    (7::9::13::10::4::11::(K++[10,13])) 2 8 h2 (by decide) (by decide)
  have h4 := terminal16_normal_step
    (9::13::10::4::11::(K++[10,13])) 6 7 h3 (by decide) (by decide)
  have h5 := terminal16_normal_step
    (13::10::4::11::(K++[10,13])) 1 9 h4 (by decide) (by decide)
  have h6 := terminal16_normal_step
    (10::4::11::(K++[10,13])) 8 13 h5 (by decide) (by decide)
  have h7 := terminal16_normal_step
    (4::11::(K++[10,13])) 5 10 h6 (by decide) (by decide)
  have h8 : Terminal16State (11::(K++[10,13])) 10 :=
    terminal16_deficit_step (11::(K++[10,13])) 5 (by decide) h7
  exact terminal16_normal_step (K++[10,13]) 10 11 h8 (by decide) (by decide)

theorem phase12_state_one_source_one_excludes_next_nine
    (K R : List Nat) (hK : bounded K) (hH : bounded (aligned K 1 1))
    (hState : Terminal16State (K++[10,13]) 1)
    (hSource : exitCarry K.reverse 1=1)
    (hMap : paddedScan (aligned K 1 1) 0 0
      (3+exitCarry (aligned K 1 1).reverse 0) 2=(9::R)++[4]) : False := by
  have hAligned : AlignedPaddedState K (9::(R++[4])) 1 1 0 3 2 1 :=
    { source_bounded := hK
      image_bounded := hH
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hSource
      source_reverse_bit := by decide
      scan := ⟨0,3+exitCarry (aligned K 1 1).reverse 0,by decide,
        by omega,by simpa only [List.cons_append] using hMap⟩ }
  have hTail : R++[4]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨x,T,s,k,hShape,_,hs,_,hCell,_⟩ :=
    aligned_padded_normal_step K (R++[4]) 1 1 0 3 2 1 6
      hAligned hTail (by decide) (by decide)
  have hBound := (terminal16_head_bounds (K++[10,13]) 1 hState).2
  have hx : x≤11 := by
    simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
  omega

#print axioms four_eleven_fixed_aligned
#print axioms four_eleven_fixed_phase12
#print axioms four_eleven_same_phase12_cut
#print axioms four_eleven_terminal_state_one
#print axioms phase12_state_one_source_one_excludes_next_nine
end B581Row107Q11FourElevenExclusion
end UniformCapLeftTailDynamics
