import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! The original D7 phase18 port1 specializes the shared Q23 prefix.
This complete phase24 cut retains the independent Q21 and Q23 source
ports and the exact target4 border. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseTwentyFourCut

def u9SevenPhaseTwentyThreePrefix (q : Nat) : List Nat :=
  [7,3,7,11,10,9,14,12,5,5+q]

def u9SevenPhaseTwentyFivePrefix (q t : Nat) : List Nat :=
  [7,12,12,9,5,2,1,6,7,3+2*q+t]

theorem phase24_u9_seven_ten_cell_complete_cut
    (U V : List Nat) (q : Nat) (hq : q≤1)
    (hU : bounded U) (hV : bounded V)
    (hImage : bounded (aligned (u9SevenPhaseTwentyThreePrefix q++U) 1 1))
    (hMap : paddedScan (aligned (u9SevenPhaseTwentyThreePrefix q++U) 1 1) 0 0
      (1+exitCarry (aligned (u9SevenPhaseTwentyThreePrefix q++U) 1 1).reverse 0)
      2=V++[4]) :
    ∃ R, V=u9SevenPhaseTwentyFivePrefix q (exitCarry U.reverse 1)++R ∧
      V.drop 10=R ∧ bounded R ∧ R.length=U.length ∧
      exitCarry U.reverse 1≤1 ∧
      Terminal16State (R++[4,10]) (1+2*q+exitCarry U.reverse 1) ∧
      AlignedPaddedState U (R++[4]) 0 1 0
        (1+2*q+exitCarry U.reverse 1) 2 (exitCarry U.reverse 1) ∧
      paddedScan (aligned U 0 1) 1 0
        (2*q+exitCarry U.reverse 1+exitCarry (aligned U 0 1).reverse 0)
        2=R++[4] := by
  let t := exitCarry U.reverse 1
  have ht : t≤1 := exit_bound U.reverse 1 (by decide)
    (fun a ha => hU a (List.mem_reverse.mp ha))
  let d := 10+2*q+t
  let G := aligned U 0 1
  have hqCases : q=0 ∨ q=1 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  have hForward : exitCarry (u9SevenPhaseTwentyThreePrefix q) 1=0 := by
    rcases hqCases with h0|h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  have hFixed : aligned (u9SevenPhaseTwentyThreePrefix q) 1 t=
      [15,6,15,3,2,0,10,5,11,d] := by
    dsimp only [d]
    rcases hqCases with q0|q1 <;> rcases htCases with t0|t1
    · rw [q0,t0]; rfl
    · rw [q0,t1]; rfl
    · rw [q1,t0]; rfl
    · rw [q1,t1]; rfl
  have hForm : aligned (u9SevenPhaseTwentyThreePrefix q++U) 1 1=
      [15,6,15,3,2,0,10,5,11,d]++G := by
    rw [aligned_append,hForward]
    change aligned (u9SevenPhaseTwentyThreePrefix q) 1 t++G=
      [15,6,15,3,2,0,10,5,11,d]++G
    rw [hFixed]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_append.mpr (Or.inr ha))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hdq : (d+u)/10=1 := by dsimp only [d]; omega
  have hdm : (d+u)%10=2*q+t+u := by dsimp only [d]; omega
  have hd1q : (d+1)/10=1 := by dsimp only [d]; omega
  have hd1m : (d+1)%10=1+2*q+t := by dsimp only [d]; omega
  have hLast : (1+2*q+t)+2=3+2*q+t := by omega
  have hFixedScan :
      paddedScan (aligned (u9SevenPhaseTwentyThreePrefix q++U) 1 1) 0 0
        (1+exitCarry (aligned (u9SevenPhaseTwentyThreePrefix q++U) 1 1).reverse 0)
        2=u9SevenPhaseTwentyFivePrefix q t++
          paddedScan G 1 0 (2*q+t+u) 2 := by
    rw [hForm]
    simp only [u9SevenPhaseTwentyFivePrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hdq,hdm,hd1q,hd1m,hLast,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add,u]
  have hFull : u9SevenPhaseTwentyFivePrefix q t++
      paddedScan G 1 0 (2*q+t+u) 2=V++[4] := hFixedScan.symm.trans hMap
  have hVLength : 10≤V.length := by
    have hh := congrArg (fun W : List Nat => W.length) hFull
    simp only [u9SevenPhaseTwentyFivePrefix,List.length_append,List.length_cons,
      List.length_nil,padded_scan_length,Nat.reduceAdd] at hh
    omega
  have hTake : V.take 10=u9SevenPhaseTwentyFivePrefix q t := by
    have hh := congrArg (fun W : List Nat => W.take 10) hFull
    rw [List.take_append_of_le_length hVLength] at hh
    simpa only [u9SevenPhaseTwentyFivePrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  let R := V.drop 10
  have hWord : V=u9SevenPhaseTwentyFivePrefix q t++R :=
    (List.take_append_drop 10 V).symm.trans
      (congrArg (fun W : List Nat => W++R) hTake)
  have hTargetDrop : (V++[4]).drop 10=R++[4] := by
    have hh := congrArg (fun W : List Nat => (W++[4]).drop 10) hWord
    simpa only [u9SevenPhaseTwentyFivePrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
  have hTail : paddedScan G 1 0 (2*q+t+u) 2=R++[4] := by
    have hh := congrArg (fun W : List Nat => W.drop 10) hFull
    simpa only [u9SevenPhaseTwentyFivePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,hTargetDrop] using hh
  have hR : bounded R := fun a ha => hV a
    (by rw [hWord]; exact List.mem_append.mpr (Or.inr ha))
  have hLength : R.length=U.length := by
    have hh := congrArg (fun W : List Nat => W.length) hTail
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hState : Terminal16State (R++[4,10]) (1+2*q+t) := by
    have hh := padded_terminal16_state G (R++[4]) 1 0 (2*q+t+u) 2
      (1+2*q+t) hG (by decide) (by decide) (by decide)
      (by dsimp only [u]; omega) hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFrame : AlignedPaddedState U (R++[4]) 0 1 0 (1+2*q+t) 2 t :=
    { source_bounded := hU
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := ht
      scan := ⟨1,2*q+t+u,by decide,by dsimp only [u,G]; omega,hTail⟩ }
  exact ⟨R,hWord,rfl,hR,hLength,ht,hState,hFrame,hTail⟩

#print axioms phase24_u9_seven_ten_cell_complete_cut
end B581U9SevenPhaseTwentyFourCut
end UniformCapLeftTailDynamics
