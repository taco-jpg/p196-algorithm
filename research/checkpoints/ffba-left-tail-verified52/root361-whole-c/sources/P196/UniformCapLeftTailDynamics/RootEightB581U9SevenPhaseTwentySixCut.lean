import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseTwentyFourCut

/-! Complete fixed-pad0 phase26 continuation of the original D7 Q25 prefix.
The Q21/Q23 parameters and both source/image residual reverse0 carries remain
independent. The aligned9 crossing is kept in exact quotient/remainder form.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581U9SevenPhaseTwentyFourCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseTwentySixCut

def u9SevenPhaseTwentySevenPrefix (q t r u : Nat) : List Nat :=
  let d := 6+4*q+2*t+r
  [5,11,10,15,1,6,6,5,8,(d+1)%10+(4+(d+u)/10)]

def u9SevenPhaseTwentySevenBalance (q t r u : Nat) : Nat :=
  let d := 6+4*q+2*t+r
  (d+u)%10+(d+1)/10-u

theorem phase26_u9_seven_ten_cell_complete_cut
    (R V : List Nat) (q t : Nat) (hq : q≤1) (ht : t≤1)
    (hR : bounded R) (hV : bounded V)
    (hImage : bounded (aligned (u9SevenPhaseTwentyFivePrefix q t++R) 0 0))
    (hMap : paddedScan (aligned (u9SevenPhaseTwentyFivePrefix q t++R) 0 0)
      0 0 0 8=V++[16]) :
    ∃ S, V=u9SevenPhaseTwentySevenPrefix q t
        (exitCarry R.reverse 0) (exitCarry (aligned R 0 0).reverse 0)++S ∧
      V.drop 10=S ∧ V.take 9=[5,11,10,15,1,6,6,5,8] ∧
      bounded S ∧ S.length=R.length ∧
      exitCarry R.reverse 0≤1 ∧ exitCarry (aligned R 0 0).reverse 0≤1 ∧
      Terminal16State (S++[16,16])
        (u9SevenPhaseTwentySevenBalance q t
          (exitCarry R.reverse 0) (exitCarry (aligned R 0 0).reverse 0)) ∧
      AlignedPaddedState R (S++[16]) 0 0 0
        (u9SevenPhaseTwentySevenBalance q t
          (exitCarry R.reverse 0) (exitCarry (aligned R 0 0).reverse 0))
        8 (exitCarry R.reverse 0) ∧
      paddedScan (aligned R 0 0) ((6+4*q+2*t+exitCarry R.reverse 0+1)/10) 0
        ((6+4*q+2*t+exitCarry R.reverse 0+
          exitCarry (aligned R 0 0).reverse 0)%10) 8=S++[16] := by
  let r := exitCarry R.reverse 0
  have hr : r≤1 := exit_bound R.reverse 0 (by decide)
    (fun a ha => hR a (List.mem_reverse.mp ha))
  let d := 6+4*q+2*t+r
  let G := aligned R 0 0
  have hqCases : q=0 ∨ q=1 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hForward : exitCarry (u9SevenPhaseTwentyFivePrefix q t) 0=0 := by
    rcases hqCases with q0|q1 <;> rcases htCases with t0|t1
    · rw [q0,t0]; rfl
    · rw [q0,t1]; rfl
    · rw [q1,t0]; rfl
    · rw [q1,t1]; rfl
  have hFixed : aligned (u9SevenPhaseTwentyFivePrefix q t) 0 r=
      [15,5,5,9,11,4,2,12,14,d] := by
    dsimp only [d]
    rcases hqCases with q0|q1 <;> rcases htCases with t0|t1 <;>
      rcases hrCases with r0|r1
    · rw [q0,t0,r0]; rfl
    · rw [q0,t0,r1]; rfl
    · rw [q0,t1,r0]; rfl
    · rw [q0,t1,r1]; rfl
    · rw [q1,t0,r0]; rfl
    · rw [q1,t0,r1]; rfl
    · rw [q1,t1,r0]; rfl
    · rw [q1,t1,r1]; rfl
  have hForm : aligned (u9SevenPhaseTwentyFivePrefix q t++R) 0 0=
      [15,5,5,9,11,4,2,12,14,d]++G := by
    rw [aligned_append,hForward]
    change aligned (u9SevenPhaseTwentyFivePrefix q t) 0 r++G=
      [15,5,5,9,11,4,2,12,14,d]++G
    rw [hFixed]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_append.mpr (Or.inr ha))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hdLow : 6≤d := by dsimp only [d]; omega
  have hdHigh : d≤13 := by dsimp only [d]; omega
  have hk : (d+u)/10≤1 := by omega
  have h14q : (14+(d+u)/10)/10=1 := by omega
  have h14m : (14+(d+u)/10)%10=4+(d+u)/10 := by omega
  let i := (d+1)/10
  let p := (d+u)%10
  let b := p+i-u
  have hi : i≤1 := by dsimp only [i]; omega
  have hNatural : u≤p+i := by dsimp only [p,i]; omega
  have hBalance : p+i=b+u := by dsimp only [b]; omega
  have hFixedScan :
      paddedScan (aligned (u9SevenPhaseTwentyFivePrefix q t++R) 0 0)
        0 0 0 8=
      [5,11,10,15,1,6,6,5,8,(d+1)%10+(4+(d+u)/10)]++
        paddedScan G i 0 p 8 := by
    rw [hForm]
    simp only [List.cons_append,List.nil_append,padded_scan_cons,
      List.reverse_cons,exit_append,exitCarry,h14q,h14m,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add,u,i,p]
  have hFull : u9SevenPhaseTwentySevenPrefix q t r u++
      paddedScan G i 0 p 8=V++[16] := by
    change [5,11,10,15,1,6,6,5,8,(d+1)%10+(4+(d+u)/10)]++
      paddedScan G i 0 p 8=V++[16]
    exact hFixedScan.symm.trans hMap
  have hVLength : 10≤V.length := by
    have hh := congrArg (fun W : List Nat => W.length) hFull
    simp only [u9SevenPhaseTwentySevenPrefix,List.length_append,List.length_cons,
      List.length_nil,padded_scan_length,Nat.reduceAdd] at hh
    omega
  have hTake : V.take 10=u9SevenPhaseTwentySevenPrefix q t r u := by
    have hh := congrArg (fun W : List Nat => W.take 10) hFull
    rw [List.take_append_of_le_length hVLength] at hh
    simpa only [u9SevenPhaseTwentySevenPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  let S := V.drop 10
  have hWord : V=u9SevenPhaseTwentySevenPrefix q t r u++S :=
    (List.take_append_drop 10 V).symm.trans
      (congrArg (fun W : List Nat => W++S) hTake)
  have hTakeNine : V.take 9=[5,11,10,15,1,6,6,5,8] := by
    have hh := congrArg (fun W : List Nat => W.take 9) hWord
    simpa only [u9SevenPhaseTwentySevenPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh
  have hTargetDrop : (V++[16]).drop 10=S++[16] := by
    have hh := congrArg (fun W : List Nat => (W++[16]).drop 10) hWord
    simpa only [u9SevenPhaseTwentySevenPrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
  have hTail : paddedScan G i 0 p 8=S++[16] := by
    have hh := congrArg (fun W : List Nat => W.drop 10) hFull
    simpa only [u9SevenPhaseTwentySevenPrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,hTargetDrop] using hh
  have hFullBound : bounded (u9SevenPhaseTwentySevenPrefix q t r u++S) :=
    Eq.mp (congrArg (fun W : List Nat => bounded W) hWord) hV
  have hS : bounded S := fun a ha =>
    hFullBound a (List.mem_append.mpr (Or.inr ha))
  have hLength : S.length=R.length := by
    have hh := congrArg (fun W : List Nat => W.length) hTail
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hState : Terminal16State (S++[16,16]) b := by
    have hh := padded_terminal16_state G (S++[16]) i 0 p 8 b
      hG hi (by decide) (by decide) hBalance hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFrame : AlignedPaddedState R (S++[16]) 0 0 0 b 8 r :=
    { source_bounded := hR
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hr
      scan := ⟨i,p,hi,hBalance,hTail⟩ }
  exact ⟨S,hWord,rfl,hTakeNine,hS,hLength,hr,hu,hState,hFrame,hTail⟩

#print axioms phase26_u9_seven_ten_cell_complete_cut
end B581U9SevenPhaseTwentySixCut
end UniformCapLeftTailDynamics
