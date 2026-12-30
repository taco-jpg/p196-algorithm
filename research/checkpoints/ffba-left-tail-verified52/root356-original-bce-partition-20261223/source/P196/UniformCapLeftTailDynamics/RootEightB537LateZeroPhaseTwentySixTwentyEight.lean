import P196.UniformCapLeftTailDynamics.RootEightB537LateZeroPrefixAlgebra

/-! Complete phase26 and phase28 residuals for the first B537 late0
correlation. The original phase26 fixed pad0 is retained until the
physical eight-cell cut. Both source ports are derived from the SAME
target prefixes; the image ports and unbounded suffixes stay separate.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537LateZeroPrefixAlgebra
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537LateZeroPhaseTwentySixTwentyEight

def b537ZeroTPrefix : List Nat := [5,11,10,15,1,6,6,9]

structure FirstPhase26Data (X Y : List Nat) : Prop where
  source_bounded : bounded (X.drop 8)
  image_bounded : bounded (aligned (X.drop 8) 0 0)
  target_bounded : bounded (Y.drop 8)
  source_reverse_one : exitCarry (X.drop 8).reverse 0=1
  source_nonempty : X.drop 8≠[]
  same_length : (Y.drop 8).length=(X.drop 8).length
  terminal : Terminal16State (Y.drop 8++[16,16]) 7
  frame : AlignedPaddedState (X.drop 8) (Y.drop 8++[16]) 0 0 0 7 8 1
  scan : paddedScan (aligned (X.drop 8) 0 0) 0 0
    (7+exitCarry (aligned (X.drop 8) 0 0).reverse 0) 8=Y.drop 8++[16]

structure FirstPhase28Data (Y R : List Nat) : Prop where
  source_bounded : bounded (Y.drop 8)
  image_bounded : bounded (aligned (Y.drop 8) 0 1)
  source_reverse_zero : exitCarry (Y.drop 8).reverse 1=0
  source_nonempty : Y.drop 8≠[]
  same_length : R.length=(Y.drop 8).length
  terminal : Terminal16State (R++[10,13]) 9
  frame : AlignedPaddedState (Y.drop 8) (R++[10]) 0 1 1 9 4 0
  scan : paddedScan (aligned (Y.drop 8) 0 1) 1 1
    (8+exitCarry (aligned (Y.drop 8) 0 1).reverse 1) 4=R++[10]

theorem b537_first_phase26_complete_residual
    (X Y : List Nat)
    (hX : bounded X) (hY : bounded Y)
    (hImage : bounded (aligned X 0 0))
    (hX8 : X.take 8=b537ZeroXPrefix 3)
    (hY8 : Y.take 8=b537ZeroTPrefix)
    (hMap : paddedScan (aligned X 0 0) 0 0 0 8=Y++[16]) :
    FirstPhase26Data X Y := by
  let A := X.drop 8
  let T := Y.drop 8
  let G := aligned A 0 0
  have hXWord : X=b537ZeroXPrefix 3++A := by
    simpa only [hX8,A] using (List.take_append_drop 8 X).symm
  have hYWord : Y=b537ZeroTPrefix++T := by
    simpa only [hY8,T] using (List.take_append_drop 8 Y).symm
  have hA : bounded A := fun a ha => hX a
    (by rw [hXWord]; exact List.mem_append.mpr (Or.inr ha))
  have hT : bounded T := fun a ha => hY a
    (by rw [hYWord]; exact List.mem_append.mpr (Or.inr ha))
  let q := exitCarry A.reverse 0
  have hq : q≤1 := exit_bound A.reverse 0 (by decide)
    (fun a ha => hA a (List.mem_reverse.mp ha))
  have hForward : exitCarry (b537ZeroXPrefix 3) 0=0 := by rfl
  have hFixed : aligned (b537ZeroXPrefix 3) 0 q=
      [15,5,5,9,11,4,2,6+q] := by
    have hBits : q=0 ∨ q=1 := by omega
    rcases hBits with h0|h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  have hAlign : aligned X 0 0=[15,5,5,9,11,4,2,6+q]++G := by
    rw [hXWord,aligned_append,hForward]
    change aligned (b537ZeroXPrefix 3) 0 q++G=
      [15,5,5,9,11,4,2,6+q]++G
    rw [hFixed]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hAlign]; exact List.mem_append.mpr (Or.inr ha))
  have hu : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hExpansion : paddedScan ([15,5,5,9,11,4,2,6+q]++G) 0 0 0 8=
      [5,11,10,15,1,6,6,8+q]++
        paddedScan G 0 0 (6+q+exitCarry G.reverse 0) 8 := by
    have hQ : q=0 ∨ q=1 := by omega
    have hU : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    rcases hQ with hQ|hQ <;> rcases hU with hU|hU <;>
      simp only [hQ,List.cons_append,List.nil_append,padded_scan_cons,
        List.reverse_cons,List.reverse_append,List.reverse_nil,
        List.singleton_append,exit_append,exitCarry,hU,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hFull : [5,11,10,15,1,6,6,8+q]++
      paddedScan G 0 0 (6+q+exitCarry G.reverse 0) 8=
      b537ZeroTPrefix++(T++[16]) := by
    have hh := hMap
    rw [hAlign,hExpansion,hYWord,List.append_assoc] at hh
    exact hh
  have hqOne : q=1 := by
    have hh := congrArg (fun W : List Nat => (W.drop 7).headD 0) hFull
    simp only [b537ZeroTPrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,List.headD_cons] at hh
    omega
  have hTail : paddedScan G 0 0 (7+exitCarry G.reverse 0) 8=T++[16] := by
    have hh := hFull
    rw [hqOne] at hh
    have hh' : b537ZeroTPrefix++paddedScan G 0 0
        (7+exitCarry G.reverse 0) 8=b537ZeroTPrefix++(T++[16]) := by
      simpa only [b537ZeroTPrefix,Nat.reduceAdd] using hh
    exact List.append_cancel_left hh'
  have hANe : A≠[] := by
    intro hn
    have hh : exitCarry A.reverse 0=1 := hqOne
    rw [hn] at hh
    change (0 : Nat)=1 at hh
    omega
  have hLength : T.length=A.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hState : Terminal16State (T++[16,16]) 7 := by
    have hh := padded_terminal16_state G (T++[16]) 0 0
      (7+exitCarry G.reverse 0) 8 7 hG (by decide) (by decide) (by decide)
      (by omega) hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFrame : AlignedPaddedState A (T++[16]) 0 0 0 7 8 1 :=
    { source_bounded := hA
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hqOne
      source_reverse_bit := by decide
      scan := ⟨0,7+exitCarry G.reverse 0,by decide,by dsimp only [G]; omega,hTail⟩ }
  exact
    { source_bounded := hA
      image_bounded := hG
      target_bounded := hT
      source_reverse_one := hqOne
      source_nonempty := hANe
      same_length := hLength
      terminal := hState
      frame := hFrame
      scan := hTail }

theorem b537_first_phase28_complete_residual
    (Y R : List Nat)
    (hY : bounded Y)
    (hImage : bounded (aligned Y 1 1))
    (hY8 : Y.take 8=b537ZeroTPrefix)
    (hMap : paddedScan (aligned Y 1 1) 0 1
      (7+exitCarry (aligned Y 1 1).reverse 1) 4=
      ([10,6,5,4,5,6,6,12]++R)++[10]) :
    FirstPhase28Data Y R := by
  let T := Y.drop 8
  let G := aligned T 0 1
  have hYWord : Y=b537ZeroTPrefix++T := by
    simpa only [hY8,T] using (List.take_append_drop 8 Y).symm
  have hT : bounded T := fun a ha => hY a
    (by rw [hYWord]; exact List.mem_append.mpr (Or.inr ha))
  let w := exitCarry T.reverse 1
  have hw : w≤1 := exit_bound T.reverse 1 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hForward : exitCarry b537ZeroTPrefix 1=0 := by rfl
  have hGeneral : aligned Y 1 1=aligned b537ZeroTPrefix 1 w++G := by
    rw [hYWord,aligned_append,hForward]
    rfl
  have hG : bounded G := fun a ha => hImage a
    (by rw [hGeneral]; exact List.mem_append.mpr (Or.inr ha))
  have hu : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hwZero : w=0 := by
    by_cases hz : w=0
    · exact hz
    · have hwOne : w=1 := by omega
      have hFixed : aligned b537ZeroTPrefix 1 w=[12,3,2,11,3,12,13,9] := by
        rw [hwOne]
        rfl
      have hBad := congrArg (fun W : List Nat => (W.drop 6).headD 0) hMap
      rw [hGeneral,hFixed] at hBad
      have hU : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
      rcases hU with hPort|hPort <;>
        simp only [List.cons_append,List.nil_append,padded_scan_cons,
          List.reverse_cons,List.reverse_append,List.reverse_nil,
          List.singleton_append,exit_append,exitCarry,hPort,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
          List.drop_succ_cons,List.drop_zero,List.headD_cons] at hBad <;> omega
  have hFixed : aligned b537ZeroTPrefix 1 w=[12,3,2,11,3,12,12,18] := by
    rw [hwZero]
    rfl
  have hExpansion :
      paddedScan ([12,3,2,11,3,12,12,18]++G) 0 1
        (7+exitCarry ([12,3,2,11,3,12,12,18]++G).reverse 1) 4=
      [10,6,5,4,5,6,6,12]++
        paddedScan G 1 1 (8+exitCarry G.reverse 1) 4 := by
    have hU : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    rcases hU with hPort|hPort <;>
      simp only [List.cons_append,List.nil_append,padded_scan_cons,
        List.reverse_cons,List.reverse_append,List.reverse_nil,
        List.singleton_append,exit_append,exitCarry,hPort,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hTail : paddedScan G 1 1 (8+exitCarry G.reverse 1) 4=R++[10] := by
    have hh := hMap
    rw [hGeneral,hFixed,hExpansion,List.append_assoc] at hh
    exact List.append_cancel_left hh
  have hTNe : T≠[] := by
    intro hn
    have hh : exitCarry T.reverse 1=0 := hwZero
    rw [hn] at hh
    change (1 : Nat)=0 at hh
    omega
  have hLength : R.length=T.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hState : Terminal16State (R++[10,13]) 9 := by
    have hh := padded_terminal16_state G (R++[10]) 1 1
      (8+exitCarry G.reverse 1) 4 9 hG (by decide) (by decide) (by decide)
      (by omega) hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFrame : AlignedPaddedState T (R++[10]) 0 1 1 9 4 0 :=
    { source_bounded := hT
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hwZero
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry G.reverse 1,by decide,by dsimp only [G]; omega,hTail⟩ }
  exact
    { source_bounded := hT
      image_bounded := hG
      source_reverse_zero := hwZero
      source_nonempty := hTNe
      same_length := hLength
      terminal := hState
      frame := hFrame
      scan := hTail }

#print axioms b537_first_phase26_complete_residual
#print axioms b537_first_phase28_complete_residual
end B537LateZeroPhaseTwentySixTwentyEight
end UniformCapLeftTailDynamics
