import P196.UniformCapLeftTailDynamics.RootEightB537LateZeroPhaseTwentySixTwentyEight

/-! Exact original second-late phase26 remainder. The physical eighth
source cell8 produces the distinct outer inlet1/base6 map. The following
state7 obstruction keeps the original source suffix arbitrary.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537LateZeroPrefixAlgebra
open B537LateZeroPhaseTwentySixTwentyEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537SecondLatePhaseTwentySix

theorem b537_second_phase26_complete_residual
    (X Y : List Nat)
    (hX : bounded X) (hY : bounded Y)
    (hImage : bounded (aligned X 0 0))
    (hX8 : X.take 8=b537ZeroXPrefix 8)
    (hY8 : Y.take 8=b537ZeroTPrefix)
    (hMap : paddedScan (aligned X 0 0) 0 0 0 8=Y++[16]) :
    bounded (X.drop 8) ∧ bounded (aligned (X.drop 8) 0 0) ∧
      bounded (Y.drop 8) ∧ exitCarry (X.drop 8).reverse 0=0 ∧
      paddedScan (aligned (X.drop 8) 0 0) 1 0
        (6+exitCarry (aligned (X.drop 8) 0 0).reverse 0) 8=Y.drop 8++[16] := by
  let A := X.drop 8
  let T := Y.drop 8
  let G := aligned A 0 0
  have hXWord : X=b537ZeroXPrefix 8++A := by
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
  have hForward : exitCarry (b537ZeroXPrefix 8) 0=0 := rfl
  have hFixed : aligned (b537ZeroXPrefix 8) 0 q=
      [15,5,5,9,11,4,2,16+q] := by
    have hBits : q=0 ∨ q=1 := by omega
    rcases hBits with h0|h1
    · simpa only [h0,Nat.add_zero] using
        (rfl : aligned (b537ZeroXPrefix 8) 0 0=[15,5,5,9,11,4,2,16])
    · simpa only [h1,Nat.reduceAdd] using
        (rfl : aligned (b537ZeroXPrefix 8) 0 1=[15,5,5,9,11,4,2,17])
  have hAlign : aligned X 0 0=[15,5,5,9,11,4,2,16+q]++G := by
    rw [hXWord,aligned_append,hForward]
    change aligned (b537ZeroXPrefix 8) 0 q++G=
      [15,5,5,9,11,4,2,16+q]++G
    rw [hFixed]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hAlign]; exact List.mem_append.mpr (Or.inr ha))
  have hu : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hExpansion : paddedScan ([15,5,5,9,11,4,2,16+q]++G) 0 0 0 8=
      [5,11,10,15,1,6,6,9+q]++
        paddedScan G 1 0 (6+q+exitCarry G.reverse 0) 8 := by
    have hQ : q=0 ∨ q=1 := by omega
    have hU : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    rcases hQ with hQ|hQ <;> rcases hU with hU|hU <;>
      simp only [hQ,List.cons_append,List.nil_append,padded_scan_cons,
        List.reverse_cons,List.reverse_append,List.reverse_nil,
        List.singleton_append,exit_append,exitCarry,hU,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
  have hFull : [5,11,10,15,1,6,6,9+q]++
      paddedScan G 1 0 (6+q+exitCarry G.reverse 0) 8=
      b537ZeroTPrefix++(T++[16]) := by
    have hh := hMap
    rw [hAlign,hExpansion,hYWord,List.append_assoc] at hh
    exact hh
  have hqZero : q=0 := by
    have hh := congrArg (fun W : List Nat => (W.drop 7).headD 0) hFull
    simp only [b537ZeroTPrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,List.headD_cons] at hh
    omega
  have hTail : paddedScan G 1 0 (6+exitCarry G.reverse 0) 8=T++[16] := by
    have hh := hFull
    rw [hqZero] at hh
    have hh' : b537ZeroTPrefix++paddedScan G 1 0
        (6+exitCarry G.reverse 0) 8=b537ZeroTPrefix++(T++[16]) := by
      simpa only [b537ZeroTPrefix,Nat.add_zero] using hh
    exact List.append_cancel_left hh'
  exact ⟨hA,hG,hT,hqZero,hTail⟩

theorem terminal_seven_low_zero_base_six_impossible
    (X P Y : List Nat)
    (hState : Terminal16State (X++P) 7)
    (hSource : exitCarry X.reverse 0=0)
    (hTarget : exitCarry Y.reverse 1=0)
    (hMap : paddedScan (aligned X 0 0) 1 0
      (6+exitCarry (aligned X 0 0).reverse 0) 8=Y++[16]) : False := by
  have hYNe : Y≠[] := by
    intro hn
    simp only [hn,List.reverse_nil,exitCarry] at hTarget
    omega
  obtain ⟨y,V,hYWord⟩ : ∃ y V, Y=y::V := by
    cases Y with
    | nil => exact False.elim (hYNe rfl)
    | cons y V => exact ⟨y,V,rfl⟩
  cases X with
  | nil =>
      have hh := congrArg List.length hMap
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
        at hh
      simp only [hYWord,List.length_append,List.length_cons,List.length_nil] at hh
      omega
  | cons x A =>
      let s := exitCarry A.reverse 0
      have hSourceCell : (x+s)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
      have hLower : 7≤x+1 := by
        have hh := (terminal16_head_bounds ((x::A)++P) 7 hState).1
        simpa only [List.cons_append,List.headD_cons] using hh
      let g := x%10+(x+s)%10
      let G := aligned A (x/10) 0
      have hAlign : aligned (x::A) 0 0=g::G := by
        simp only [aligned_cons,Nat.add_zero,g,G,s]
      have hg : 12≤g ∧ g≤18 := by
        dsimp only [g]
        omega
      have hHead : (g+1)%10+(6+(g+exitCarry G.reverse 0)/10)=y := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hMap
        rw [hAlign,padded_scan_cons] at hh
        simpa only [hAlign,hYWord,List.cons_append,List.headD_cons,
          List.reverse_cons,exit_append,exitCarry] using hh
      have hTargetCell : (y+exitCarry V.reverse 1)/10=0 := by
        simpa only [hYWord,List.reverse_cons,exit_append,exitCarry] using hTarget
      omega

#print axioms b537_second_phase26_complete_residual
#print axioms terminal_seven_low_zero_base_six_impossible
end B537SecondLatePhaseTwentySix
end UniformCapLeftTailDynamics
