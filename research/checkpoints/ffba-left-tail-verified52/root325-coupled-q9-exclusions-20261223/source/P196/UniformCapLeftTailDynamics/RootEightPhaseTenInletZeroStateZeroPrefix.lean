import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Complete phase10 map with inlet zero, terminal state zero, and actual
opposite source/target reverse ports. The complete suffix [16,16] is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTenInletZeroStateZeroPrefix

theorem complete_state_zero_inlet_zero_prefix
    (X Y : List Nat) (p : Nat) (hp : 1≤p)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hTerminal : Terminal16State (X++[16,16]) 0)
    (hSourceReverse : exitCarry X.reverse 1=1)
    (hTargetReverse : exitCarry Y.reverse 1=0)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 0 1
      (p+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
      Y++[10]) :
    ∃ A D, X=10::A ∧ Y=p::D ∧ exitCarry A.reverse 1=0 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
        0 1 (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
        D++[10] := by
  have hYne : Y≠[] := by
    intro hy
    have hc : (1:Nat)=0 := by
      simpa only [hy,List.reverse_nil,exitCarry] using hTargetReverse
    omega
  obtain ⟨y,D,hY⟩ : ∃ y D, Y=y::D := by
    cases Y with
    | nil => exact False.elim (hYne rfl)
    | cons y D => exact ⟨y,D,rfl⟩
  have hYReverse :
      (y+exitCarry D.reverse 1)/10=0 := by
    simpa only [hY,List.reverse_cons,exit_append,exitCarry] using hTargetReverse
  have hyNine : y≤9 := by omega
  cases X with
  | nil =>
    have hh := (terminal16_head_bounds ([]++[16,16]) 0 hTerminal).2
    simp only [List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
    omega
  | cons x A =>
    have hA : bounded A := fun z hz => hX z (List.mem_cons_of_mem x hz)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun z hz => hA z (List.mem_reverse.mp hz))
    have hxTen : x≤10 := by
      have hh := (terminal16_head_bounds ((x::A)++[16,16]) 0 hTerminal).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have hCarry : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSourceReverse
    have hCases : (x=9 ∧ s=1) ∨ x=10 := by omega
    rcases hCases with ⟨hxNine,hsOne⟩ | hxTenEq
    · have hSOne : exitCarry A.reverse 1=1 := hsOne
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=9::G := by
        simp only [aligned_cons,hxNine,hSOne,G,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      have hHead := congrArg (fun L : List Nat => L.headD 0) hMap
      simp only [hAlign,padded_scan_cons,hY,List.cons_append,List.headD_cons,
        Nat.reduceAdd,Nat.reduceMod] at hHead
      omega
    · have hsZero : s=0 := by
        by_contra hn
        have hsOne : s=1 := by omega
        have hTail : bounded (A++[16,16]) := by
          intro z hz
          rcases List.mem_append.mp hz with hz|hz
          · exact hA z hz
          · have hzSixteen : z=16 := by
              simpa only [List.mem_cons,List.mem_singleton,or_self] using hz
            rw [hzSixteen]
            decide
        have hTerminalTen : Terminal16State ((0+10)::(A++[16,16])) 0 := by
          simpa only [hxTenEq,List.cons_append,Nat.reduceAdd] using hTerminal
        have hTailReverse : exitCarry (A++[16,16]).reverse 1=1 := by
          rw [BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one]
          exact hsOne
        exact terminal16_excess_reverse_impossible
          (A++[16,16]) 0 hTerminalTen hTail hTailReverse
      have hSZero : exitCarry A.reverse 1=0 := hsZero
      let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=0::G := by
        simp only [aligned_cons,hxTenEq,hSZero,G,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero]
      have hG : bounded G := fun z hz => hImage z
        (by rw [hAlign]; exact List.mem_cons_of_mem 0 hz)
      have hu : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
        (fun z hz => hG z (List.mem_reverse.mp hz))
      have hDiv : exitCarry G.reverse 1/10=0 := by omega
      have hMod : exitCarry G.reverse 1%10=exitCarry G.reverse 1 := by omega
      have hScan :
          p::paddedScan G 0 1 (exitCarry G.reverse 1) 4=y::(D++[10]) := by
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,Nat.zero_add,Nat.add_zero,hDiv,hMod,Nat.reduceDiv,
          Nat.reduceMod,hY,List.cons_append] using hMap
      have hHead : p=y := (List.cons.inj hScan).1
      refine ⟨A,D,?_,?_,hsZero,?_⟩
      · simp only [hxTenEq]
      · simpa only [←hHead] using hY
      · exact (List.cons.inj hScan).2

end PhaseTenInletZeroStateZeroPrefix
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseTenInletZeroStateZeroPrefix.complete_state_zero_inlet_zero_prefix
