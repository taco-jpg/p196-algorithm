import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Reinsert only the already-consumed final phase26 image cell.
This reuses the exact residual scan and does not replay the first nine cells.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwentySixPrependTerminalFive

theorem phase26_prepend_terminal_five
    (G S : List Nat) (d : Nat) (hd : d≤18) (hG : bounded G)
    (hTail : paddedScan G ((d+1)/10) 0
      ((d+exitCarry G.reverse 0)%10) 8=S++[16]) :
    Terminal16State
      ((((d+1)%10+(4+(d+exitCarry G.reverse 0)/10))::S)++[16,16]) 5 := by
  let k := (d+exitCarry G.reverse 0)/10
  let x := (d+1)%10+(4+k)
  have hFullBound : bounded (d::G) := by
    intro a ha
    rcases List.mem_cons.mp ha with he|hm
    · subst a
      exact hd
    · exact hG a hm
  have hReverse : exitCarry (d::G).reverse 0=k := by
    simp only [List.reverse_cons,exit_append,exitCarry,k]
  have hFull : paddedScan (d::G) 1 0 (4+k) 8=(x::S)++[16] := by
    rw [padded_scan_cons,hTail]
    rfl
  have hBalance : (4+k)+1=5+exitCarry (d::G).reverse 0 := by
    rw [hReverse]
    omega
  have hState := padded_terminal16_state (d::G) ((x::S)++[16])
    1 0 (4+k) 8 5 hFullBound (by decide) (by decide) (by decide)
    hBalance hFull.symm
  simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append]
    using hState

#print axioms phase26_prepend_terminal_five
end B581PhaseTwentySixPrependTerminalFive
end UniformCapLeftTailDynamics
