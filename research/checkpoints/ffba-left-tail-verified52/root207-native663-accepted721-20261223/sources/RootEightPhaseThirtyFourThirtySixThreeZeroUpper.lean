import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixPrefixBounds

/-! A terminal-bearing bound after the actual phase36 output prefix3,0.
Both normal steps retain the same source suffix and its true reflected
carry. No nonempty source or fixed-width premise is added. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourThirtySixThreeZeroUpper

theorem phase36_three_zero_following_upper
    (G D : List Nat) (hG : bounded G)
    (hcut : (3::0::D)++[4]=phase36Scan G 0 (3+exitCarry G.reverse 0)) :
    (D++[4]).headD 0≤10 := by
  have hstart : phase36Scan G 0 (3+exitCarry G.reverse 0)=3::0::(D++[4]) := by
    simpa only [List.cons_append] using hcut.symm
  obtain ⟨g,H,hGword,hH,hi,hTail,hState⟩ :=
    prefix36_normal_step G (0::(D++[4])) 0 (3+exitCarry G.reverse 0) 3 3
      hG (by decide) (by intro hn; cases hn)
      (by simp only [Nat.add_zero]) (by decide) (by decide) hstart
  have hDtarget : D++[4]≠[] := by
    intro hn
    have hlen := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hlen <;> omega
  obtain ⟨a,A,hHword,hA,hiA,hLast,hLastState⟩ :=
    prefix36_normal_step H (D++[4]) ((g+0)/10)
      ((g+exitCarry H.reverse 0)%10) 0 0 hH hi hDtarget
      hState (by decide) (by decide) hTail.symm
  have hUpper := prefix36_head_upper A ((a+(g+0)/10)/10)
    ((a+exitCarry A.reverse 0)%10) 0 hA hLastState
  simpa only [←hLast,Nat.reduceAdd] using hUpper

#print axioms phase36_three_zero_following_upper

end PhaseThirtyFourThirtySixThreeZeroUpper
end UniformCapLeftTailDynamics
