import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A terminal8 low0 source with reverse1=0 cannot scan through
outer1 and base at least5 to a word with any reverse inlet exiting0.
The reflected inlet, terminal coefficient and literal source suffix
remain arbitrary. This is used at the retained raw26 phase6 cut.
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
namespace TerminalEightLowZeroLargePadExclusion

theorem terminal_eight_low_zero_large_pad_reverse_zero_impossible
    (X P Y : List Nat) (j t p h : Nat) (hp : 5≤p)
    (hSource : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++P) 8)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse j) t=Y)
    (hTarget : exitCarry Y.reverse h=0) : False := by
  cases X with
  | nil => simp only [List.reverse_nil,exitCarry] at hSource
  | cons x A =>
    cases Y with
    | nil =>
      have hl := congrArg List.length hMap
      rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
      simp only [List.length_cons,List.length_nil] at hl
      omega
    | cons y V =>
      let s := exitCarry A.reverse 1
      have hLow : (x+s)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
      have hLower : 8≤x+1 := by
        have hb := (terminal16_head_bounds ((x::A)++P) 8 hTerminal).1
        simpa only [List.cons_append,List.headD_cons] using hb
      let g := x%10+(x+s)%10
      let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
        simp only [aligned_cons,Nat.add_zero,g,G,s]
      have hGRange : 14≤g ∧ g≤18 := by dsimp [g]; omega
      have hHead : (g+1)%10+(p+exitCarry (g::G).reverse j)=y := by
        have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
        simpa only [hAlign,padded_scan_cons,List.headD_cons] using he
      have hYLow : (y+exitCarry V.reverse h)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hTarget
      omega

#print axioms terminal_eight_low_zero_large_pad_reverse_zero_impossible
end TerminalEightLowZeroLargePadExclusion
end UniformCapLeftTailDynamics
