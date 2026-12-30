import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroTerminalTails

/-! The original zero-head8 scalar case is incompatible with a phase17
tail head at most7. The SAME transported C-tail state8 and its complete
phase14 map remain literal; both empty-tail cases are explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources
open B537Q11ZeroResidualTransport B537Q11ZeroTerminalTails
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ZeroEightSmallLateExclusion

theorem b537_zero_head_eight_small_phase17_impossible
    (R C T E : List Nat)
    (hHeads : B537ZeroResidualHeads R C T E)
    (hMaps : B537ZeroResidualTailMaps R C T E)
    (hTerminal : B537ZeroTransportedTerminalStates C T E)
    (hHead : R.headD 0=8)
    (hSmall : E.headD 0≤7) : False := by
  have hFixed : C.headD 0=7 ∧ exitCarry C.tail.reverse 0=0 ∧
      T.headD 0=5 ∧ exitCarry T.tail.reverse 1=0 := by
    have hCases := hHeads.2.2.2.2
    rcases hCases with h6|h7a|h7b|h8a|h8b <;> omega
  have hDState : Terminal16State (C.tail++[4,10]) 8 := by
    simpa only [hFixed.1,Nat.reduceAdd] using hTerminal.1
  have hFrame : AlignedPaddedState C.tail (T.tail++[16]) 0 0 0 6 8 0 := by
    simpa only [hFixed.2.1,hFixed.2.2.1,Nat.reduceAdd] using hMaps.2.1
  cases hDWord : C.tail with
  | nil =>
      have hh := (terminal16_head_bounds (C.tail++[4,10]) 8 hDState).1
      simp only [hDWord,List.nil_append,List.cons_append,List.headD_cons] at hh
      omega
  | cons d U =>
      cases hFWord : T.tail with
      | nil =>
          have hh := hFixed.2.2.2
          simp only [hFWord,List.reverse_nil,exitCarry] at hh
      | cons f V =>
          let s := exitCarry U.reverse 0
          have hDSource : (d+s)/10=0 := by
            simpa only [hDWord,List.reverse_cons,exit_append,exitCarry,s]
              using hFrame.source_reverse
          have hdLower : 8≤d+1 := by
            have hh := (terminal16_head_bounds (C.tail++[4,10]) 8 hDState).1
            simpa only [hDWord,List.cons_append,List.headD_cons] using hh
          let g := d%10+(d+s)%10
          let G := aligned U (d/10) 0
          have hAlign : aligned C.tail 0 0=g::G := by
            simp only [hDWord,aligned_cons,Nat.add_zero,g,G,s]
          have hg : 14≤g ∧ g≤18 := by dsimp only [g]; omega
          obtain ⟨i,p,hi,hBalance,hMap⟩ := hFrame.scan
          have hBalanceCell : p+i=6+(g+exitCarry G.reverse 0)/10 := by
            simpa only [hAlign,List.reverse_cons,exit_append,exitCarry] using hBalance
          have hHeadCell : (g+i)%10+p=f := by
            have hh := congrArg (fun W : List Nat => W.headD 0) hMap
            simpa only [hAlign,padded_scan_cons,hFWord,List.cons_append,
              List.headD_cons] using hh
          have hTarget : (f+exitCarry V.reverse 1)/10=0 := by
            simpa only [hFWord,List.reverse_cons,exit_append,exitCarry]
              using hFixed.2.2.2
          omega

#print axioms b537_zero_head_eight_small_phase17_impossible
end B537ZeroEightSmallLateExclusion
end UniformCapLeftTailDynamics
