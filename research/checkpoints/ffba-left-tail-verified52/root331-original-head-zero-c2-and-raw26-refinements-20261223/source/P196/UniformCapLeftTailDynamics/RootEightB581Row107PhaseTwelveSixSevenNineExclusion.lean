import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The exact phase12 map cannot have source prefix6,7,9 with the
retained positive carry after9 and a positive complete target.
The original inlet is arbitrary; its balance determines the first two
outputs9,9, while the third output is at most6.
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
namespace B581Row107PhaseTwelveSixSevenNineExclusion

theorem phase12_six_seven_nine_positive_target_impossible
    (D R : List Nat)
    (hMap : AlignedPaddedState (6::7::9::D) (R++[4]) 0 1 0 6 2 0)
    (hDReverse : exitCarry D.reverse 1=1)
    (hR : bounded R)
    (hRReverse : exitCarry R.reverse 0=1) :
    False := by
  let G := aligned D 0 1
  have hImage : aligned (6::7::9::D) 0 1=12::15::9::G := by
    simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hDReverse,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,G]
  have hG : bounded G := by
    intro z hz
    apply hMap.image_bounded z
    rw [hImage]
    exact List.mem_cons_of_mem 12
      (List.mem_cons_of_mem 15 (List.mem_cons_of_mem 9 hz))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  let v := (9+u)/10
  have hv : v≤1 := by dsimp only [v]; omega
  have hNineReverse : exitCarry (9::G).reverse 0=v := by
    simp only [List.reverse_cons,exit_append,exitCarry,v,u]
  have hFifteenDiv : (15+v)/10=1 := by omega
  have hFifteenReverse : exitCarry (15::9::G).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (15+exitCarry (9::G).reverse 0)/10=1
    rw [hNineReverse]
    exact hFifteenDiv
  have hFullReverse : exitCarry (aligned (6::7::9::D) 0 1).reverse 0=1 := by
    rw [hImage,List.reverse_cons,exit_append]
    change (12+exitCarry (15::9::G).reverse 0)/10=1
    rw [hFifteenReverse]
    decide
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
  have hBalanceSeven : p+i=7 := by
    simpa only [hFullReverse,Nat.reduceAdd] using hBalance
  have hFirstDiv : (12+i)/10=1 := by omega
  have hFirstHead : (12+i)%10+p=9 := by omega
  have hFifteenMod : (15+v)%10=5+v := by omega
  let T := paddedScan G 1 0 ((9+u)%10) 2
  have hPrefix : 9::9::(5+v)::T=R++[4] := by
    simpa only [hImage,padded_scan_cons,hFifteenReverse,hNineReverse,
      hFirstDiv,hFirstHead,hFifteenMod,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.zero_add,T,u] using hScan
  have hRFull : bounded (R++[4]) := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hR z hz
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      subst z
      decide
  have hT : bounded T := by
    intro z hz
    apply hRFull z
    rw [←hPrefix]
    exact List.mem_cons_of_mem 9
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem (5+v) hz))
  have hTBit : exitCarry T.reverse 0≤1 :=
    exit_bound T.reverse 0 (by decide)
      (fun z hz => hT z (List.mem_reverse.mp hz))
  have hRFullReverse : exitCarry (R++[4]).reverse 0=1 := by
    rw [List.reverse_append,exit_append]
    change exitCarry R.reverse 0=1
    exact hRReverse
  have hCell : (9+(9+(5+v+exitCarry T.reverse 0)/10)/10)/10=1 := by
    have hh := (congrArg (fun W : List Nat => exitCarry W.reverse 0) hPrefix).trans
      hRFullReverse
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  omega

end B581Row107PhaseTwelveSixSevenNineExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseTwelveSixSevenNineExclusion.phase12_six_seven_nine_positive_target_impossible
