import P196.UniformCapLeftTailDynamics.RootEightZeroStatePositiveReverseScan

/-! Arbitrary-length exclusion of the raw3 head7/positive-tail branch.
The complete phase12 map and [10,13,16] border remain literal.
This version reuses the shared B537/B581 zero-state obstruction.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling ZeroStatePositiveReverseScan
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawThreeMiddleExclusion

theorem raw_three_seven_reverse_one_impossible
    (R C : List Nat) (hR : bounded R) (hC : bounded C)
    (hH : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 1 1))
    (hState : Terminal16State (R++[10,13]) 7)
    (hHead : R.headD 0=7)
    (hRTail : exitCarry R.tail.reverse 1=1)
    (hCTail : exitCarry C.tail.reverse 0=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0 0 0 2=C++[4]) :
    False := by
  cases R with
  | nil => simp at hHead
  | cons a A =>
    have ha7 : a=7 := by simpa only [List.headD_cons] using hHead
    subst a
    have hA : bounded A := fun x hx => hR x (List.mem_cons_of_mem 7 hx)
    have hAr : exitCarry A.reverse 1=1 := by
      simpa only [List.tail_cons] using hRTail
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
    have hHForm :
        N152CarrySeparation.NeutralRunInverse.aligned (7::A) 1 1=16::G := by
      simpa only [hAr,G,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using
        aligned_cons 7 A 1 1
    have hG : bounded G := by
      intro x hx
      apply hH x
      rw [hHForm]
      exact List.mem_cons_of_mem 16 hx
    have hGr : exitCarry G.reverse 0≤1 :=
      exit_bound G.reverse 0 (by decide)
        (fun x hx => hG x (List.mem_reverse.mp hx))
    have hPad : (16+exitCarry G.reverse 0)%10=6+exitCarry G.reverse 0 := by omega
    have hMap' :
        6::paddedScan G 1 0 (6+exitCarry G.reverse 0) 2=C++[4] := by
      simpa only [hHForm,padded_scan_cons,Nat.reduceAdd,Nat.reduceMod,
        Nat.reduceDiv,Nat.add_zero,hPad] using hMap
    cases C with
    | nil =>
      have hh := congrArg (fun L : List Nat => L.headD 0) hMap'
      simp only [List.nil_append,List.headD_cons] at hh
      omega
    | cons c D =>
      have hCut :
          paddedScan G 1 0 (6+exitCarry G.reverse 0) 2=D++[4] :=
        (List.cons.inj hMap').2
      have hD : bounded D := fun x hx => hC x (List.mem_cons_of_mem c hx)
      have hDr : exitCarry D.reverse 0=1 := by
        simpa only [List.tail_cons] using hCTail
      have hWhole : Terminal16State (7::(A++[10,13])) 7 := by
        simpa only [List.cons_append] using hState
      have hAState : Terminal16State (A++[10,13]) 0 := by
        simpa only [Nat.sub_self] using
          terminal16_normal_step (A++[10,13]) 7 7 hWhole (by decide) (by decide)
      have hAne : A≠[] := by
        intro hz
        have hh := congrArg (fun L : List Nat => L.getLastD 0) hCut
        simp [hz,G,N152CarrySeparation.NeutralRunInverse.aligned,
          paddedScan,digits,exitCarry,List.getLastD_concat] at hh
      have hDne : D≠[] := by
        intro hz
        simp only [hz,List.reverse_nil,exitCarry] at hDr
      exact terminal_zero_positive_reverse_padded_impossible
        A D [10,13] [4] 0 0 6 2 hA hD hG hAne hDne
        (by decide) (by decide) (by decide) hAState hAr hDr hCut

#print axioms raw_three_seven_reverse_one_impossible
end B537RawThreeMiddleExclusion
end UniformCapLeftTailDynamics
