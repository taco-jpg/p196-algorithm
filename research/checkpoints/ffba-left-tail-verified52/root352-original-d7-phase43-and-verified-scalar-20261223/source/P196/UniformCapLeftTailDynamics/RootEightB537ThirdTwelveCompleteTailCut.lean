import P196.UniformCapLeftTailDynamics.RootEightB537ThirdTwelveTailSmall

/-! Complete12/9/5-cell peeling gives target head6 and following head≤7.
The literal source pad[10,13] and target pad16 are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537ThirdTwelveTailSmall
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdTwelveCompleteTailCut

theorem third_twelve_complete_maps_target_bounds
    (A D K R : List Nat)
    (hL : bounded (12::A))
    (hLImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (12::A) 0 1))
    (hAr : exitCarry A.reverse 1=1)
    (hLTerminal : Terminal16State ((12::A)++[10,13]) 10)
    (hMapL : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (12::A) 0 1) 1 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (12::A) 0 1).reverse 0) 2=9::D)
    (hT : bounded (9::D))
    (hTImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (9::D) 1 0))
    (hDr : exitCarry D.reverse 0=1)
    (hMapT : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (9::D) 1 0) 0 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (9::D) 1 0).reverse 0) 8=
          (5::K)++[16])
    (hJ : bounded (5::K))
    (hJImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (5::K) 1 1))
    (hMapJ : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::K) 1 1) 0 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (5::K) 1 1).reverse 1) 4=R) :
    exitCarry K.reverse 1=0 ∧ R.headD 0=6 ∧ R.tail.headD 0≤7 := by
  have hA : bounded A := fun q hq => hL q (List.mem_cons_of_mem 12 hq)
  have hD : bounded D := fun q hq => hT q (List.mem_cons_of_mem 9 hq)
  have hK : bounded K := fun q hq => hJ q (List.mem_cons_of_mem 5 hq)
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
  let H := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
  have hAlignL :
      N152CarrySeparation.NeutralRunInverse.aligned (12::A) 0 1=5::G := by
    simp only [aligned_cons,hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hAlignT :
      N152CarrySeparation.NeutralRunInverse.aligned (9::D) 1 0=0::H := by
    simp only [aligned_cons,hDr,H,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun q hq => hLImage q
    (by rw [hAlignL]; exact List.mem_cons_of_mem 5 hq)
  have hH : bounded H := fun q hq => hTImage q
    (by rw [hAlignT]; exact List.mem_cons_of_mem 0 hq)
  let u := exitCarry G.reverse 0
  let w := exitCarry H.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun q hq => hG q (List.mem_reverse.mp hq))
  have hw : w≤1 := exit_bound H.reverse 0 (by decide)
    (fun q hq => hH q (List.mem_reverse.mp hq))
  have hPadA : (5+u)%10=5+u := by omega
  have hPadD : w%10=w := by omega
  have hMapA : paddedScan G 0 0 (5+u) 2=D := by
    have he := congrArg List.tail hMapL
    simpa only [hAlignL,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hPadA,u] using he
  have hMapD : paddedScan H 0 0 w 8=K++[16] := by
    have he := congrArg List.tail hMapT
    simpa only [hAlignT,padded_scan_cons,List.cons_append,List.tail_cons,
      Nat.add_zero,Nat.zero_add,Nat.reduceDiv,hPadD,w] using he
  have hATerminal : Terminal16State (A++[10,13]) 2 := by
    have hTwelve : Terminal16State (12::(A++[10,13])) 10 := by
      simpa only [List.cons_append] using hLTerminal
    exact terminal16_normal_step (A++[10,13]) 10 12 hTwelve (by decide) (by decide)
  have hSmall := third_twelve_two_map_small_target
    A D K hA hG hAr hATerminal hMapA hD hH hDr hMapD hK
  have hKr := hSmall.2.2
  let I := N152CarrySeparation.NeutralRunInverse.aligned K 0 1
  have hAlignJ :
      N152CarrySeparation.NeutralRunInverse.aligned (5::K) 1 1=11::I := by
    simp only [aligned_cons,hKr,I,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hI : bounded I := fun q hq => hJImage q
    (by rw [hAlignJ]; exact List.mem_cons_of_mem 11 hq)
  let k := exitCarry I.reverse 1
  have hk : k≤1 := exit_bound I.reverse 1 (by decide)
    (fun q hq => hI q (List.mem_reverse.mp hq))
  have hRHead : R.headD 0=6 := by
    have hFirst : 11%10+(4+(11+k)/10)=R.headD 0 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMapJ
      simpa only [hAlignJ,padded_scan_cons,Nat.add_zero,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,k] using he
    omega
  have hPadK : (11+k)%10=1+k := by omega
  have hMapK : paddedScan I 1 1 (1+k) 4=R.tail := by
    have he := congrArg List.tail hMapJ
    simpa only [hAlignJ,padded_scan_cons,List.tail_cons,Nat.add_zero,
      Nat.reduceDiv,hPadK,k] using he
  exact ⟨hKr,hRHead,third_twelve_small_source_scan_head_bound
    K R.tail hSmall.1 hSmall.2.1 hK hI hMapK⟩

#print axioms third_twelve_complete_maps_target_bounds
end B537ThirdTwelveCompleteTailCut
end UniformCapLeftTailDynamics
