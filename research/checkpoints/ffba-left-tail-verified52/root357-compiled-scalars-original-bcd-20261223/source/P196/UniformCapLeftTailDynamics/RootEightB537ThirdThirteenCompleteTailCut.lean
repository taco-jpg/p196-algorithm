import P196.UniformCapLeftTailDynamics.RootEightB537ThirdThirteenTailHeadNine

/-! Strip the actual13/10/6 cells from the same three complete maps.
The new suffix maps retain both fixed terminal boundaries16 and10.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537ThirdThirteenTailHeadNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ThirdThirteenCompleteTailCut

theorem third_thirteen_complete_maps_force_tail_nine
    (A D K R : List Nat)
    (hL : bounded (13::A))
    (hLImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (13::A) 0 1))
    (hAr : exitCarry A.reverse 1=0)
    (hLTerminal : Terminal16State ((13::A)++[10,13]) 10)
    (hMapL : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (13::A) 0 1) 1 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (13::A) 0 1).reverse 0) 2=10::D)
    (hT : bounded (10::D))
    (hTImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (10::D) 1 0))
    (hDr : exitCarry D.reverse 0=0)
    (hMapT : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (10::D) 1 0) 0 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (10::D) 1 0).reverse 0) 8=
          (6::K)++[16])
    (hJ : bounded (6::K))
    (hJImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (6::K) 1 1))
    (hKr : exitCarry K.reverse 1=0)
    (hMapJ : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (6::K) 1 1) 0 1
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (6::K) 1 1).reverse 1) 4=8::R)
    (hRr : exitCarry R.reverse 1=0) :
    R.headD 0=9 := by
  have hA : bounded A := fun q hq => hL q (List.mem_cons_of_mem 13 hq)
  have hD : bounded D := fun q hq => hT q (List.mem_cons_of_mem 10 hq)
  have hK : bounded K := fun q hq => hJ q (List.mem_cons_of_mem 6 hq)
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
  let H := N152CarrySeparation.NeutralRunInverse.aligned D 1 0
  let I := N152CarrySeparation.NeutralRunInverse.aligned K 0 1
  have hAlignL :
      N152CarrySeparation.NeutralRunInverse.aligned (13::A) 0 1=6::G := by
    simp only [aligned_cons,hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hAlignT :
      N152CarrySeparation.NeutralRunInverse.aligned (10::D) 1 0=1::H := by
    simp only [aligned_cons,hDr,H,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hAlignJ :
      N152CarrySeparation.NeutralRunInverse.aligned (6::K) 1 1=13::I := by
    simp only [aligned_cons,hKr,I,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hG : bounded G := fun q hq => hLImage q
    (by rw [hAlignL]; exact List.mem_cons_of_mem 6 hq)
  have hH : bounded H := fun q hq => hTImage q
    (by rw [hAlignT]; exact List.mem_cons_of_mem 1 hq)
  have hI : bounded I := fun q hq => hJImage q
    (by rw [hAlignJ]; exact List.mem_cons_of_mem 13 hq)
  let u := exitCarry G.reverse 0
  let w := exitCarry H.reverse 0
  let k := exitCarry I.reverse 1
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun q hq => hG q (List.mem_reverse.mp hq))
  have hw : w≤1 := exit_bound H.reverse 0 (by decide)
    (fun q hq => hH q (List.mem_reverse.mp hq))
  have hk : k≤1 := exit_bound I.reverse 1 (by decide)
    (fun q hq => hI q (List.mem_reverse.mp hq))
  have hPadA : (6+u)%10=6+u := by omega
  have hPadD : (1+w)%10=1+w := by omega
  have hPadK : (13+k)%10=3+k := by omega
  have hMapA : paddedScan G 0 0 (6+u) 2=D := by
    have he := congrArg List.tail hMapL
    simpa only [hAlignL,padded_scan_cons,List.tail_cons,Nat.reduceAdd,
      Nat.reduceDiv,hPadA,u] using he
  have hMapD : paddedScan H 0 0 (1+w) 8=K++[16] := by
    have he := congrArg List.tail hMapT
    simpa only [hAlignT,padded_scan_cons,List.cons_append,List.tail_cons,
      Nat.add_zero,Nat.reduceDiv,hPadD,w] using he
  have hMapK : paddedScan I 1 1 (3+k) 4=R := by
    have he := congrArg List.tail hMapJ
    simpa only [hAlignJ,padded_scan_cons,List.tail_cons,Nat.add_zero,
      Nat.reduceDiv,hPadK,k] using he
  have hATerminal : Terminal16State (A++[10,13]) 3 := by
    have hThirteen : Terminal16State (13::(A++[10,13])) 10 := by
      simpa only [List.cons_append] using hLTerminal
    exact terminal16_normal_step (A++[10,13]) 10 13 hThirteen (by decide) (by decide)
  exact third_thirteen_tail_target_head_nine A D K R
    hA hG hAr hATerminal hMapA hD hH hDr hMapD hK hI hKr hMapK hRr

#print axioms third_thirteen_complete_maps_force_tail_nine
end B537ThirdThirteenCompleteTailCut
end UniformCapLeftTailDynamics
