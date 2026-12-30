import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge

/-! Complete phase8 contradiction after the raw3 first-six restriction.
Both independent source/image reverse0 ports and literal[10] remain.
The shared inlet comparison is imported unchanged. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightRawThreeLastThree

theorem phase8_raw_three_fourteen_six_eight_impossible
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 7)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0
      (4+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0) 8=
      14::6::8::R) : False := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 0
    have hs : s≤1 := exit_bound A.reverse 0 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 0
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 0=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : g%10+(4+(g+u)/10)=14 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,Nat.add_zero,u] using hEq
    have hg9 : g=9 := by omega
    have huOne : u=1 := by omega
    have hx14 : x=14 := by dsimp [g] at hg9; omega
    have hsZero : s=0 := by dsimp [g] at hg9; omega
    have hLow : (x+1)/10=1 := by omega
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 := by
      dsimp [G]
      rw [hLow]
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) := by
      simpa only [hGWord] using hG
    have hAr : exitCarry A.reverse 0=0 := hsZero
    have hAImageReverse : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0=1 := by
      simpa only [u,hGWord] using huOne
    have hFourteen : Terminal16State (14::(A++[10])) 7 := by
      simpa only [hx14,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10]) 7 :=
      terminal16_normal_step (A++[10]) 7 14 hFourteen (by decide) (by decide)
    have hPeel :
        (g%10+(4+exitCarry (g::G).reverse 0))::
          paddedScan G (g/10) 0 ((g+u)%10) 8=14::6::8::R := by
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,u] using hMap
    have hAMap : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0 0 8=6::8::R := by
      simpa only [hg9,huOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hGWord]
        using (List.cons.inj hPeel).2
    cases A with
    | nil =>
      have hHead := congrArg (fun xs : List Nat => xs.headD 0) hAMap
      simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
        at hHead
    | cons a T =>
      have hT : bounded T := fun b hb => hA b (List.mem_cons_of_mem a hb)
      let t := exitCarry T.reverse 0
      have ht : t≤1 := exit_bound T.reverse 0 (by decide)
        (fun b hb => hT b (List.mem_reverse.mp hb))
      have hSource2 : (a+t)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,t] using hAr
      let k := (a+1)%10+(a+t)%10
      let K := N152CarrySeparation.NeutralRunInverse.aligned T ((a+1)/10) 0
      have hAlign2 :
          N152CarrySeparation.NeutralRunInverse.aligned (a::T) 1 0=k::K := by
        simp only [aligned_cons,k,K,t]
      have hk : k≤18 := hAImage k
        (by rw [hAlign2]; exact List.mem_cons_self)
      have hK : bounded K := fun b hb => hAImage b
        (by rw [hAlign2]; exact List.mem_cons_of_mem k hb)
      let v := exitCarry K.reverse 0
      have hv : v≤1 := exit_bound K.reverse 0 (by decide)
        (fun b hb => hK b (List.mem_reverse.mp hb))
      have hImagePort : (k+v)/10=1 := by
        simpa only [hAlign2,List.reverse_cons,exit_append,exitCarry,v]
          using hAImageReverse
      have hHead2 : k%10=6 := by
        have hEq := congrArg (fun xs : List Nat => xs.headD 0) hAMap
        simpa only [hAlign2,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
      have hk16 : k=16 := by omega
      have ha7 : a=7 := by dsimp [k] at hk16; omega
      have htOne : t=1 := by dsimp [k] at hk16; omega
      have hLow2 : (a+1)/10=0 := by omega
      have hKWord : K=N152CarrySeparation.NeutralRunInverse.aligned T 0 0 := by
        dsimp [K]
        rw [hLow2]
      have hTImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) := by
        simpa only [hKWord] using hK
      have hTr : exitCarry T.reverse 0=1 := htOne
      have hSeven : Terminal16State (7::(T++[10])) 7 := by
        simpa only [ha7,List.cons_append] using hATerminal
      have hTTerminal : Terminal16State (T++[10]) 0 :=
        terminal16_normal_step (T++[10]) 7 7 hSeven (by decide) (by decide)
      have hPad2 : (16+v)%10=6+v := by omega
      have hPeel2 :
          (k%10)::paddedScan K (k/10) 0 ((k+v)%10) 8=6::8::R := by
        simpa only [hAlign2,padded_scan_cons,Nat.add_zero,v] using hAMap
      have hCutK : paddedScan K 1 0 (6+v) 8=8::R := by
        simpa only [hk16,Nat.reduceDiv,hPad2] using (List.cons.inj hPeel2).2
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
          (6+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8=8::R := by
        simpa only [v,hKWord] using hCutK
      have hState : AlignedPaddedState T (8::R) 0 0 0 7 8 1 :=
        { source_bounded := hT
          image_bounded := hTImage
          low_bit := by decide
          high_bit := by decide
          reflected_bit := by decide
          source_reverse := hTr
          source_reverse_bit := by decide
          scan := ⟨1,6+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0,
            by decide,by omega,hCut⟩ }
      obtain ⟨z,J,jr,ki,hShape,_,hjr,hki,hCell,hAfter⟩ :=
        aligned_padded_normal_step T R 0 0 0 7 8 1 1
          hState hR (by decide) (by decide)
      have hz10 : z≤10 := by
        have hBound := (terminal16_head_bounds (T++[10]) 0 hTTerminal).2
        simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      have hzEq : z=10 := by omega
      have hjrOne : jr=1 := by omega
      have hExcess : Terminal16State (10::(J++[10])) 0 := by
        simpa only [hShape,hzEq,List.cons_append] using hTTerminal
      have hJ : bounded J := hAfter.source_bounded
      have hJZero : exitCarry J.reverse 0=1 := by
        simpa only [hjrOne] using hAfter.source_reverse
      have hMono := phase8_exit_mono J.reverse 0 1 (by decide)
      have hOneBit : exitCarry J.reverse 1≤1 :=
        exit_bound J.reverse 1 (by decide)
          (fun a ha => hJ a (List.mem_reverse.mp ha))
      have hJOne : exitCarry J.reverse 1=1 := by omega
      have hPadded : bounded (J++[10]) := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hJ a ha
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          subst a
          decide
      have hPaddedReverse : exitCarry (J++[10]).reverse 1=1 := by
        rw [List.reverse_append,exit_append]
        change exitCarry J.reverse 1=1
        exact hJOne
      exact terminal16_excess_reverse_impossible (J++[10]) 0
        hExcess hPadded hPaddedReverse

#print axioms phase8_raw_three_fourteen_six_eight_impossible
end B537PhaseEightRawThreeLastThree
end UniformCapLeftTailDynamics
