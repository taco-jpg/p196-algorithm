import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! The original c2 ten-v10 target5,5,2 conflicts with its SAME
phase4 predecessor map. Literal terminal suffixes and distinct source
and image carry endpoints are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFourSixC2TenFiveFiveTwoExclusion

theorem terminal_six_low_zero_source_zero_target_two_impossible
    (T R : List Nat)
    (hState : Terminal16State (T++[10,13]) 6)
    (hMap : AlignedPaddedState T (2::(R++[4])) 0 1 0 2 2 0) :
    False := by
  cases T with
  | nil =>
    have hBad : (1 : Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hMap.source_reverse
    omega
  | cons x A =>
    have hx : x≤18 := hMap.source_bounded x List.mem_cons_self
    have hA : bounded A := fun a ha => hMap.source_bounded a
      (List.mem_cons_of_mem x ha)
    have hLower : 6≤x+1 := by
      have h := (terminal16_head_bounds ((x::A)++[10,13]) 6 hState).1
      simpa only [List.cons_append,List.headD_cons] using h
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s]
        using hMap.source_reverse
    let g := x%10+(x+s)%10
    let G := aligned A (x/10) 1
    have hImage : aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hg : g≤18 := hMap.image_bounded g
      (by rw [hImage]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hMap.image_bounded a
      (by rw [hImage]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hMap.scan
    have hBalanceCell : p+i=2+(g+u)/10 := by
      simpa only [hImage,List.reverse_cons,exit_append,exitCarry,u]
        using hBalance
    have hHead : (g+i)%10+p=2 := by
      have h := congrArg (fun W : List Nat => W.headD 0) hScan
      simpa only [hImage,padded_scan_cons,List.headD_cons] using h
    have hGValue : g=x%10+(x+s)%10 := rfl
    omega

theorem terminal_six_low_one_source_zero_image_one_target_zero_impossible
    (W Z : List Nat)
    (hState : Terminal16State W 6)
    (hW : bounded W) (hImage : bounded (aligned W 1 1))
    (hReverse : exitCarry W.reverse 1=0)
    (hImageReverse : exitCarry (aligned W 1 1).reverse 1=1)
    (hScan : paddedScan (aligned W 1 1) 0 1 0 4=0::Z) :
    False := by
  cases W with
  | nil =>
    have hBad : (1 : Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hReverse
    omega
  | cons x A =>
    have hx : x≤18 := hW x List.mem_cons_self
    have hA : bounded A := fun a ha => hW a
      (List.mem_cons_of_mem x ha)
    have hLower : 6≤x+1 := by
      have h := (terminal16_head_bounds (x::A) 6 hState).1
      simpa only [List.cons_append,List.headD_cons] using h
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+1)%10+(x+s)%10
    let G := aligned A ((x+1)/10) 1
    have hAligned : aligned (x::A) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAligned]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAligned]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : (g+u)/10=1 := by
      simpa only [hAligned,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hHead : g%10=0 := by
      have h := congrArg (fun L : List Nat => L.headD 0) hScan
      simpa only [hAligned,padded_scan_cons,List.headD_cons,Nat.add_zero]
        using h
    have hGValue : g=(x+1)%10+(x+s)%10 := rfl
    omega

theorem phase4_phase6_c2_ten_five_five_two_impossible
    (V K R : List Nat)
    (hVState : Terminal16State V 8)
    (hVMap : AlignedPaddedState V (K++[10]) 1 1 1 1 4 1)
    (hVScan : paddedScan (aligned V 1 1) 0 1
      (1+exitCarry (aligned V 1 1).reverse 1) 4=K++[10])
    (hKState : Terminal16State (K++[10,13]) 1)
    (hKMap : AlignedPaddedState K (5::5::2::(R++[4])) 1 1 0 2 2 1) :
    False := by
  obtain ⟨x,P,s,k,hK,hx,hs,hk,hCell,hPMap⟩ :=
    aligned_padded_normal_step K (5::2::(R++[4])) 1 1 0 2 2 1 3
      hKMap (by simp) (by decide) (by decide)
  have hxBound : x≤11 := by
    have h := (terminal16_head_bounds (K++[10,13]) 1 hKState).2
    simpa only [hK,List.cons_append,List.headD_cons,Nat.reduceAdd] using h
  have hxEleven : x=11 := by omega
  have hsZero : s=0 := by omega
  have hK11 : K=11::P := by simpa only [hxEleven] using hK
  have hPMapZero : AlignedPaddedState P (5::2::(R++[4])) 1 1 0 3 2 0 := by
    simpa only [hsZero] using hPMap
  obtain ⟨y,T,s2,k2,hP,hy,hs2,hk2,hCell2,hTMap⟩ :=
    aligned_padded_normal_step P (2::(R++[4])) 1 1 0 3 2 0 2
      hPMapZero (by simp) (by decide) (by decide)
  have hSecond : (y=0 ∧ s2=1 ∧ k2=0) ∨ (y=5 ∧ s2=0 ∧ k2=1) := by
    omega
  cases V with
  | nil =>
    have hLength := congrArg List.length hVScan
    rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
      at hLength
    simp only [hK11,List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  | cons v W =>
    have hv : v≤18 := hVMap.source_bounded v List.mem_cons_self
    have hW : bounded W := fun a ha => hVMap.source_bounded a
      (List.mem_cons_of_mem v ha)
    let sV := exitCarry W.reverse 1
    have hsV : sV≤1 := exit_bound W.reverse 1 (by decide)
      (fun a ha => hW a (List.mem_reverse.mp ha))
    have hSource : (v+sV)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,sV]
        using hVMap.source_reverse
    let g := (v+1)%10+(v+sV)%10
    let G := aligned W ((v+1)/10) 1
    have hAligned : aligned (v::W) 1 1=g::G := by
      simp only [aligned_cons,g,G,sV]
    have hg : g≤18 := hVMap.image_bounded g
      (by rw [hAligned]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hVMap.image_bounded a
      (by rw [hAligned]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : g%10+(1+(g+u)/10)=11 := by
      have h := congrArg (fun L : List Nat => L.headD 0) hVScan
      simpa only [hAligned,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hK11,List.cons_append,List.headD_cons,Nat.add_zero,u] using h
    have hgNine : g=9 := by omega
    have huOne : exitCarry G.reverse 1=1 := by change u=1; omega
    have hGValue : g=(v+1)%10+(v+sV)%10 := rfl
    have hvFourteen : v=14 := by omega
    have hsVZero : exitCarry W.reverse 1=0 := by change sV=0; omega
    have hGWord : G=aligned W 1 1 := by
      dsimp [G]
      simp only [hvFourteen,Nat.reduceAdd,Nat.reduceDiv]
    have hWState : Terminal16State W 6 :=
      terminal16_normal_step W 8 14
        (by simpa only [hvFourteen] using hVState) (by decide) (by decide)
    have hWImage : bounded (aligned W 1 1) := by
      simpa only [hGWord] using hG
    have hWImageReverse : exitCarry (aligned W 1 1).reverse 1=1 := by
      simpa only [hGWord] using huOne
    have hTailScan : paddedScan G 0 1 0 4=P++[10] := by
      have h := congrArg (fun L : List Nat => L.tail) hVScan
      simpa only [hAligned,padded_scan_cons,hK11,List.cons_append,List.tail_cons,
        hgNine,huOne,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using h
    have hWScan : paddedScan (aligned W 1 1) 0 1 0 4=P++[10] := by
      simpa only [hGWord] using hTailScan
    rcases hSecond with hZero | hFive
    · have hPZero : P=0::T := by simpa only [hZero.1] using hP
      exact terminal_six_low_one_source_zero_image_one_target_zero_impossible
        W (T++[10]) hWState hW hWImage hsVZero hWImageReverse
        (by simpa only [hPZero,List.cons_append] using hWScan)
    · have hPFive : P=5::T := by simpa only [hFive.1] using hP
      have hMarked : Terminal16State (11::5::(T++[10,13])) 1 := by
        simpa only [hK11,hPFive,List.cons_append] using hKState
      have hTState : Terminal16State (T++[10,13]) 6 :=
        terminal16_excess_low_including_zero_step (T++[10,13]) 1 5
          (by decide) hMarked
      have hTMapZero : AlignedPaddedState T (2::(R++[4])) 0 1 0 2 2 0 := by
        simpa only [hFive.2.1] using hTMap
      exact terminal_six_low_zero_source_zero_target_two_impossible T R
        hTState hTMapZero

#print axioms terminal_six_low_zero_source_zero_target_two_impossible
#print axioms terminal_six_low_one_source_zero_image_one_target_zero_impossible
#print axioms phase4_phase6_c2_ten_five_five_two_impossible
end B581PhaseFourSixC2TenFiveFiveTwoExclusion
end UniformCapLeftTailDynamics
