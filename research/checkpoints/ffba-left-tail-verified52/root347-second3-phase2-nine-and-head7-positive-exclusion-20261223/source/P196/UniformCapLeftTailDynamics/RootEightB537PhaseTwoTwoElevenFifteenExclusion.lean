import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoTenTwelveEightFive

/-! The retained opening phase2 alternatives exclude source-Q3 tail
prefix[2,11] or[2,15]. The positive-deficit state transfer is not used.
Every image port and outer inlet is kept from its complete map.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537PhaseTwoTenTwelveEightFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTwoTwoElevenFifteenExclusion

theorem phase2_base_three_head_two_impossible
    (G R : List Nat)
    (hMap : paddedScan G 0 0 (3+exitCarry G.reverse 0) 8=2::R) :
    False := by
  cases G with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [paddedScan,digits,exitCarry] at hHead
  | cons g A =>
    have hHead : g%10+(3+exitCarry (g::A).reverse 0)=2 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    omega

theorem terminal_five_zero_image_eleven_fifteen_impossible
    (X R : List Nat) (y : Nat) (hy : y=11 ∨ y=15)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 5)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 1 0 9 8=y::R) :
    False := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    rcases hy with rfl | rfl
    all_goals
      simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
        at hHead
  | cons x A =>
    have hLower : 5≤x+1 := by
      have hBound := (terminal16_head_bounds ((x::A)++[10]) 5 hTerminal).1
      simpa only [List.cons_append,List.headD_cons] using hBound
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 0
    have hs : s≤1 := exit_bound A.reverse 0 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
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
    have hImagePort : (g+u)/10=0 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hHead : (g+1)%10+9=y := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.headD_cons] using hEq
    dsimp [g] at hImagePort hHead
    rcases hy with hy | hy <;> omega

theorem terminal_nine_two_eleven_fifteen_impossible
    (X R : List Nat) (y : Nat) (hy : y=11 ∨ y=15)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 9)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 1 0
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0) 8=
      2::y::R) : False := by
  cases X with
  | nil =>
    simp only [List.reverse_nil,exitCarry] at hReverse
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
    have hHead : (g+1)%10+(2+(g+u)/10)=2 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,u] using hEq
    have hg9 : g=9 := by omega
    have huZero : u=0 := by omega
    have hx14 : x=14 := by dsimp [g] at hg9; omega
    have hsZero : s=0 := by dsimp [g] at hg9; omega
    have hAr : exitCarry A.reverse 0=0 := hsZero
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 := by
      dsimp [G]
      rw [hx14]
      rfl
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) := by
      simpa only [hGWord] using hG
    have hAImageReverse : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0=0 := by
      simpa only [u,hGWord] using huZero
    have hFourteen : Terminal16State (14::(A++[10])) 9 := by
      simpa only [hx14,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10]) 5 :=
      terminal16_normal_step (A++[10]) 9 14 hFourteen (by decide) (by decide)
    have hPeel :
        ((g+1)%10+(2+exitCarry (g::G).reverse 0))::
          paddedScan G ((g+1)/10) 0 ((g+u)%10) 8=2::y::R := by
      simpa only [hAlign,padded_scan_cons,u] using hMap
    have hCut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 1 0 9 8=y::R := by
      simpa only [hg9,huZero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hGWord]
        using (List.cons.inj hPeel).2
    exact terminal_five_zero_image_eleven_fifteen_impossible
      A R y hy hA hAImage hAr hAImageReverse hATerminal hCut

theorem phase2_four_cases_two_eleven_fifteen_impossible
    (W T R : List Nat) (y : Nat) (hy : y=11 ∨ y=15)
    (hCases : PhaseTwoFourCases W (T++[16]))
    (hWord : T=2::y::R) : False := by
  have hTarget : T++[16]=2::y::(R++[16]) := by
    simpa only [List.cons_append] using
      congrArg (fun L : List Nat => L++[16]) hWord
  obtain ⟨A,hA,hAImage,hAf,hBranches⟩ := hCases
  rcases hBranches with ⟨hW,hAr,hATerminal,hMap⟩ | ⟨hW,hAr,hATerminal,hMap⟩
  · exact phase2_base_three_head_two_impossible
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) (y::(R++[16]))
      (hMap.trans hTarget)
  · exact terminal_nine_two_eleven_fifteen_impossible
      A (R++[16]) y hy hA hAImage hAr hATerminal (hMap.trans hTarget)

#print axioms phase2_base_three_head_two_impossible
#print axioms terminal_five_zero_image_eleven_fifteen_impossible
#print axioms terminal_nine_two_eleven_fifteen_impossible
#print axioms phase2_four_cases_two_eleven_fifteen_impossible
end B537PhaseTwoTwoElevenFifteenExclusion
end UniformCapLeftTailDynamics
