import P196.UniformCapLeftTailDynamics.RootEightLowOneZeroSourceEqualHeadExclusion

/-! Complete phase8 boundary obstructions for raw26's thirteen/five
source branch. Both outer inlets are retained by the balanced-state
helper; its next complete map is derived before applying the bound.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates LowOneZeroSourceEqualHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightThirteenFiveBoundary

theorem terminal_one_zero_pad_ten_impossible
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0) 8=10::R) :
    False := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hx11 : x≤11 := by
      have hBound := (terminal16_head_bounds ((x::A)++[10]) 1 hTerminal).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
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
    have hHead : g%10+(g+u)/10=10 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,Nat.add_zero,u] using hEq
    have hg9 : g=9 := by omega
    dsimp [g] at hg9
    omega

theorem terminal_eight_five_ten_impossible
    (X R : List Nat)
    (hTerminal : Terminal16State (X++[10]) 8)
    (hState : AlignedPaddedState X (5::10::R) 1 0 0 5 8 1) : False := by
  cases X with
  | nil =>
    have hBad := hState.source_reverse
    simp only [List.reverse_nil,exitCarry] at hBad
  | cons x A =>
    have hx : x≤18 := hState.source_bounded x List.mem_cons_self
    have hA : bounded A := fun a ha => hState.source_bounded a
      (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 0
    have hs : s≤1 := exit_bound A.reverse 0 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hState.source_reverse
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 0
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 0=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hState.image_bounded g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hState.image_bounded a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    obtain ⟨i,p,hi,hBalance,hMap⟩ := hState.scan
    have hBalance' : p+i=5+(g+u)/10 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u] using hBalance
    have hPeel :
        ((g+i)%10+p)::paddedScan G ((g+i)/10) 0 ((g+u)%10) 8=5::10::R := by
      simpa only [hAlign,padded_scan_cons,u] using hMap
    have hHead := (List.cons.inj hPeel).1
    have hCases : g=0 ∨ (g=9 ∧ i=1 ∧ u=1) := by omega
    rcases hCases with hgZero | ⟨hg9,hiOne,huOne⟩
    · have hx9 : x=9 := by dsimp [g] at hgZero; omega
      have hsOne : s=1 := by dsimp [g] at hgZero; omega
      have hAr : exitCarry A.reverse 0=1 := hsOne
      have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 := by
        dsimp [G]
        rw [hx9]
        rfl
      have hAImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) := by
        simpa only [hGWord] using hG
      have hNine : Terminal16State (9::(A++[10])) 8 := by
        simpa only [hx9,List.cons_append] using hTerminal
      have hATerminal : Terminal16State (A++[10]) 1 :=
        terminal16_normal_step (A++[10]) 8 9 hNine (by decide) (by decide)
      have hiDiv : i/10=0 := by omega
      have huMod : u%10=u := by omega
      have hCutG : paddedScan G 0 0 u 8=10::R := by
        simpa only [hgZero,Nat.zero_add,hiDiv,huMod] using (List.cons.inj hPeel).2
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=10::R := by
        simpa only [u,hGWord] using hCutG
      exact terminal_one_zero_pad_ten_impossible A R
        hA hAImage hAr hATerminal hCut
    · have hCut : paddedScan G 1 0 0 8=10::R := by
        simpa only [hg9,hiOne,huOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
          using (List.cons.inj hPeel).2
      cases G with
      | nil =>
        have hBad := congrArg (fun xs : List Nat => xs.headD 0) hCut
        simp [paddedScan,digits,exitCarry] at hBad
      | cons a T =>
        have hBad : (a+1)%10=10 := by
          have hEq := congrArg (fun xs : List Nat => xs.headD 0) hCut
          simpa only [padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
        omega

#print axioms terminal_one_zero_pad_ten_impossible
#print axioms terminal_eight_five_ten_impossible
end B537PhaseEightThirteenFiveBoundary
end UniformCapLeftTailDynamics
