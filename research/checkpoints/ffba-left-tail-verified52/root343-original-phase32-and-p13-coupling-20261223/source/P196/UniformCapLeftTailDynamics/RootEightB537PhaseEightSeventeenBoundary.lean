import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedNineBoundary

/-! Preserve the zero image port after raw26's exceptional phase8 cell.
The terminal6/low1 branch cannot emit15; the terminal5/low0 branch
forces source13 and its complete remaining map.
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
namespace B537PhaseEightSeventeenBoundary

theorem terminal_six_zero_image_fifteen_impossible
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 6)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0 9 8=15::R) :
    False := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hLower : 6≤x+1 := by
      have hBound := (terminal16_head_bounds ((x::A)++[10]) 6 hTerminal).1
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
    have hHead : g%10+9=15 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    dsimp [g] at hHead hImagePort
    omega

theorem terminal_five_zero_image_fifteen
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 5)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 0 0 9 8=15::R) :
    ∃ A, X=13::A ∧ bounded A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) ∧
      exitCarry A.reverse 0=0 ∧ Terminal16State (A++[10]) 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R := by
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
    let g := (x+0)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+0)/10) 0
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 0=g::G := by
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
    have hPeel :
        (g%10+9)::paddedScan G (g/10) 0 ((g+u)%10) 8=15::R := by
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,u] using hMap
    have hHead := (List.cons.inj hPeel).1
    have hgSix : g=6 := by omega
    have hx13 : x=13 := by dsimp [g] at hgSix; omega
    have hsZero : s=0 := by dsimp [g] at hgSix; omega
    have hAr : exitCarry A.reverse 0=0 := hsZero
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 0 := by
      dsimp [G]
      rw [hx13]
      rfl
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) := by
      simpa only [hGWord] using hG
    have hThirteen : Terminal16State (13::(A++[10])) 5 := by
      simpa only [hx13,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10]) 8 :=
      terminal16_normal_step (A++[10]) 5 13 hThirteen (by decide) (by decide)
    have hPad : (6+u)%10=6+u := by omega
    have hCutG : paddedScan G 0 0 (6+u) 8=R := by
      simpa only [hgSix,Nat.reduceDiv,hPad] using (List.cons.inj hPeel).2
    have hCut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 0) 0 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 0).reverse 0) 8=R := by
      simpa only [u,hGWord] using hCutG
    exact ⟨A,by rw [hx13],hA,hAImage,hAr,hATerminal,hCut⟩

#print axioms terminal_six_zero_image_fifteen_impossible
#print axioms terminal_five_zero_image_fifteen
end B537PhaseEightSeventeenBoundary
end UniformCapLeftTailDynamics
