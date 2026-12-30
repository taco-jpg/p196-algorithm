import P196.UniformCapLeftTailDynamics.RootEightTerminalSmallPositiveImageHead

/-! The same complete phase6 target[8,9,3/7] forces initial
source pair[8,10] or[8,14]. The apparent[8,9] pair is excluded
by its two positive ports and terminal2. All exact cuts remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSmallPositiveImageHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseSixEightNine

def EightNineCut (X R : List Nat) : Prop :=
  ∃ D, bounded D ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned D 1 1) ∧
    ((X=8::10::D ∧ exitCarry D.reverse 1=0 ∧
      Terminal16State (D++[10,13]) 3 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 1) 0 0
        (exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned D 1 1).reverse 0) 2=R) ∨
     (X=8::14::D ∧ exitCarry D.reverse 1=1 ∧
      Terminal16State (D++[10,13]) 7 ∧
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 1 1).reverse 0=1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 1 1) 1 0 0 2=R))

theorem phase6_eight_nine_three_seven_cut
    (X R : List Nat) (z : Nat) (hz : z=3 ∨ z=7)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0=1)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0 0 2=
      8::9::z::R) : EightNineCut X (z::R) := by
  cases X with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,exitCarry]
      at hImageReverse
  | cons x A =>
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImagePort : (g+u)/10=1 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hHead : g%10=8 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    have hg18 : g=18 := by omega
    have hx8 : x=8 := by dsimp [g] at hg18; omega
    have hsOne : s=1 := by dsimp [g] at hg18; omega
    have hAr : exitCarry A.reverse 1=1 := hsOne
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
      dsimp [G]
      rw [hx8]
      rfl
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) := by
      simpa only [hGWord] using hG
    have hEight : Terminal16State (8::(A++[10,13])) 1 := by
      simpa only [hx8,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10,13]) 7 :=
      terminal16_normal_step (A++[10,13]) 1 8 hEight (by decide) (by decide)
    have hPeel :
        (g%10)::paddedScan G (g/10) 0 ((g+u)%10) 2=8::9::z::R := by
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,u] using hMap
    have hPad : (18+u)%10=8+u := by omega
    have hCut8 : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=
        9::z::R := by
      simpa only [hg18,Nat.reduceDiv,hPad,u,hGWord]
        using (List.cons.inj hPeel).2
    cases A with
    | nil =>
      have hBad := congrArg (fun xs : List Nat => xs.headD 0) hCut8
      simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
        at hBad
    | cons a D =>
      have hD : bounded D := fun c hc => hA c (List.mem_cons_of_mem a hc)
      let v := exitCarry D.reverse 1
      have hv : v≤1 := exit_bound D.reverse 1 (by decide)
        (fun c hc => hD c (List.mem_reverse.mp hc))
      have hDSource : (a+v)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,v] using hAr
      let q := a%10+(a+v)%10
      let H := N152CarrySeparation.NeutralRunInverse.aligned D (a/10) 1
      have hAlignD :
          N152CarrySeparation.NeutralRunInverse.aligned (a::D) 0 1=q::H := by
        simp only [aligned_cons,Nat.add_zero,q,H,v]
      have hq : q≤18 := hAImage q
        (by rw [hAlignD]; exact List.mem_cons_self)
      have hH : bounded H := fun c hc => hAImage c
        (by rw [hAlignD]; exact List.mem_cons_of_mem q hc)
      let w := exitCarry H.reverse 0
      have hw : w≤1 := exit_bound H.reverse 0 (by decide)
        (fun c hc => hH c (List.mem_reverse.mp hc))
      have hHead9 : (q+1)%10+(8+(q+w)/10)=9 := by
        have hEq := congrArg (fun xs : List Nat => xs.headD 0) hCut8
        simpa only [hAlignD,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          List.headD_cons,w] using hEq
      have hPeel9 :
          ((q+1)%10+(8+exitCarry (q::H).reverse 0))::
            paddedScan H ((q+1)/10) 0 ((q+w)%10) 2=9::z::R := by
        simpa only [hAlignD,padded_scan_cons,w] using hCut8
      have hQCases : q=0 ∨ (q=9 ∧ w=1) := by omega
      rcases hQCases with hqZero | ⟨hqNine,hwOne⟩
      · have ha10 : a=10 := by dsimp [q] at hqZero; omega
        have hvZero : v=0 := by dsimp [q] at hqZero; omega
        have hDr : exitCarry D.reverse 1=0 := hvZero
        have hHWord : H=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
          dsimp [H]
          rw [ha10]
          rfl
        have hDImage : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned D 1 1) := by
          simpa only [hHWord] using hH
        have hTen : Terminal16State (10::(D++[10,13])) 7 := by
          simpa only [ha10,List.cons_append] using hATerminal
        have hDTerminal : Terminal16State (D++[10,13]) 3 :=
          terminal16_normal_step (D++[10,13]) 7 10 hTen (by decide) (by decide)
        have hwMod : w%10=w := by omega
        have hCut : paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned D 1 1) 0 0
            (exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned D 1 1).reverse 0) 2=
            z::R := by
          simpa only [hqZero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,hwMod,w,hHWord]
            using (List.cons.inj hPeel9).2
        exact ⟨D,hD,hDImage,Or.inl ⟨by rw [hx8,ha10],hDr,hDTerminal,hCut⟩⟩
      · have hvOne : v=1 := by dsimp [q] at hqNine; omega
        have haCases : a=9 ∨ a=14 := by dsimp [q] at hqNine; omega
        have hDr : exitCarry D.reverse 1=1 := hvOne
        rcases haCases with ha9 | ha14
        · have hHWord : H=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 := by
            dsimp [H]
            rw [ha9]
            rfl
          have hDImage : bounded
              (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) := by
            simpa only [hHWord] using hH
          have hDImageReverse : exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 0=1 := by
            simpa only [w,hHWord] using hwOne
          have hNine : Terminal16State (9::(D++[10,13])) 7 := by
            simpa only [ha9,List.cons_append] using hATerminal
          have hDTerminal : Terminal16State (D++[10,13]) 2 :=
            terminal16_normal_step (D++[10,13]) 7 9 hNine (by decide) (by decide)
          have hCut : paddedScan
              (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 0 0 2=z::R := by
            simpa only [hqNine,hwOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hHWord]
              using (List.cons.inj hPeel9).2
          have hDne : D≠[] := by
            intro he
            simp [he,N152CarrySeparation.NeutralRunInverse.aligned,exitCarry]
              at hDImageReverse
          have hzZero := terminal_small_low_zero_positive_image_head
            D [10,13] R 2 0 2 z hDne (by decide) (by decide)
            hD hDImage hDr hDImageReverse hDTerminal hCut
          rcases hz with hz | hz <;> omega
        · have hHWord : H=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
            dsimp [H]
            rw [ha14]
            rfl
          have hDImage : bounded
              (N152CarrySeparation.NeutralRunInverse.aligned D 1 1) := by
            simpa only [hHWord] using hH
          have hDImageReverse : exitCarry
              (N152CarrySeparation.NeutralRunInverse.aligned D 1 1).reverse 0=1 := by
            simpa only [w,hHWord] using hwOne
          have hFourteen : Terminal16State (14::(D++[10,13])) 7 := by
            simpa only [ha14,List.cons_append] using hATerminal
          have hDTerminal : Terminal16State (D++[10,13]) 7 :=
            terminal16_normal_step (D++[10,13]) 7 14 hFourteen (by decide) (by decide)
          have hCut : paddedScan
              (N152CarrySeparation.NeutralRunInverse.aligned D 1 1) 1 0 0 2=z::R := by
            simpa only [hqNine,hwOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hHWord]
              using (List.cons.inj hPeel9).2
          exact ⟨D,hD,hDImage,
            Or.inr ⟨by rw [hx8,ha14],hDr,hDTerminal,hDImageReverse,hCut⟩⟩

#print axioms phase6_eight_nine_three_seven_cut
end B537PhaseSixEightNine
end UniformCapLeftTailDynamics
