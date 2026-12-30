import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The original raw26 seventeen/fifteen cut has two correlated
next-source alternatives. In the fourteen arm the positive image
reverse port and outer inlet1/pad0 remain explicit.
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
namespace B537Q9RawTwentySixSeven

def SevenCases (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    ((X=9::A ∧ exitCarry A.reverse 1=1 ∧
        Terminal16State (A++[16,16]) 3 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
          7::12::R) ∨
      (X=14::A ∧ exitCarry A.reverse 1=0 ∧
        Terminal16State (A++[16,16]) 8 ∧
        exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1=1 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1 0 4=
          7::12::R))

theorem phase10_raw_twenty_six_seven
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[16,16]) 6)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 1 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      3::7::12::R) :
    SevenCases X R := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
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
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : (g+1)%10+(2+(g+u)/10)=3 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,u] using hEq
    have hCases : (x=9 ∧ s=1) ∨ (x=14 ∧ s=0 ∧ u=1) := by
      dsimp [g] at hHead
      omega
    have hPeel :
        ((g+1)%10+(2+exitCarry (g::G).reverse 1))::
          paddedScan G ((g+1)/10) 1 ((g+u)%10) 4=3::7::12::R := by
      simpa only [hAlign,padded_scan_cons,u] using hMap
    rcases hCases with ⟨hx9,hsOne⟩ | ⟨hx14,hsZero,huOne⟩
    · have hAr : exitCarry A.reverse 1=1 := hsOne
      have hgZero : g=0 := by dsimp [g]; rw [hx9,hsOne]; rfl
      have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
        dsimp [G]
        rw [hx9]
        rfl
      have hAImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) := by
        simpa only [hGWord] using hG
      have hNine : Terminal16State (9::(A++[16,16])) 6 := by
        simpa only [hx9,List.cons_append] using hTerminal
      have hATerminal : Terminal16State (A++[16,16]) 3 :=
        terminal16_normal_step (A++[16,16]) 6 9 hNine (by decide) (by decide)
      have huMod : u%10=u := by omega
      have hCutG : paddedScan G 0 1 u 4=7::12::R := by
        simpa only [hgZero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,huMod]
          using (List.cons.inj hPeel).2
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
          (exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
          7::12::R := by
        simpa only [u,hGWord] using hCutG
      exact ⟨A,hA,hAImage,Or.inl ⟨by rw [hx9],hAr,hATerminal,hCut⟩⟩
    · have hAr : exitCarry A.reverse 1=0 := hsZero
      have hgNine : g=9 := by dsimp [g]; rw [hx14,hsZero]; rfl
      have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 1 1 := by
        dsimp [G]
        rw [hx14]
        rfl
      have hAImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) := by
        simpa only [hGWord] using hG
      have hAImageReverse : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1=1 := by
        simpa only [u,hGWord] using huOne
      have hFourteen : Terminal16State (14::(A++[16,16])) 6 := by
        simpa only [hx14,List.cons_append] using hTerminal
      have hATerminal : Terminal16State (A++[16,16]) 8 :=
        terminal16_normal_step (A++[16,16]) 6 14 hFourteen (by decide) (by decide)
      have hCut : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1 0 4=7::12::R := by
        simpa only [hgNine,huOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hGWord]
          using (List.cons.inj hPeel).2
      exact ⟨A,hA,hAImage,
        Or.inr ⟨by rw [hx14],hAr,hATerminal,hAImageReverse,hCut⟩⟩

#print axioms phase10_raw_twenty_six_seven
end B537Q9RawTwentySixSeven
end UniformCapLeftTailDynamics
