import P196.UniformCapLeftTailDynamics.RootEightB537OpeningElevenTailObstructions

/-! Retain the actual outer1 map in the terminal8/source-zero branch.
Its first target10 forces source8 with following1; the next target10
contradicts the literal terminal0 boundary. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537OpeningElevenTailObstructions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningLowOneEightTenTenExclusion

theorem opening_zero_terminal_eight_low_one_ten_ten_impossible
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 8)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
        10::10::R) : False := by
  cases X with
  | nil => simp only [List.reverse_nil,exitCarry] at hReverse
  | cons x A =>
    have hA : bounded A := fun q hq => hX q (List.mem_cons_of_mem x hq)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun q hq => hA q (List.mem_reverse.mp hq))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hLower : 8≤x+1 := by
      have hh := (terminal16_head_bounds ((x::A)++[10,13]) 8 hTerminal).1
      simpa only [List.cons_append,List.headD_cons] using hh
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hG : bounded G := fun q hq => hImage q
      (by rw [hAlign]; exact List.mem_cons_of_mem g hq)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hHead : (g+1)%10+(g+u)/10=10 := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,u] using he
    have hForced : x=8 ∧ s=1 := by dsimp [g] at hHead; omega
    have hAr : exitCarry A.reverse 1=1 := hForced.2
    have hEight : Terminal16State (8::(A++[10,13])) 8 := by
      simpa only [hForced.1,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10,13]) 0 :=
      terminal16_normal_step (A++[10,13]) 8 8 hEight (by decide) (by decide)
    have hg18 : g=18 := by
      simp only [g,hForced.1,hForced.2,Nat.reduceAdd,Nat.reduceMod]
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
      dsimp [G]
      rw [hForced.1]
      rfl
    have hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) := by
      simpa only [hGWord] using hG
    have hPad : (18+u)%10=8+u := by omega
    have hCutG : paddedScan G 1 0 (8+u) 2=10::R := by
      have he := congrArg List.tail hMap
      simpa only [hAlign,padded_scan_cons,List.tail_cons,hg18,Nat.reduceAdd,
        Nat.reduceDiv,hPad,u] using he
    have hCut : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
        (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=
          10::R := by
      simpa only [hGWord,u] using hCutG
    exact opening_zero_terminal_positive_one_above_impossible
      A R 1 8 (by decide) hR hA hAImage hAr hATerminal hCut

#print axioms opening_zero_terminal_eight_low_one_ten_ten_impossible
end B537OpeningLowOneEightTenTenExclusion
end UniformCapLeftTailDynamics
