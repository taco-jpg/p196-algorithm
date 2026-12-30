import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeSixthScalar
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeSixthNineExclusion

/-! Exact raw3 sixth-source alternatives, with complete phase10 tails.
All source and image ports and terminal suffixes are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B537Q9RawThreeSixthScalar B537Q9RawThreeSixthNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeSixth

def RawThreeSixthCases (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
    ((X=4::A ∧ exitCarry A.reverse 1=0 ∧
        Terminal16State (A++[16,16]) 0 ∧
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1=0 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
          0 1 9 4=17::12::11::(R++[10])) ∨
      (X=8::A ∧ exitCarry A.reverse 1=1 ∧
        Terminal16State (A++[16,16]) 4 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
          1 1 (8+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
          17::12::11::(R++[10])))

theorem complete_raw_three_sixth_cases
    (X R : List Nat) (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[16,16]) 4)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      10::17::12::11::(R++[10])) :
    RawThreeSixthCases X R := by
  have hNine := complete_raw_three_sixth_ne_nine X R
    hX hImage hReverse hTerminal hMap
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hx8 : x≤8 := by
      have hxNe : x≠9 := by simpa only [List.headD_cons] using hNine
      omega
    have hLow : (x+1)/10=0 := by omega
    have hmLow : (x+1)%10=x+1 := by omega
    have hmReverse : (x+s)%10=x+s := by omega
    let g := 2*x+1+s
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=g::G := by
      rw [aligned_cons]
      change ((x+1)%10+(x+s)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 1=g::G
      rw [hLow,hmLow,hmReverse]
      congr 1
      dsimp [g]
      omega
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : g%10+(1+(g+u)/10)=10 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,Nat.add_zero,u] using hEq
    have hCases := zero_source_boundary_nine x s u hx8 hs hu
      (by simpa only [g] using hHead)
    rcases hCases with ⟨hx4,hs0,hu0⟩ | ⟨hx8,hs1⟩
    · have hAr : exitCarry A.reverse 1=0 := hs0
      have hGr : exitCarry G.reverse 1=0 := hu0
      have hg9 : g=9 := by dsimp [g]; omega
      have hCut : 10::paddedScan G 0 1 9 4=10::17::12::11::(R++[10]) := by
        simpa only [hAlign,hg9,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hGr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hFour : Terminal16State (4::(A++[16,16])) 4 := by
        simpa only [hx4,List.cons_append] using hTerminal
      have hATerminal : Terminal16State (A++[16,16]) 0 :=
        terminal16_normal_step (A++[16,16]) 4 4 hFour (by decide) (by decide)
      exact ⟨A,hA,hG,Or.inl
        ⟨by simp only [hx4],hAr,hATerminal,hGr,(List.cons.inj hCut).2⟩⟩
    · have hAr : exitCarry A.reverse 1=1 := hs1
      have hg18 : g=18 := by dsimp [g]; omega
      have hDiv : (18+exitCarry G.reverse 1)/10=1 := by change (18+u)/10=1; omega
      have hMod : (18+exitCarry G.reverse 1)%10=8+exitCarry G.reverse 1 := by
        change (18+u)%10=8+u
        omega
      have hCut :
          10::paddedScan G 1 1 (8+exitCarry G.reverse 1) 4=
          10::17::12::11::(R++[10]) := by
        simpa only [hAlign,hg18,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hDiv,hMod,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      have hEight : Terminal16State (8::(A++[16,16])) 4 := by
        simpa only [hx8,List.cons_append] using hTerminal
      have hATerminal : Terminal16State (A++[16,16]) 4 :=
        terminal16_normal_step (A++[16,16]) 4 8 hEight (by decide) (by decide)
      exact ⟨A,hA,hG,Or.inr
        ⟨by simp only [hx8],hAr,hATerminal,(List.cons.inj hCut).2⟩⟩

#print axioms complete_raw_three_sixth_cases
end B537Q9RawThreeSixth
end UniformCapLeftTailDynamics
