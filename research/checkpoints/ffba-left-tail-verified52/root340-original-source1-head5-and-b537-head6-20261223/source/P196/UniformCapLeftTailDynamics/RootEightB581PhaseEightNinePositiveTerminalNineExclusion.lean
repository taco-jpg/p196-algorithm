import P196.UniformCapLeftTailDynamics.RootEightAlignedLowZeroPositiveScanHead

/-! The original U4 phase8 tail cannot start at source9 while its
terminal9 target has positive reverse1. Both literal target borders
and the original outer1/base8 map are preserved.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open AlignedLowZeroPositiveScanHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseEightNinePositiveTerminalNineExclusion

theorem phase8_source_nine_positive_terminal_nine_impossible
    (G E : List Nat)
    (hMap : AlignedPaddedState G (E++[16]) 0 0 0 9 8 1)
    (hExact : paddedScan (aligned G 0 0) 1 0
      (8+exitCarry (aligned G 0 0).reverse 0) 8=E++[16])
    (hEState : Terminal16State (E++[16,16]) 9)
    (hE : bounded E) (hEReverse : exitCarry E.reverse 1=1)
    (hGHead : G.headD 0=9) : False := by
  obtain ⟨H,hGWord⟩ : ∃ H, G=9::H := by
    cases G with
    | nil =>
      change (0 : Nat)=9 at hGHead
      omega
    | cons g H =>
      have hg : g=9 := by simpa only [List.headD_cons] using hGHead
      exact ⟨H,by rw [hg]⟩
  have hH : bounded H := fun x hx => hMap.source_bounded x
    (by rw [hGWord]; exact List.mem_cons_of_mem 9 hx)
  have hHBit : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hH x (List.mem_reverse.mp hx))
  have hSource : (9+exitCarry H.reverse 0)/10=1 := by
    simpa only [hGWord,List.reverse_cons,exit_append,exitCarry]
      using hMap.source_reverse
  have hHReverse : exitCarry H.reverse 0=1 := by omega
  have hForm : aligned G 0 0=9::aligned H 0 0 := by
    simp only [hGWord,aligned_cons,hHReverse,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod]
  have hHImage : bounded (aligned H 0 0) := fun x hx => hMap.image_bounded x
    (by rw [hForm]; exact List.mem_cons_of_mem 9 hx)
  let w := exitCarry (aligned H 0 0).reverse 0
  have hw : w≤1 := exit_bound (aligned H 0 0).reverse 0 (by decide)
    (fun x hx => hHImage x (List.mem_reverse.mp hx))
  have hWholeImage : exitCarry (aligned G 0 0).reverse 0=(9+w)/10 := by
    simp only [hForm,List.reverse_cons,exit_append,exitCarry,w]
  have hDiv : (9+w)/10=w := by omega
  have hHead : 8+w=(E++[16]).headD 0 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hExact
    rw [hWholeImage,hForm,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,hDiv,List.headD_cons]
      using hh
  have hENe : E≠[] := by
    intro hn
    have hh : 8+w=16 := by
      simpa only [hn,List.nil_append,List.headD_cons] using hHead
    omega
  obtain ⟨e,K,hEWord⟩ : ∃ e K, E=e::K := by
    cases E with
    | nil => exact False.elim (hENe rfl)
    | cons e K => exact ⟨e,K,rfl⟩
  have hK : bounded K := fun x hx => hE x
    (by rw [hEWord]; exact List.mem_cons_of_mem e hx)
  have hKBit : exitCarry K.reverse 1≤1 :=
    exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
  have hESource : (e+exitCarry K.reverse 1)/10=1 := by
    simpa only [hEWord,List.reverse_cons,exit_append,exitCarry] using hEReverse
  have hEHead : 8+w=e := by
    simpa only [hEWord,List.cons_append,List.headD_cons] using hHead
  have hValues : e=9 ∧ w=1 ∧ exitCarry K.reverse 1=1 := by omega
  obtain ⟨hENine,hWOne,hKReverse⟩ := hValues
  have hHImageReverse : exitCarry (aligned H 0 0).reverse 0=1 := hWOne
  have hKState : Terminal16State (K++[16,16]) 0 :=
    terminal16_normal_step (K++[16,16]) 9 9
      (by simpa only [hEWord,hENine,List.cons_append] using hEState)
      (by decide) (by decide)
  have hKNe : K≠[] := by
    intro hn
    have hh := (terminal16_head_bounds (K++[16,16]) 0 hKState).2
    rw [hn] at hh
    change 16≤10 at hh
    omega
  have hHScan : paddedScan (aligned H 0 0) 1 0 0 8=K++[16] := by
    have hh := congrArg List.tail hExact
    simpa only [hForm,padded_scan_cons,List.tail_cons,hHImageReverse,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hEWord,List.cons_append] using hh
  have hUpper := aligned_low_zero_double_positive_scan_head_le_eight H 8
    hH hHImage hHReverse hHImageReverse
  rw [hHScan] at hUpper
  cases K with
  | nil => exact hKNe rfl
  | cons k L =>
    have hkUpper : k≤8 := by
      simpa only [List.cons_append,List.headD_cons] using hUpper
    have hL : bounded L := fun x hx => hK x (List.mem_cons_of_mem k hx)
    have hLBit : exitCarry L.reverse 1≤1 :=
      exit_bound L.reverse 1 (by decide)
        (fun x hx => hL x (List.mem_reverse.mp hx))
    have hKSource : (k+exitCarry L.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hKReverse
    omega

#print axioms phase8_source_nine_positive_terminal_nine_impossible
end B581PhaseEightNinePositiveTerminalNineExclusion
end UniformCapLeftTailDynamics
