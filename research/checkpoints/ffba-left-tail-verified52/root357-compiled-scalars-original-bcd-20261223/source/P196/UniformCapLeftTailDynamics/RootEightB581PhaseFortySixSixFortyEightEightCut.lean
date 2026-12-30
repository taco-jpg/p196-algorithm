import P196.UniformCapLeftTailDynamics.RootEightLowZeroPositiveOuterTenExclusion

/-! Complete phase46/48 refinement for the original fourth11 positive-port arm.
The two literal terminal states come from the same complete maps. The existing
low0/outer1 obstruction removes target18; all independent carries remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open LowZeroPositiveOuterTenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseFortySixSixFortyEightEightCut

theorem phase46_six_phase48_eight_positive_cut
    (P Z H : List Nat)
    (hZ : bounded Z) (hH : bounded H)
    (hN : bounded (aligned P 1 1))
    (hI : bounded (aligned Z 0 1))
    (hReverse : exitCarry Z.reverse 1=1)
    (hMap46 : paddedScan (aligned P 1 1) 0 1
      (6+exitCarry (aligned P 1 1).reverse 1) 4=Z)
    (hMap48 : paddedScan (aligned Z 0 1) 1 0
      (8+exitCarry (aligned Z 0 1).reverse 0) 2=H++[4]) :
    Terminal16State (Z++[13]) 6 ∧
    Terminal16State (H++[4,10]) 9 ∧
    Z≠[] ∧ H≠[] ∧
    9≤Z.headD 0 ∧ Z.headD 0≤16 ∧
    8≤H.headD 0 ∧ H.headD 0≤17 ∧
    (Z.headD 0=16 → exitCarry Z.tail.reverse 1=0) := by
  have hStateZ : Terminal16State (Z++[13]) 6 :=
    padded_terminal16_state (aligned P 1 1) Z 0 1
      (6+exitCarry (aligned P 1 1).reverse 1) 4 6
      hN (by decide) (by decide) (by decide) (by omega) hMap46.symm
  have hStateHRaw := padded_terminal16_state (aligned Z 0 1) (H++[4]) 1 0
    (8+exitCarry (aligned Z 0 1).reverse 0) 2 9
    hI (by decide) (by decide) (by decide) (by omega) hMap48.symm
  have hStateH : Terminal16State (H++[4,10]) 9 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hStateHRaw
  have hZNe : Z≠[] := by
    intro hz
    have hl := congrArg List.length hMap46
    rw [padded_scan_length] at hl
    simp only [hz,List.length_nil] at hl
    omega
  have hHNe : H≠[] := by
    intro hh
    have hl := congrArg List.length hMap48
    rw [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hl
    simp only [hh,List.length_append,List.length_cons,List.length_nil] at hl
    have hz : Z.length=0 := by omega
    exact hZNe (List.length_eq_zero.mp hz)
  obtain ⟨z,U,hZForm⟩ : ∃ z U, Z=z::U := by
    cases Z with
    | nil => exact False.elim (hZNe rfl)
    | cons z U => exact ⟨z,U,rfl⟩
  obtain ⟨v,V,hHForm⟩ : ∃ v V, H=v::V := by
    cases H with
    | nil => exact False.elim (hHNe rfl)
    | cons v V => exact ⟨v,V,rfl⟩
  have hU : bounded U := fun x hx => hZ x
    (by rw [hZForm]; exact List.mem_cons_of_mem z hx)
  let s := exitCarry U.reverse 1
  have hs : s≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hSource : (z+s)/10=1 := by
    simpa only [hZForm,List.reverse_cons,exit_append,exitCarry,s] using hReverse
  have hzLower : 9≤z := by omega
  have hzUpper : z≤16 := by
    have hh := (terminal16_head_bounds (Z++[13]) 6 hStateZ).2
    simpa only [hZForm,List.cons_append,List.headD_cons] using hh
  have hvLower : 8≤v := by
    have hh := (terminal16_head_bounds (H++[4,10]) 9 hStateH).1
    have hb : 9≤v+1 := by
      simpa only [hHForm,List.cons_append,List.headD_cons] using hh
    omega
  have hvBound : v≤18 := hH v
    (by rw [hHForm]; exact List.mem_cons_self)
  have hvNot : v≠18 := by
    intro hv
    have hTailNe : V++[4]≠[] := by
      intro hNil
      have hl := congrArg List.length hNil
      simp only [List.length_append,List.length_cons,List.length_nil] at hl
      omega
    have hMap : paddedScan (aligned Z 0 1) 1 0
        (8+exitCarry (aligned Z 0 1).reverse 0) 2=(8+10)::(V++[4]) := by
      simpa only [hHForm,hv,List.cons_append,Nat.reduceAdd] using hMap48
    exact low_zero_positive_source_outer_one_ten_impossible
      Z (V++[4]) 1 0 8 2 (by decide) (by decide) hTailNe
      hZ hI hReverse hMap
  have hvUpper : v≤17 := by omega
  have hSixteen : Z.headD 0=16 → exitCarry Z.tail.reverse 1=0 := by
    intro hHead
    have hz : z=16 := by
      simpa only [hZForm,List.headD_cons] using hHead
    have hsZero : s=0 := by
      by_cases hZero : s=0
      · exact hZero
      · have hsOne : exitCarry U.reverse 1=1 := by
          have hsVal : s=1 := by omega
          exact hsVal
        have hTailBound : bounded (U++[13]) := by
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hU x hx
          · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
            subst x
            decide
        have hExcess : Terminal16State ((6+10)::(U++[13])) 6 := by
          simpa only [hZForm,hz,List.cons_append,Nat.reduceAdd] using hStateZ
        have hTailReverse : exitCarry (U++[13]).reverse 1=1 := by
          simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,List.cons_append,exit_append,exitCarry,
            Nat.reduceAdd,Nat.reduceDiv] using hsOne
        exact False.elim
          (terminal16_excess_reverse_impossible (U++[13]) 6
            hExcess hTailBound hTailReverse)
    simpa only [hZForm,List.tail_cons,s] using hsZero
  refine ⟨hStateZ,hStateH,hZNe,hHNe,?_,?_,?_,?_,hSixteen⟩
  · simpa only [hZForm,List.headD_cons] using hzLower
  · simpa only [hZForm,List.headD_cons] using hzUpper
  · simpa only [hHForm,List.headD_cons] using hvLower
  · simpa only [hHForm,List.headD_cons] using hvUpper

#print axioms phase46_six_phase48_eight_positive_cut
end B581PhaseFortySixSixFortyEightEightCut
end UniformCapLeftTailDynamics
