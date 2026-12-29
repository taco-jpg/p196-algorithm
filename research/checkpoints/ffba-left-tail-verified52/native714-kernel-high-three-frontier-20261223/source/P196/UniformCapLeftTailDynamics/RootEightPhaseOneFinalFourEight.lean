import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSameWordPredecessor

/-! The same phase1 source has forward exit zero. Its complete phase2 image
ends in sixteen. These two exact maps force its final coefficient to be
four or eight, with the correlated preceding forward carry retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseOneThreeSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneFinalFourEight

theorem padded_scan_last_cell
    (A : List Nat) (d i j p t : Nat) :
    ∃ P, paddedScan (A++[d]) i j p t=
      P++[t+exitCarry (A++[d]) i+(d+j)%10] := by
  induction A generalizing i p with
  | nil =>
    exact ⟨[(d+i)%10+p],rfl⟩
  | cons a A ih =>
    obtain ⟨P,hP⟩ := ih ((a+i)/10) ((a+exitCarry (A++[d]).reverse j)%10)
    refine ⟨((a+i)%10+p)::P,?_⟩
    simpa only [List.cons_append,padded_scan_cons,exitCarry]
      using congrArg (List.cons ((a+i)%10+p)) hP

private theorem phase2_final_scalar
    (x c q : Nat) (hc : c≤1) (hq : q≤1) (hSmall : x+c≤9)
    (hLast : 8+(x+c+x+q)/10+(x+c+x)%10=16) :
    (x=4 ∧ c=0) ∨ (x=8 ∧ c=1) := by
  have hcBit : c=0 ∨ c=1 := by omega
  have hqBit : q=0 ∨ q=1 := by omega
  have hxCases :
      x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨
      x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega
  rcases hxCases with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    rcases hcBit with rfl | rfl <;>
    rcases hqBit with rfl | rfl <;> omega

theorem phase1_final_source_choices
    (P Y : List Nat) (x : Nat)
    (hP : bounded P)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (P++[x]) 1 0))
    (hForward : exitCarry (P++[x]) 1=0)
    (hMap :
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (P++[x]) 1 0)
        0 0 4 8=Y++[16]) :
    (x=4 ∧ exitCarry P 1=0) ∨ (x=8 ∧ exitCarry P 1=1) := by
  let c := exitCarry P 1
  have hc : c≤1 := exit_bound P 1 (by decide) hP
  have hForwardCell : (x+c)/10=0 := by
    simpa only [exit_append,exitCarry] using hForward
  have hSmall : x+c≤9 := by omega
  have hxSmall : x<10 := by omega
  have hxQuot : x/10=0 := Nat.div_eq_of_lt hxSmall
  have hxMod : x%10=x := Nat.mod_eq_of_lt hxSmall
  have hxcMod : (x+c)%10=x+c := Nat.mod_eq_of_lt (by omega)
  have hRight : exitCarry ([x] : List Nat).reverse 0=0 := by
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
      exitCarry,Nat.add_zero] using hxQuot
  have hSingle :
      N152CarrySeparation.NeutralRunInverse.aligned [x] c 0=[x+c+x] := by
    change [(x+c)%10+(x+0)%10]=[x+c+x]
    rw [hxcMod,Nat.add_zero,hxMod]
  have hAligned :
      N152CarrySeparation.NeutralRunInverse.aligned (P++[x]) 1 0=
        N152CarrySeparation.NeutralRunInverse.aligned P 1 0++[x+c+x] := by
    have h := N152CarrySeparation.NeutralRunInverse.aligned_append P [x] 1 0
    rw [hRight,hSingle] at h
    exact h
  let U := N152CarrySeparation.NeutralRunInverse.aligned P 1 0
  have hU : bounded U := by
    intro z hz
    apply hImage z
    rw [hAligned]
    exact List.mem_append_left _ hz
  let q := exitCarry U 0
  have hq : q≤1 := exit_bound U 0 (by decide) hU
  have hMapExact : paddedScan (U++[x+c+x]) 0 0 4 8=Y++[16] := by
    simpa only [hAligned] using hMap
  obtain ⟨F,hF⟩ := padded_scan_last_cell U (x+c+x) 0 0 4 8
  have hLast :
      8+exitCarry (U++[x+c+x]) 0+((x+c+x)+0)%10=16 := by
    have h := congrArg (fun W : List Nat => W.reverse.headD 0) (hF.symm.trans hMapExact)
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,List.headD_cons] using h
  have hScalar : 8+(x+c+x+q)/10+(x+c+x)%10=16 := by
    simpa only [exit_append,exitCarry,Nat.add_zero] using hLast
  exact phase2_final_scalar x c q hc hq hSmall hScalar

theorem phase1_final_four_eight
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n) :
    PhaseOneThreeWholeState Q B n ∧
      ∃ P, (Q 1=P++[4] ∧ exitCarry P 1=0) ∨
        (Q 1=P++[8] ∧ exitCarry P 1=1) := by
  have h := hParent.2.2
  have hNonempty : Q 1≠[] := by
    intro hEmpty
    have hBad : (0 : Nat)=1 := by
      simpa only [hEmpty,List.reverse_nil,exitCarry] using h.one_reverse
    cases hBad
  cases hReverse : (Q 1).reverse with
  | nil =>
    have hEmpty : Q 1=[] := by
      have h := congrArg List.reverse hReverse
      simpa only [List.reverse_reverse,List.reverse_nil] using h
    exact False.elim (hNonempty hEmpty)
  | cons x R =>
    have hWord : Q 1=R.reverse++[x] := by
      have h := congrArg List.reverse hReverse
      simpa only [List.reverse_reverse,List.reverse_cons] using h
    have hR : bounded R.reverse := by
      intro z hz
      apply h.one_bounded z
      rw [hWord]
      exact List.mem_append_left _ hz
    have hImage :
        bounded (N152CarrySeparation.NeutralRunInverse.aligned (R.reverse++[x]) 1 0) := by
      rw [←hWord,←h.alignment]
      exact h.two_bounded
    have hForward : exitCarry (R.reverse++[x]) 1=0 := by
      rw [←hWord]
      exact h.one_forward
    have hMap :
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (R.reverse++[x]) 1 0)
          0 0 4 8=Q 3++[16] := by
      rw [←hWord]
      exact h.same_one_three_map
    have hChoices := phase1_final_source_choices R.reverse (Q 3) x hR hImage hForward hMap
    refine ⟨hParent,R.reverse,?_⟩
    rcases hChoices with ⟨rfl,hCarry⟩ | ⟨rfl,hCarry⟩
    · exact Or.inl ⟨hWord,hCarry⟩
    · exact Or.inr ⟨hWord,hCarry⟩

#print axioms UniformCapLeftTailDynamics.PhaseOneFinalFourEight.padded_scan_last_cell
#print axioms UniformCapLeftTailDynamics.PhaseOneFinalFourEight.phase2_final_scalar
#print axioms UniformCapLeftTailDynamics.PhaseOneFinalFourEight.phase1_final_source_choices
#print axioms UniformCapLeftTailDynamics.PhaseOneFinalFourEight.phase1_final_four_eight
end PhaseOneFinalFourEight
end UniformCapLeftTailDynamics
