import P196.UniformCapLeftTailDynamics.RootEightPhaseTenInletZeroStateZeroPrefix

/-! A complete phase10 obstruction for state3 with a small actual pad.
The source suffix [16,16] and the target suffix [10] remain unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTenStateThreePositiveTargetObstruction

theorem state_three_inlet_one_base_one_positive_target_impossible
    (X Y : List Nat) (hX : bounded X) (hY : bounded Y)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hTerminal : Terminal16State (X++[16,16]) 3)
    (hSourceReverse : exitCarry X.reverse 1=1)
    (hTargetReverse : exitCarry Y.reverse 1=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
      Y++[10]) : False := by
  cases X with
  | nil =>
    have hh := (terminal16_head_bounds ([]++[16,16]) 3 hTerminal).2
    simp only [List.nil_append,List.cons_append,List.headD_cons,Nat.reduceAdd] at hh
    omega
  | cons x A =>
    have hA : bounded A := fun z hz => hX z (List.mem_cons_of_mem x hz)
    have hx : x≤13 := by
      have hh := (terminal16_head_bounds ((x::A)++[16,16]) 3 hTerminal).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun z hz => hA z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSourceReverse
    cases Y with
    | nil =>
      have hh := congrArg List.length hMap
      rw [padded_scan_length,aligned_length] at hh
      simp only [List.nil_append,List.length_cons,List.length_nil] at hh
      omega
    | cons y D =>
      have hD : bounded D := fun z hz => hY z (List.mem_cons_of_mem y hz)
      let v := exitCarry D.reverse 1
      have hv : v≤1 := exit_bound D.reverse 1 (by decide)
        (fun z hz => hD z (List.mem_reverse.mp hz))
      have hTargetCell : (y+v)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,v] using hTargetReverse
      have hyNine : 9≤y := by omega
      let g := x%10+(x+s)%10
      let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
      have hAligned :
          N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
        simp only [aligned_cons,Nat.add_zero,g,G,s]
      have hG : bounded G := fun z hz => hImage z
        (by rw [hAligned]; exact List.mem_cons_of_mem g hz)
      let u := exitCarry G.reverse 1
      have hu : u≤1 := exit_bound G.reverse 1 (by decide)
        (fun z hz => hG z (List.mem_reverse.mp hz))
      have hHead : (g+1)%10+(1+(g+u)/10)=y := by
        have hh := congrArg (fun Z : List Nat => Z.headD 0) hMap
        simpa only [hAligned,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,List.cons_append,List.headD_cons,u] using hh
      have hThirteen : x=13 ∧ s=1 := by
        by_cases hxNine : x=9
        · have hsOne : s=1 := by omega
          have hgNine : g=9 := by
            simp only [g,hxNine,hsOne,Nat.reduceAdd,Nat.reduceMod]
          have hBad : (9+1)%10+(1+(9+u)/10)=y := by
            simpa only [hgNine] using hHead
          omega
        · have hxTen : 10≤x := by omega
          have hmX : x%10=x-10 := by omega
          have hmXS : (x+s)%10=x+s-10 := by omega
          have hgFormula : g=2*x+s-20 := by
            dsimp only [g]
            omega
          have hgSeven : g≤7 := by omega
          have hMod : (g+1)%10=g+1 := by omega
          have hDiv : (g+u)/10=0 := by omega
          constructor <;> omega
      obtain ⟨hxThirteen,hsOne⟩ := hThirteen
      have hTailBound : bounded (A++[16,16]) := by
        intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact hA z hz
        · have hzSixteen : z=16 := by
            simpa only [List.mem_cons,List.mem_singleton,or_self] using hz
          rw [hzSixteen]
          decide
      have hState : Terminal16State ((3+10)::(A++[16,16])) 3 := by
        simpa only [hxThirteen,List.cons_append,Nat.reduceAdd] using hTerminal
      have hTailReverse : exitCarry (A++[16,16]).reverse 1=1 := by
        rw [BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one]
        exact hsOne
      exact terminal16_excess_reverse_impossible
        (A++[16,16]) 3 hState hTailBound hTailReverse

end PhaseTenStateThreePositiveTargetObstruction
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseTenStateThreePositiveTargetObstruction.state_three_inlet_one_base_one_positive_target_impossible
