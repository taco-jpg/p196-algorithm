import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenTwoCellBounds
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! The surviving v7/t10 row uses the same phase20 defect6 lower bound.
The existing odd-state classifier and nonnine inverse retain the actual
aligned source ports. The two low source coefficients are excluded;
both remaining complete J-tail scans and the original maps are kept.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySevenTenTwoCellBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwentyFourSixTenTenSources

macro "six_ten_ten_odd_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices))

theorem phase20_phase22_six_ten_ten_three_seven_sources
    (W U A J K : List Nat) (z : Nat)
    (hW : bounded W) (hU : bounded U) (hA : bounded A)
    (hUr : exitCarry U.reverse 1=0) (hUf : exitCarry U 1=1)
    (hAword : A=aligned U 1 1)
    (hJmap : J=paddedScan A 0 1 (exitCarry A.reverse 1) 4)
    (hJshape : J=z::K) (hz : z=3 ∨ z=7)
    (h20 : phase20Prefix W=(7::10::7::10::U)++[16]) :
    phase20Prefix W=(7::10::7::10::U)++[16] ∧
    A=aligned U 1 1 ∧
    J=paddedScan A 0 1 (exitCarry A.reverse 1) 4 ∧
      ∃ u B M, U=u::B ∧ bounded B ∧ bounded M ∧ B≠[] ∧
        exitCarry B.reverse 1=1 ∧ exitCarry B 0=1 ∧ M=aligned B 0 1 ∧
        ((z=3 ∧ u=5 ∧ A=12::M ∧
          K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4) ∨
         (z=7 ∧ u=7 ∧ A=16::M ∧
          K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4)) := by
  have hUne : U≠[] := by
    intro hn
    have hbad : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hUr
    exact (by decide : (1:Nat)≠0) hbad
  obtain ⟨u,B,hUshape⟩ : ∃ u B, U=u::B := by
    cases U with
    | nil => exact False.elim (hUne rfl)
    | cons u B => exact ⟨u,B,rfl⟩
  have hu : u≤18 := hU u (by rw [hUshape]; exact List.mem_cons_self)
  have hB : bounded B := by
    intro x hx
    apply hU x
    rw [hUshape]
    exact List.mem_cons_of_mem u hx
  let q := exitCarry B.reverse 1
  have hq : q≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hUquot : (u+q)/10=0 := by
    simpa only [hUshape,List.reverse_cons,exit_append,exitCarry,q] using hUr
  let a := (u+1)%10+(u+q)%10
  let M := aligned B ((u+1)/10) 1
  have hAshape : A=a::M := by
    simpa only [hUshape,aligned_cons,a,M,q] using hAword
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hM : bounded M := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry M.reverse 1
  have hr : r≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
  have hAr : exitCarry A.reverse 1=(a+r)/10 := by
    simp only [hAshape,List.reverse_cons,exit_append,exitCarry,r]
  have hcells : (a%10+(a+r)/10)::
      paddedScan M (a/10) 1 ((a+r)%10) 4=z::K := by
    have hh := hJmap.symm
    rw [hJshape,hAshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,r] using hh
  have hhead : a%10+(a+r)/10=z := (List.cons.inj hcells).1
  have hcut : paddedScan M (a/10) 1 ((a+r)%10) 4=K :=
    (List.cons.inj hcells).2
  have hzOdd : z=1 ∨ z=3 ∨ z=5 ∨ z=7 ∨ z=9 := by
    rcases hz with h3|h7
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h7)))
  have hChoices := six_ten_ten_odd_choices a r 0 z ha hr (by decide) hzOdd
    (by simpa only [Nat.add_zero] using hhead)
  have hBounds := phase20_seven_ten_two_head_bounds W U 7 10 hW
    (by decide) (by decide) (by decide) (by decide) h20
  have huLower : (6:Nat)≤u+1 := by
    simpa only [hUshape,List.cons_append,List.headD_cons,
      Nat.reduceSub,Nat.reduceAdd] using hBounds.2.1
  rcases hz with hz3|hz7
  · rcases hChoices.1 with haLow|haHigh
    · have ha3 : a=3 := haLow.trans hz3
      have hn : a≠9 := by rw [ha3]; decide
      have hSource := nonnine_cell_unique u 1 1 q 0 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using ha3) hn
      have hbad : (6:Nat)≤2 := by
        simpa only [hSource.1,Nat.reduceAdd] using huLower
      exact False.elim ((by decide : ¬(6:Nat)≤2) hbad)
    · have ha12 : a=12 := by simpa only [hz3,Nat.reduceAdd] using haHigh
      have hn : a≠9 := by rw [ha12]; decide
      have hSource := nonnine_cell_unique u 5 1 q 1 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using ha12) hn
      have hMf : M=aligned B 0 1 := by
        simp only [M,hSource.1,Nat.reduceAdd,Nat.reduceDiv]
      have hBf : exitCarry B 0=1 := by
        simpa only [hUshape,hSource.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUf
      have hBne : B≠[] := by
        intro hn
        have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hBf
        exact (by decide : (0:Nat)≠1) hbad
      have hmod : (12+r)%10=2+r := by omega
      have hKmap : K=paddedScan M 1 1 (2+r) 4 := by
        simpa only [ha12,Nat.reduceDiv,hmod] using hcut.symm
      exact ⟨h20,hAword,hJmap,u,B,M,hUshape,hB,hM,hBne,hSource.2,hBf,hMf,
        Or.inl ⟨hz3,hSource.1,by simpa only [ha12] using hAshape,hKmap⟩⟩
  · rcases hChoices.1 with haLow|haHigh
    · have ha7 : a=7 := haLow.trans hz7
      have hn : a≠9 := by rw [ha7]; decide
      have hSource := nonnine_cell_unique u 3 1 q 0 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using ha7) hn
      have hbad : (6:Nat)≤4 := by
        simpa only [hSource.1,Nat.reduceAdd] using huLower
      exact False.elim ((by decide : ¬(6:Nat)≤4) hbad)
    · have ha16 : a=16 := by simpa only [hz7,Nat.reduceAdd] using haHigh
      have hn : a≠9 := by rw [ha16]; decide
      have hSource := nonnine_cell_unique u 7 1 q 1 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using ha16) hn
      have hMf : M=aligned B 0 1 := by
        simp only [M,hSource.1,Nat.reduceAdd,Nat.reduceDiv]
      have hBf : exitCarry B 0=1 := by
        simpa only [hUshape,hSource.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUf
      have hBne : B≠[] := by
        intro hn
        have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hBf
        exact (by decide : (0:Nat)≠1) hbad
      have hmod : (16+r)%10=6+r := by omega
      have hKmap : K=paddedScan M 1 1 (6+r) 4 := by
        simpa only [ha16,Nat.reduceDiv,hmod] using hcut.symm
      exact ⟨h20,hAword,hJmap,u,B,M,hUshape,hB,hM,hBne,hSource.2,hBf,hMf,
        Or.inr ⟨hz7,hSource.1,by simpa only [ha16] using hAshape,hKmap⟩⟩

#print axioms phase20_phase22_six_ten_ten_three_seven_sources
end PhaseTwentyTwentyFourSixTenTenSources
end UniformCapLeftTailDynamics
