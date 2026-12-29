import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse
import Lean.PrivateName

/-! The surviving v3/t0 row keeps the SAME U/A/J/K words.
The accepted odd-state and nonnine classifiers give four correlated
next-source rows. Both exits of the actual suffix are retained; no
reflected outlet of A is assumed. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoSixTenZeroThreeSevenSources

macro "six_ten_zero_odd_choices" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
    `UniformCapLeftTailDynamics.PhaseThirtySixCommonInverseSources.odd_source_state_choices))

abbrev SixTenZeroNextRows (U A K : List Nat) (z : Nat) : Prop :=
  ∃ u B M, U=u::B ∧ bounded B ∧ bounded M ∧ B≠[] ∧
    exitCarry B 0=1 ∧ M=aligned B 0 1 ∧
    ((z=3 ∧ u=1 ∧ exitCarry B.reverse 1=1 ∧ A=3::M ∧
      K=paddedScan M 0 1 (3+exitCarry M.reverse 1) 4) ∨
     (z=3 ∧ u=6 ∧ exitCarry B.reverse 1=0 ∧ A=12::M ∧
      K=paddedScan M 1 1 (2+exitCarry M.reverse 1) 4) ∨
     (z=7 ∧ u=3 ∧ exitCarry B.reverse 1=1 ∧ A=7::M ∧
      K=paddedScan M 0 1 (7+exitCarry M.reverse 1) 4) ∨
     (z=7 ∧ u=8 ∧ exitCarry B.reverse 1=0 ∧ A=16::M ∧
      K=paddedScan M 1 1 (6+exitCarry M.reverse 1) 4))

theorem phase22_six_ten_zero_three_seven_sources
    (U A J K : List Nat) (z : Nat)
    (hU : bounded U) (hA : bounded A)
    (hUr : exitCarry U.reverse 1=0) (hUf : exitCarry U 0=1)
    (hAword : A=aligned U 0 1)
    (hJmap : J=paddedScan A 0 1 (exitCarry A.reverse 1) 4)
    (hJshape : J=z::K) (hz : z=3 ∨ z=7) :
    A=aligned U 0 1 ∧
    J=paddedScan A 0 1 (exitCarry A.reverse 1) 4 ∧
    J=z::K ∧ SixTenZeroNextRows U A K z := by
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
  let a := u%10+(u+q)%10
  let M := aligned B (u/10) 1
  have hAshape : A=a::M := by
    simpa only [hUshape,aligned_cons,Nat.add_zero,a,M,q] using hAword
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hM : bounded M := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry M.reverse 1
  have hr : r≤1 := exit_bound M.reverse 1 (by decide)
    (fun x hx => hM x (List.mem_reverse.mp hx))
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
  have hChoices := six_ten_zero_odd_choices a r 0 z ha hr (by decide) hzOdd
    (by simpa only [Nat.add_zero] using hhead)
  rcases hz with hz3|hz7
  · rcases hChoices.1 with haLow|haHigh
    · have ha3 : a=3 := haLow.trans hz3
      have hn : a≠9 := by rw [ha3]; decide
      have hSource := nonnine_cell_unique u 1 0 q 1 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ha3) hn
      have hMword : M=aligned B 0 1 := by
        simp only [M,hSource.1,Nat.reduceDiv]
      have hBf : exitCarry B 0=1 := by
        simpa only [hUshape,hSource.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUf
      have hBne : B≠[] := by
        intro hn
        have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hBf
        exact (by decide : (0:Nat)≠1) hbad
      have hmod : (3+r)%10=3+r := Nat.mod_eq_of_lt (by omega)
      have hKmap : K=paddedScan M 0 1 (3+r) 4 := by
        simpa only [ha3,Nat.reduceDiv,hmod] using hcut.symm
      exact ⟨hAword,hJmap,hJshape,u,B,M,hUshape,hB,hM,hBne,hBf,hMword,
        Or.inl ⟨hz3,hSource.1,hSource.2,by simpa only [ha3] using hAshape,hKmap⟩⟩
    · have ha12 : a=12 := by simpa only [hz3,Nat.reduceAdd] using haHigh
      have hn : a≠9 := by rw [ha12]; decide
      have hSource := nonnine_cell_unique u 6 0 q 0 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ha12) hn
      have hMword : M=aligned B 0 1 := by
        simp only [M,hSource.1,Nat.reduceDiv]
      have hBf : exitCarry B 0=1 := by
        simpa only [hUshape,hSource.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUf
      have hBne : B≠[] := by
        intro hn
        have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hBf
        exact (by decide : (0:Nat)≠1) hbad
      have hmod : (12+r)%10=2+r := by omega
      have hKmap : K=paddedScan M 1 1 (2+r) 4 := by
        simpa only [ha12,Nat.reduceDiv,hmod] using hcut.symm
      exact ⟨hAword,hJmap,hJshape,u,B,M,hUshape,hB,hM,hBne,hBf,hMword,
        Or.inr (Or.inl ⟨hz3,hSource.1,hSource.2,by simpa only [ha12] using hAshape,hKmap⟩)⟩
  · rcases hChoices.1 with haLow|haHigh
    · have ha7 : a=7 := haLow.trans hz7
      have hn : a≠9 := by rw [ha7]; decide
      have hSource := nonnine_cell_unique u 3 0 q 1 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ha7) hn
      have hMword : M=aligned B 0 1 := by
        simp only [M,hSource.1,Nat.reduceDiv]
      have hBf : exitCarry B 0=1 := by
        simpa only [hUshape,hSource.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUf
      have hBne : B≠[] := by
        intro hn
        have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hBf
        exact (by decide : (0:Nat)≠1) hbad
      have hmod : (7+r)%10=7+r := Nat.mod_eq_of_lt (by omega)
      have hKmap : K=paddedScan M 0 1 (7+r) 4 := by
        simpa only [ha7,Nat.reduceDiv,hmod] using hcut.symm
      exact ⟨hAword,hJmap,hJshape,u,B,M,hUshape,hB,hM,hBne,hBf,hMword,
        Or.inr (Or.inr (Or.inl ⟨hz7,hSource.1,hSource.2,
          by simpa only [ha7] using hAshape,hKmap⟩))⟩
    · have ha16 : a=16 := by simpa only [hz7,Nat.reduceAdd] using haHigh
      have hn : a≠9 := by rw [ha16]; decide
      have hSource := nonnine_cell_unique u 8 0 q 0 hu (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hUquot)
        (by simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using ha16) hn
      have hMword : M=aligned B 0 1 := by
        simp only [M,hSource.1,Nat.reduceDiv]
      have hBf : exitCarry B 0=1 := by
        simpa only [hUshape,hSource.1,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hUf
      have hBne : B≠[] := by
        intro hn
        have hbad : (0:Nat)=1 := by simpa only [hn,exitCarry] using hBf
        exact (by decide : (0:Nat)≠1) hbad
      have hmod : (16+r)%10=6+r := by omega
      have hKmap : K=paddedScan M 1 1 (6+r) 4 := by
        simpa only [ha16,Nat.reduceDiv,hmod] using hcut.symm
      exact ⟨hAword,hJmap,hJshape,u,B,M,hUshape,hB,hM,hBne,hBf,hMword,
        Or.inr (Or.inr (Or.inr ⟨hz7,hSource.1,hSource.2,
          by simpa only [ha16] using hAshape,hKmap⟩))⟩

#print axioms phase22_six_ten_zero_three_seven_sources
end PhaseTwentyTwoSixTenZeroThreeSevenSources
end UniformCapLeftTailDynamics
