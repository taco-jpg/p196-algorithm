import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenZeroThreeTwelveCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSevenNextTenFifteenSources

/-! Second SAME-word cut for u3/K12. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyFourSevenNextTenFifteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwentyFourSixTenZeroThreeTwelveSecondCut

theorem three_twelve_second_cut
    (E M D : List Nat) (hE : bounded E) (hM : bounded M)
    (hState : Terminal16State E 9) (hEr : exitCarry E.reverse 1=1)
    (hMword : M=aligned E 1 1)
    (hmap : 7::D=paddedScan M 0 1 (5+exitCarry M.reverse 1) 4) :
    D.headD 0≤12 ∧ ∃ A T, bounded A ∧ bounded T ∧ T=aligned A 1 1 ∧
      ((E=10::A ∧ exitCarry A.reverse 1=1 ∧ Terminal16State A 1 ∧
        M=2::T ∧ D=paddedScan T 0 1 (2+exitCarry T.reverse 1) 4) ∨
       (E=15::A ∧ exitCarry A.reverse 1=0 ∧ Terminal16State A 6 ∧
        M=11::T ∧ D=paddedScan T 1 1 (1+exitCarry T.reverse 1) 4)) := by
  have hMne : M≠[] := by
    intro hn
    have hbad : (7:Nat)=10 := by
      simpa only [hn,paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        Nat.reduceAdd] using congrArg (fun X : List Nat => X.headD 0) hmap
    exact (by decide : (7:Nat)≠10) hbad
  have hEne := aligned_source_nonempty E M 1 hMword hMne
  obtain ⟨e,A,n,T,q,hEshape,he,hA,hqword,hq,hnWord,hMshape,hn,hT,hTword⟩ :=
    aligned_first_cell E M 1 hE hM hMword hEne
  have hquot : (e+q)/10=1 := by
    simpa only [hEshape,List.reverse_cons,exit_append,exitCarry,←hqword] using hEr
  let r := exitCarry T.reverse 1
  have hr : r≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hcells : 7::D=(n%10+(5+(n+r)/10))::
      paddedScan T (n/10) 1 ((n+r)%10) 4 := by
    have hh := hmap
    rw [hMshape,padded_scan_cons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry,Nat.add_zero,r] using hh
  have hhead : 7=n%10+(5+(n+r)/10) := (List.cons.inj hcells).1
  have hcut : D=paddedScan T (n/10) 1 ((n+r)%10) 4 := (List.cons.inj hcells).2
  have hs : (n+0)%10+(n+r)/10=2+0 := by omega
  have hc := even_source_state_choices n r 0 2 hn hr (by decide) (Or.inl rfl) hs
  rcases hc.1 with hn2|hnHigh
  · have hnot : (e+1)%10+(e+q)%10≠9 := by rw [←hnWord,hn2]; decide
    have hsource := nonnine_cell_unique e 10 1 q 1 he (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hnWord.symm.trans hn2) hnot
    have hE10 : E=10::A := by simpa only [hsource.1] using hEshape
    have hAr : exitCarry A.reverse 1=1 := hqword.symm.trans hsource.2
    have hTword' : T=aligned A 1 1 := by
      simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hTword
    have hStateA : Terminal16State A 1 := by
      have hh := terminal16_normal_step A 9 10
        (by simpa only [hE10] using hState) (by decide) (by decide)
      simpa only [Nat.reduceSub] using hh
    have hmod : (2+r)%10=2+r := Nat.mod_eq_of_lt (by omega)
    have hDmap : D=paddedScan T 0 1 (2+r) 4 := by
      simpa only [hn2,Nat.reduceDiv,hmod] using hcut
    have hUpper : D.headD 0≤12 := by
      have hh := (scan4_head_bounds T 0 1 (2+r) (by decide)).2
      rw [←hDmap] at hh
      omega
    exact ⟨hUpper,A,T,hA,hT,hTword',Or.inl
      ⟨hE10,hAr,hStateA,by simpa only [hn2] using hMshape,hDmap⟩⟩
  · have hn11 : n=11 := by simpa only [Nat.reduceAdd] using hnHigh
    have hnot : (e+1)%10+(e+q)%10≠9 := by rw [←hnWord,hn11]; decide
    have hsource := nonnine_cell_unique e 15 1 q 0 he (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hquot)
      (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hnWord.symm.trans hn11) hnot
    have hE15 : E=15::A := by simpa only [hsource.1] using hEshape
    have hAr : exitCarry A.reverse 1=0 := hqword.symm.trans hsource.2
    have hTword' : T=aligned A 1 1 := by
      simpa only [hsource.1,Nat.reduceAdd,Nat.reduceDiv] using hTword
    have hStateA : Terminal16State A 6 := by
      have hh := terminal16_normal_step A 9 15
        (by simpa only [hE15] using hState) (by decide) (by decide)
      simpa only [Nat.reduceSub] using hh
    have hmod : (11+r)%10=1+r := by omega
    have hDmap : D=paddedScan T 1 1 (1+r) 4 := by
      simpa only [hn11,Nat.reduceDiv,hmod] using hcut
    have hUpper : D.headD 0≤12 := by
      have hh := (scan4_head_bounds T 1 1 (1+r) (by decide)).2
      rw [←hDmap] at hh
      omega
    exact ⟨hUpper,A,T,hA,hT,hTword',Or.inr
      ⟨hE15,hAr,hStateA,by simpa only [hn11] using hMshape,hDmap⟩⟩

#print axioms three_twelve_second_cut
end PhaseTwentyTwentyFourSixTenZeroThreeTwelveSecondCut
end UniformCapLeftTailDynamics
