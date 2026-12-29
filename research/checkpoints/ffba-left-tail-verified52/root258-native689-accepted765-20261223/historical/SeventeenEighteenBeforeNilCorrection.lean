import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoThirteenEightFourSourceRefinement
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoAlignedNineReverseZeroSources
import Lean.PrivateName

/-! Refine the SAME phase20/22 source in the actual 17,18 row.
The excess cell and aligned scalar suppliers are reused unchanged.
Every source, reflected carry, terminal pad and original map is retained.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseTwentyFourSevenNextTenFifteenSources
open PhaseTwentyTwoAlignedNineReverseZeroSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoSeventeenEighteenSourceRefinement

macro "seventeen_eighteen_normal_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyFourSixteenPairSources
    `UniformCapLeftTailDynamics.PhaseTwentyTwoTwentyFourSixteenPairSources.padded_four_normal_cut))
macro "seventeen_eighteen_nonterminal_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourSevenPairsSources
    `UniformCapLeftTailDynamics.PhaseTwentyFourSevenPairsSources.padded_nonterminal_cut))
macro "seventeen_eighteen_excess_cell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.excess_ten_cell))
macro "seventeen_eighteen_aligned_source" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoThirteenEightFourSourceRefinement
    `UniformCapLeftTailDynamics.PhaseTwentyTwoThirteenEightFourSourceRefinement.aligned_low_zero_source))

private theorem padded_four_excess_cut
    (P E : List Nat) (i p b : Nat)
    (hP : bounded P) (hi : i≤1) (hEne : E≠[])
    (hstate : p+i=b+exitCarry P.reverse 1)
    (hmap : (b+10)::E=paddedScan P i 1 p 4) :
    ∃ G, P=9::G ∧ bounded G ∧ i=0 ∧ exitCarry G.reverse 1=1 ∧
      E=paddedScan G 0 1 0 4 := by
  obtain ⟨a,G,hPshape,hG,ha,hiNext,hhead,hcut⟩ :=
    seventeen_eighteen_nonterminal_cut P E i 1 p 4 (b+10) hP hi hEne hmap
  have hr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hs : p+i=b+(a+exitCarry G.reverse 1)/10 := by
    simpa only [hPshape,List.reverse_cons,exit_append,exitCarry] using hstate
  have hc := seventeen_eighteen_excess_cell a i (exitCarry G.reverse 1)
    p b ha hi hr hs hhead.symm
  refine ⟨G,by simpa only [hc.1] using hPshape,hG,hc.2.1,hc.2.2,?_⟩
  simpa only [hc.1,hc.2.1,hc.2.2,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hcut

private theorem aligned_nine_reverse_one_low_sources
    (R N G : List Nat) (hR : bounded R)
    (hRr : exitCarry R.reverse 1=1)
    (hNword : N=aligned R 0 1) (hNshape : N=9::G) :
    ∃ x S, R=x::S ∧ bounded S ∧ (x=9 ∨ x=14) ∧
      exitCarry S.reverse 1=1 ∧ G=aligned S (x/10) 1 := by
  cases R with
  | nil =>
    have hbad : ([] : List Nat)=9::G := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hNword.symm.trans hNshape
    exact False.elim (List.noConfusion hbad)
  | cons x S =>
    have hx : x≤18 := hR x List.mem_cons_self
    have hS : bounded S := fun a ha => hR a (List.mem_cons_of_mem x ha)
    let r := exitCarry S.reverse 1
    have hr : r≤1 := exit_bound S.reverse 1 (by decide)
      (fun a ha => hS a (List.mem_reverse.mp ha))
    have hquot : (x+r)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hRr
    have hCells : 9::G=(x%10+(x+r)%10)::aligned S (x/10) 1 := by
      simpa only [aligned_cons,Nat.add_zero,r] using hNshape.symm.trans hNword
    have hHead : x%10+(x+r)%10=9 := (List.cons.inj hCells).1.symm
    have hn := (neutral_cell x 0 r hx (by decide) hr).mp
      (by simpa only [Nat.add_zero] using hHead)
    rw [hquot] at hn
    have hxRows : x=9 ∨ x=14 := by
      rcases hn with hHold|hMove
      · exact Or.inl hHold.1
      · exact Or.inr hMove.1
    have hr1 : r=1 := by
      rcases hxRows with hx9|hx14 <;> omega
    exact ⟨x,S,rfl,hS,hxRows,hr1,(List.cons.inj hCells).2⟩

theorem phase20_phase22_seventeen_eighteen_sources
    (C P H A : List Nat) (hC : bounded C) (hP : bounded P) (hH : bounded H)
    (hCr : exitCarry C.reverse 1=0) (hPword : P=aligned C 0 1)
    (hState : Terminal16State C 1)
    (hMap : 17::18::H=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4)
    (hHr : exitCarry H.reverse 1=0) (hHword : aligned H 1 1=9::A) :
    Terminal16State C 1 ∧ exitCarry C.reverse 1=0 ∧
    P=aligned C 0 1 ∧
    17::18::H=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
    exitCarry H.reverse 1=0 ∧ aligned H 1 1=9::A ∧
      ∃ S F T, bounded S ∧ bounded F ∧ bounded T ∧
        C=4::4::9::S ∧ exitCarry S.reverse 1=1 ∧ Terminal16State S 8 ∧
        F=aligned S 0 1 ∧ exitCarry F.reverse 1=1 ∧
        H=9::T ∧ exitCarry T.reverse 1=0 ∧
        T=paddedScan F 0 1 0 4 ∧ A=aligned T 1 1 := by
  refine ⟨hState,hCr,hPword,hMap,hHr,hHword,?_⟩
  obtain ⟨_,_,x,T,hHshape,hT,hx,hAword,hHrows⟩ :=
    aligned_nine_reverse_zero_sources H A 1 hH (by decide) hHr hHword
  have hHdata : (x=4 ∨ x=9) ∧ exitCarry T.reverse 1=0 := by
    rcases hHrows with h0|h1
    · exact False.elim ((by decide : (1:Nat)≠0) h0.1)
    · exact h1.2
  have hHne : H≠[] := by
    rw [hHshape]
    intro hz
    cases hz
  obtain ⟨a,G,hPshape,hG,ha,hi,hCut,hStep⟩ :=
    seventeen_eighteen_normal_cut P (18::H) 1
      (8+exitCarry P.reverse 1) 9 17 hP (by decide)
      (by intro hz; cases hz) (by omega) hMap (by decide) (by decide)
  have hrG : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hChoices := even_source_state_choices a 1 (exitCarry G.reverse 1) 8
    ha (by decide) hrG (Or.inr (Or.inr (Or.inr rfl)))
    (by simpa only [Nat.reduceSub] using hStep)
  have ha8 : a=8 := by
    rcases hChoices.1 with h8|h17
    · exact h8
    · have hm : (17+exitCarry G.reverse 1)%10=7+exitCarry G.reverse 1 := by omega
      have h17cut : (8+10)::H=paddedScan G 1 1
          (7+exitCarry G.reverse 1) 4 := by
        simpa only [h17,Nat.reduceAdd,Nat.reduceDiv,hm] using hCut
      obtain ⟨N,hNshape,hN,hbad,hNr,hZero⟩ :=
        padded_four_excess_cut G H 1 (7+exitCarry G.reverse 1) 8
          hG (by decide) hHne (by omega) h17cut
      exact False.elim ((by decide : (1:Nat)≠0) hbad)
  have hP8 : P=8::G := by simpa only [ha8] using hPshape
  obtain ⟨S0,hS0,hC4,hS0r,hGword⟩ :=
    seventeen_eighteen_aligned_source C P G 4 0 hC (by decide) (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hCr)
      hPword (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hP8) (by decide)
  have hGword0 : G=aligned S0 0 1 := by
    simpa only [Nat.reduceDiv] using hGword
  have hm8 : (8+exitCarry G.reverse 1)%10=8+exitCarry G.reverse 1 := by omega
  have h8cut : (8+10)::H=paddedScan G 0 1 (8+exitCarry G.reverse 1) 4 := by
    simpa only [ha8,Nat.reduceAdd,Nat.reduceDiv,hm8] using hCut
  obtain ⟨N,hG9,hN,_,hNr,hZero⟩ :=
    padded_four_excess_cut G H 0 (8+exitCarry G.reverse 1) 8
      hG (by decide) hHne (by omega) h8cut
  obtain ⟨_,_,c,R,hS0shape,hR,hc,hNword,hS0rows⟩ :=
    aligned_nine_reverse_zero_sources S0 N 0 hS0 (by decide) hS0r
      (hGword0.symm.trans hG9)
  have hS0data : c=4 ∧ exitCarry R.reverse 1=1 := by
    rcases hS0rows with h0|h1
    · exact h0.2
    · exact False.elim ((by decide : (0:Nat)≠1) h1.1)
  have hS04 : S0=4::R := by simpa only [hS0data.1] using hS0shape
  have hNword0 : N=aligned R 0 1 := by
    simpa only [hS0data.1,Nat.add_zero,Nat.reduceDiv] using hNword
  have hS0state : Terminal16State S0 3 := by
    have hh : Terminal16State (4::S0) 1 := by simpa only [hC4] using hState
    simpa only [Nat.reduceSub] using
      terminal16_normal_step S0 1 4 hh (by decide) (by decide)
  have hRstate : Terminal16State R 1 := by
    have hh : Terminal16State (4::R) 3 := by simpa only [hS04] using hS0state
    simpa only [Nat.reduceSub] using
      terminal16_normal_step R 3 4 hh (by decide) (by decide)
  have hRbound := (terminal16_head_bounds R 1 hRstate).2
  cases N with
  | nil =>
    have hh := congrArg (fun L : List Nat => L.headD 0)
      (hHshape.symm.trans hZero)
    change x=5 at hh
    rcases hHdata.1 with hx4|hx9
    · exact False.elim ((by decide : (4:Nat)≠5) (hx4.symm.trans hh))
    · exact False.elim ((by decide : (9:Nat)≠5) (hx9.symm.trans hh))
  | cons n F =>
    have hn : n≤18 := hN n List.mem_cons_self
    have hF : bounded F := fun z hz => hN z (List.mem_cons_of_mem n hz)
    have hhead : x=n%10 := by
      have hh := congrArg (fun L : List Nat => L.headD 0)
        (hHshape.symm.trans hZero)
      simpa only [padded_scan_cons,List.headD_cons,Nat.add_zero] using hh
    rcases hHdata.1 with hx4|hx9
    · have hnMod : n%10=4 := hhead.symm.trans hx4
      have hnCases : n=4 ∨ n=14 := by omega
      rcases hnCases with rfl|rfl
      · obtain ⟨S,hS,hR12,hSr,hFword⟩ :=
          seventeen_eighteen_aligned_source R (4::F) F 12 0 hR
            (by decide) (by decide)
            (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hS0data.2)
            hNword0 rfl (by decide)
        have hbad : (12:Nat)≤11 := by
          simpa only [hR12,List.cons_append,List.headD_cons,Nat.reduceAdd] using hRbound
        exact False.elim ((by decide : ¬((12:Nat)≤11)) hbad)
      · obtain ⟨S,hS,hR17,hSr,hFword⟩ :=
          seventeen_eighteen_aligned_source R (14::F) F 17 0 hR
            (by decide) (by decide)
            (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hS0data.2)
            hNword0 rfl (by decide)
        have hbad : (17:Nat)≤11 := by
          simpa only [hR17,List.cons_append,List.headD_cons,Nat.reduceAdd] using hRbound
        exact False.elim ((by decide : ¬((17:Nat)≤11)) hbad)
    · have hnMod : n%10=9 := hhead.symm.trans hx9
      have hn9 : n=9 := by omega
      subst n
      obtain ⟨r,S,hRshape,hS,hrRows,hSr,hFword⟩ :=
        aligned_nine_reverse_one_low_sources R (9::F) F hR hS0data.2 hNword0 rfl
      have hr9 : r=9 := by
        rcases hrRows with hr9|hr14
        · exact hr9
        · have hR14 : R=14::S := by simpa only [hr14] using hRshape
          have hbad : (14:Nat)≤11 := by
            simpa only [hR14,List.cons_append,List.headD_cons,Nat.reduceAdd] using hRbound
          exact False.elim ((by decide : ¬((14:Nat)≤11)) hbad)
      have hR9 : R=9::S := by simpa only [hr9] using hRshape
      have hSstate : Terminal16State S 8 := by
        have hh : Terminal16State (9::S) 1 := by simpa only [hR9] using hRstate
        simpa only [Nat.reduceSub] using
          terminal16_normal_step S 1 9 hh (by decide) (by decide)
      have hFword0 : F=aligned S 0 1 := by
        simpa only [hr9,Nat.reduceDiv] using hFword
      have hFrBound : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
        (fun z hz => hF z (List.mem_reverse.mp hz))
      have hFr1 : exitCarry F.reverse 1=1 := by
        have hh : (9+exitCarry F.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hNr
        omega
      have hH9 : H=9::T := by simpa only [hx9] using hHshape
      have hCells : 9::T=9::paddedScan F 0 1 0 4 := by
        simpa only [padded_scan_cons,hFr1,Nat.add_zero,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod] using hH9.symm.trans hZero
      have hAword1 : A=aligned T 1 1 := by
        simpa only [hx9,Nat.reduceAdd,Nat.reduceDiv] using hAword
      exact ⟨S,F,T,hS,hF,hT,by simpa only [hS04,hR9] using hC4,
        hSr,hSstate,hFword0,hFr1,hH9,hHdata.2,(List.cons.inj hCells).2,hAword1⟩

#print axioms padded_four_excess_cut
#print axioms aligned_nine_reverse_one_low_sources
#print axioms phase20_phase22_seventeen_eighteen_sources
end PhaseTwentyTwoSeventeenEighteenSourceRefinement
end UniformCapLeftTailDynamics
