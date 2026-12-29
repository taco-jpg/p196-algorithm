import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyEightOneNineReverseZeroObstruction
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyFourSixteenPairSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling
import Lean.PrivateName

/-! The SAME phase22 prefix13,8,4 forces phase20 residual prefix2,6.
Both rejected source routes retain their true reverse ports. The2,2,0
route applies the complete one/nine terminal16 obstruction.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseTwentySevenTenFiveDeficit PhaseThirtyEightOneNineReverseZeroObstruction
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyFourSevenNextTenFifteenSources
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "thirteen_eight_four_normal_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoTwentyFourSixteenPairSources
    `UniformCapLeftTailDynamics.PhaseTwentyTwoTwentyFourSixteenPairSources.padded_four_normal_cut))

namespace PhaseTwentyTwoThirteenEightFourSourceRefinement

private theorem aligned_low_zero_source
    (C P G : List Nat) (c q : Nat) (hC : bounded C)
    (hc : c≤18) (hq : q≤1)
    (hCr : exitCarry C.reverse 1=(c+q)/10)
    (hPword : P=aligned C 0 1)
    (hPshape : P=(c%10+(c+q)%10)::G)
    (hNonNeutral : c%10+(c+q)%10≠9) :
    ∃ R, bounded R ∧ C=c::R ∧ exitCarry R.reverse 1=q ∧
      G=aligned R (c/10) 1 := by
  cases C with
  | nil =>
    have hbad : ([] : List Nat)=(c%10+(c+q)%10)::G := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hPword.symm.trans hPshape
    exact False.elim (List.noConfusion hbad)
  | cons x R =>
    have hx : x≤18 := hC x List.mem_cons_self
    have hR : bounded R := fun a ha => hC a (List.mem_cons_of_mem x ha)
    let r := exitCarry R.reverse 1
    have hr : r≤1 := exit_bound R.reverse 1 (by decide)
      (fun a ha => hR a (List.mem_reverse.mp ha))
    have hquot : (x+r)/10=(c+q)/10 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hCr
    have hCells : (c%10+(c+q)%10)::G=
        (x%10+(x+r)%10)::aligned R (x/10) 1 := by
      simpa only [aligned_cons,Nat.add_zero,r] using hPshape.symm.trans hPword
    have hHead : x%10+(x+r)%10=c%10+(c+q)%10 :=
      (List.cons.inj hCells).1.symm
    have hNon : x%10+(x+r)%10≠9 :=
      fun hz => hNonNeutral (hHead.symm.trans hz)
    have hUnique := nonnine_cell_unique x c 0 r q hx hc (by decide) hr hq
      hquot (by simpa only [Nat.add_zero] using hHead)
      (by simpa only [Nat.add_zero] using hNon)
    have hTail : G=aligned R (c/10) 1 := by
      simpa only [hUnique.1] using (List.cons.inj hCells).2
    exact ⟨R,hR,by simpa only [hUnique.1],hUnique.2,hTail⟩

private theorem aligned_zero_image_source
    (R N G : List Nat) (l : Nat) (hR : bounded R) (hl : l≤1)
    (hRr : exitCarry R.reverse 1=0)
    (hNword : N=aligned R l 1) (hNshape : N=0::G) :
    l=0 ∧ ∃ S, bounded S ∧ R=0::S ∧ exitCarry S.reverse 1=0 ∧
      G=aligned S 0 1 := by
  cases R with
  | nil =>
    have hbad : ([] : List Nat)=0::G := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hNword.symm.trans hNshape
    exact False.elim (List.noConfusion hbad)
  | cons x S =>
    have hS : bounded S := fun a ha => hR a (List.mem_cons_of_mem x ha)
    let r := exitCarry S.reverse 1
    have hr : r≤1 := exit_bound S.reverse 1 (by decide)
      (fun a ha => hS a (List.mem_reverse.mp ha))
    have hquot : (x+r)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hRr
    have hCells : 0::G=((x+l)%10+(x+r)%10)::aligned S ((x+l)/10) 1 := by
      simpa only [aligned_cons,r] using hNshape.symm.trans hNword
    have hHead : (x+l)%10+(x+r)%10=0 := (List.cons.inj hCells).1.symm
    have hmod : (x+r)%10=x+r := Nat.mod_eq_of_lt (by omega)
    have hx0 : x=0 := by omega
    have hr0 : r=0 := by omega
    have hl0 : l=0 := by omega
    have hTail : G=aligned S 0 1 := by
      simpa only [hx0,hl0,Nat.reduceAdd,Nat.reduceDiv] using
        (List.cons.inj hCells).2
    exact ⟨hl0,S,hS,by simpa only [hx0],hr0,hTail⟩

private theorem scan_four_zero_source
    (N T : List Nat) (hN : bounded N)
    (hMap : 4::T=paddedScan N 0 1 (4+exitCarry N.reverse 1) 4) :
    ∃ G, bounded G ∧ N=0::G ∧
      T=paddedScan G 0 1 (exitCarry G.reverse 1) 4 := by
  cases N with
  | nil =>
    have hbad : (4:Nat)=9 := by
      simpa only [paddedScan,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.headD_cons,
        Nat.reduceAdd] using congrArg (fun X : List Nat => X.headD 0) hMap
    exact False.elim ((by decide : (4:Nat)≠9) hbad)
  | cons n G =>
    have hn : n≤18 := hN n List.mem_cons_self
    have hG : bounded G := fun a ha => hN a (List.mem_cons_of_mem n ha)
    let r := exitCarry G.reverse 1
    have hr : r≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hCells : 4::T=(n%10+(4+(n+r)/10))::
        paddedScan G (n/10) 1 ((n+r)%10) 4 := by
      simpa only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        Nat.add_zero,r] using hMap
    have hh : n%10+(4+(n+r)/10)=4 := (List.cons.inj hCells).1.symm
    have hquot : (n+r)/10=0 := by omega
    have hmod : n%10=n := Nat.mod_eq_of_lt (by omega)
    have hn0 : n=0 := by omega
    have hrmod : r%10=r := Nat.mod_eq_of_lt (by omega)
    have hTail : T=paddedScan G 0 1 (exitCarry G.reverse 1) 4 := by
      simpa only [hn0,Nat.reduceDiv,Nat.zero_add,hrmod,r] using
        (List.cons.inj hCells).2
    exact ⟨G,hG,by simpa only [hn0],hTail⟩

theorem terminal16_zero_tail_reverse_zero_impossible
    (R : List Nat) (hRr : exitCarry R.reverse 1=0)
    (hState : Terminal16State (0::R) 1) : False := by
  obtain ⟨F,i,p,hF,hi,hState,hMap⟩ := hState
  have hNe : R++[16]≠[] := by
    intro hz
    have hl := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hScan : phase38Scan F i p=(1-1)::(R++[16]) := by
    simpa only [List.cons_append,Nat.sub_self] using hMap.symm
  obtain ⟨A,_,hA,_,_,hAr,hTail⟩ :=
    scan_deficit_one_step F (R++[16]) i p 1 hF hi hNe
      (by decide) hState hScan
  exact phase38_one_nine_terminal_sixteen_reverse_zero_impossible
    A R hA hAr hRr hTail

theorem phase20_phase22_thirteen_eight_four_sources
    (C P T : List Nat) (hC : bounded C) (hP : bounded P)
    (hCr : exitCarry C.reverse 1=0) (hPword : P=aligned C 0 1)
    (hState : Terminal16State C 1)
    (hMap : 13::8::4::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4) :
    Terminal16State C 1 ∧ exitCarry C.reverse 1=0 ∧
    P=aligned C 0 1 ∧
    13::8::4::T=paddedScan P 1 1 (8+exitCarry P.reverse 1) 4 ∧
      ∃ R, bounded R ∧ C=2::6::R ∧ exitCarry R.reverse 1=1 ∧
        Terminal16State R 5 := by
  refine ⟨hState,hCr,hPword,hMap,?_⟩
  obtain ⟨a,G,hPshape,hG,ha,hi,hCut,hStep⟩ :=
    thirteen_eight_four_normal_cut P (8::4::T) 1
      (8+exitCarry P.reverse 1) 9 13 hP (by decide)
      (by intro hz; cases hz) (by omega) hMap (by decide) (by decide)
  have hrG : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hChoices := even_source_state_choices a 1 (exitCarry G.reverse 1) 4
    ha (by decide) hrG (Or.inr (Or.inl rfl))
    (by simpa only [Nat.reduceSub] using hStep)
  rcases hChoices.1 with ha4|ha13
  · have hP4 : P=4::G := by simpa only [ha4] using hPshape
    obtain ⟨S,hS,hC2,hSr,hGword⟩ :=
      aligned_low_zero_source C P G 2 0 hC (by decide) (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hCr) hPword
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hP4) (by decide)
    have hGword0 : G=aligned S 0 1 := by
      simpa only [Nat.reduceDiv] using hGword
    have hSstate : Terminal16State S 1 := by
      have hh : Terminal16State (2::S) 1 := by simpa only [hC2] using hState
      simpa only [Nat.reduceSub] using
        terminal16_normal_step S 1 2 hh (by decide) (by decide)
    have hmod4 : (4+exitCarry G.reverse 1)%10=4+exitCarry G.reverse 1 := by omega
    have hCut4 : 8::4::T=paddedScan G 0 1 (4+exitCarry G.reverse 1) 4 := by
      simpa only [ha4,Nat.reduceAdd,Nat.reduceDiv,hmod4] using hCut
    obtain ⟨a1,N,hGshape,hN,ha1,hi1,hTail,hStep1⟩ :=
      thirteen_eight_four_normal_cut G (4::T) 0
        (4+exitCarry G.reverse 1) 4 8 hG (by decide)
        (by intro hz; cases hz) (by omega) hCut4 (by decide) (by decide)
    have hrN : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hChoices1 := even_source_state_choices a1 0 (exitCarry N.reverse 1) 4
      ha1 (by decide) hrN (Or.inr (Or.inl rfl))
      (by simpa only [Nat.reduceSub] using hStep1)
    rcases hChoices1.1 with h4|h13
    · have hG4 : G=4::N := by simpa only [h4] using hGshape
      obtain ⟨R,hR,hS2,hRr,hNword⟩ :=
        aligned_low_zero_source S G N 2 0 hS (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hSr) hGword0
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hG4) (by decide)
      have hNword0 : N=aligned R 0 1 := by simpa only [Nat.reduceDiv] using hNword
      have hmod : (4+exitCarry N.reverse 1)%10=4+exitCarry N.reverse 1 := by omega
      have hTail4 : 4::T=paddedScan N 0 1 (4+exitCarry N.reverse 1) 4 := by
        simpa only [h4,Nat.add_zero,Nat.reduceDiv,hmod] using hTail
      obtain ⟨G1,hG1,hN0,hTcut⟩ := scan_four_zero_source N T hN hTail4
      obtain ⟨_,R1,hR1,hR0,hR1r,hG1word⟩ :=
        aligned_zero_image_source R N G1 0 hR (by decide) hRr hNword0 hN0
      have hRstate : Terminal16State R 1 := by
        have hh : Terminal16State (2::R) 1 := by simpa only [hS2] using hSstate
        simpa only [Nat.reduceSub] using
          terminal16_normal_step R 1 2 hh (by decide) (by decide)
      have hZero : Terminal16State (0::R1) 1 := by
        simpa only [hR0] using hRstate
      exact False.elim (terminal16_zero_tail_reverse_zero_impossible R1 hR1r hZero)
    · have hG13 : G=13::N := by simpa only [h13,Nat.reduceAdd] using hGshape
      obtain ⟨R,hR,hS6,hRr,hNword⟩ :=
        aligned_low_zero_source S G N 6 1 hS (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hSr) hGword0
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hG13) (by decide)
      have hRstate : Terminal16State R 5 := by
        have hh : Terminal16State (6::R) 1 := by simpa only [hS6] using hSstate
        simpa only [Nat.reduceSub] using
          terminal16_normal_step R 1 6 hh (by decide) (by decide)
      exact ⟨R,hR,by simpa only [hS6] using hC2,hRr,hRstate⟩
  · have hP13 : P=13::G := by simpa only [ha13,Nat.reduceAdd] using hPshape
    obtain ⟨S,hS,hC6,hSr,hGword⟩ :=
      aligned_low_zero_source C P G 6 1 hC (by decide) (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hCr) hPword
        (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hP13) (by decide)
    have hGword0 : G=aligned S 0 1 := by simpa only [Nat.reduceDiv] using hGword
    have hSstate : Terminal16State S 5 := by
      have hh : Terminal16State (6::S) 1 := by simpa only [hC6] using hState
      simpa only [Nat.reduceSub] using
        terminal16_normal_step S 1 6 hh (by decide) (by decide)
    have hmod3 : (13+exitCarry G.reverse 1)%10=3+exitCarry G.reverse 1 := by omega
    have hCut3 : 8::4::T=paddedScan G 1 1 (3+exitCarry G.reverse 1) 4 := by
      simpa only [ha13,Nat.reduceAdd,Nat.reduceDiv,hmod3] using hCut
    obtain ⟨a1,N,hGshape,hN,ha1,hi1,hTail,hStep1⟩ :=
      thirteen_eight_four_normal_cut G (4::T) 1
        (3+exitCarry G.reverse 1) 4 8 hG (by decide)
        (by intro hz; cases hz) (by omega) hCut3 (by decide) (by decide)
    have hrN : exitCarry N.reverse 1≤1 := exit_bound N.reverse 1 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx))
    have hChoices1 := even_source_state_choices a1 1 (exitCarry N.reverse 1) 4
      ha1 (by decide) hrN (Or.inr (Or.inl rfl))
      (by simpa only [Nat.reduceSub] using hStep1)
    rcases hChoices1.1 with h4|h13
    · have hG4 : G=4::N := by simpa only [h4] using hGshape
      obtain ⟨R,hR,hS12,hRr,hNword⟩ :=
        aligned_low_zero_source S G N 12 0 hS (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hSr) hGword0
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hG4) (by decide)
      have hNword1 : N=aligned R 1 1 := by simpa only [Nat.reduceDiv] using hNword
      have hmod : (4+exitCarry N.reverse 1)%10=4+exitCarry N.reverse 1 := by omega
      have hTail4 : 4::T=paddedScan N 0 1 (4+exitCarry N.reverse 1) 4 := by
        simpa only [h4,Nat.reduceAdd,Nat.reduceDiv,hmod] using hTail
      obtain ⟨G1,hG1,hN0,hTcut⟩ := scan_four_zero_source N T hN hTail4
      have hBad := (aligned_zero_image_source R N G1 1 hR (by decide)
        hRr hNword1 hN0).1
      exact False.elim ((by decide : (1:Nat)≠0) hBad)
    · have hG13 : G=13::N := by simpa only [h13,Nat.reduceAdd] using hGshape
      obtain ⟨R,hR,hS16,hRr,hNword⟩ :=
        aligned_low_zero_source S G N 16 1 hS (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hSr) hGword0
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hG13) (by decide)
      have hBound := (terminal16_head_bounds S 5 hSstate).2
      have hBad : (16:Nat)≤15 := by
        simpa only [hS16,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      exact False.elim ((by decide : ¬((16:Nat)≤15)) hBad)

#print axioms aligned_low_zero_source
#print axioms aligned_zero_image_source
#print axioms scan_four_zero_source
#print axioms terminal16_zero_tail_reverse_zero_impossible
#print axioms phase20_phase22_thirteen_eight_four_sources
end PhaseTwentyTwoThirteenEightFourSourceRefinement
end UniformCapLeftTailDynamics
