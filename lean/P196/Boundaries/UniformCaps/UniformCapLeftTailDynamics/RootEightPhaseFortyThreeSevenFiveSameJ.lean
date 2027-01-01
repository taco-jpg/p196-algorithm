import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenLaterSources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroSameJ
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
import Lean.PrivateName

/-! The generic phase49-head5 suffix equations are joined to the universal
phase54--60 trace on the same words. The K7 application then uses its
complete phase48 terminal4 equation to remove the target-tail head1 row.
No physical K3 or K5 wrapper is applied. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
open PhaseFortySixFiftyComplete PhaseFiftyOneFiftyThreeComplete
open PhaseFortyNineFiftyTwoHeadRows PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeThreeLater PhaseFortyThreeFiveZeroSameJ
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeThreeSixtySources PhaseFortyThreeSevenLaterSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenFiveSameJ

macro "ffba_seven_five_head_pins" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroSameJ
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroSameJ.actual_five_head_pins))

macro "ffba_seven_five_fifty_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroSameJ
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroSameJ.phase50_eleven_factor))

macro "ffba_seven_five_first_set" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroSameJ
    `UniformCapLeftTailDynamics.PhaseFortyThreeFiveZeroSameJ.three_tail_first_set))

macro "ffba_seven_five_high_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeSixtySources.phase54_high_source_head))

macro "ffba_seven_five_sixty_scalar" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeSixtySources.three_sixty_scalar))

/-- This word record is generic despite its historical supplier name.
The actual phase49 head5 is explicit; no phase43 branch is assumed. -/
theorem phase49_five_same_j_words
    (Q : Nat → List Nat)
    (hfull : FiftyOneFiftyThreeTrace Q)
    (hgen : FortyNineFiftyTwoTrace Q)
    (h49five : (Q 49).headD 0=5) :
    FiveZeroSameJWords Q := by
  have hpins := ffba_seven_five_head_pins
    ((Q 49).headD 0) (exitCarry (Q 49).tail.reverse 0)
    ((Q 50).headD 0) ((Q 51).headD 0)
    (exitCarry (Q 51).tail.reverse 1) ((Q 52).headD 0)
    h49five hgen.2
  obtain ⟨hVactualr,h50head,h51head,hJactualr,h52head⟩ := hpins
  obtain ⟨h49,h50,h51,h49f,h49r,h50word,h50map,
    a,V,b,X,c,J,h49word,h50shape,h51shape,hV,hX,hJ,hXrest,
    hquot,hb,hc,hq,hu⟩ := hgen.1
  have ha5 : a=5 := by
    simpa only [h49word,List.headD_cons] using h49five
  rcases ha5 with rfl
  have hb11 : b=11 := by
    simpa only [h50shape,List.headD_cons] using h50head
  rcases hb11 with rfl
  have hc3 : c=3 := by
    simpa only [h51shape,List.headD_cons] using h51head
  rcases hc3 with rfl
  have hXword : X=N152CarrySeparation.NeutralRunInverse.aligned V 0 0 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hXrest
  have hVr : exitCarry V.reverse 0=0 := by
    simpa only [h49word,List.tail_cons] using hVactualr
  have hVf : exitCarry V 0=0 := by
    simpa only [h49word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h49f
  have hJr : exitCarry J.reverse 1=0 := by
    simpa only [h51shape,List.tail_cons] using hJactualr
  obtain ⟨hEdges,h51full,h52,h53,h51f,h51r,h52word,h52map,h53map,h53r,
    h51rows,S,h53word,hS,hSne,hSr,h54word⟩ := hfull
  have hJf : exitCarry J 0=1 := by
    simpa only [h51shape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using h51f
  let Y := N152CarrySeparation.NeutralRunInverse.aligned J 0 1
  have h52shape : Q 52=6::Y := by
    have hh := h52word.trans
      (congrArg (fun A : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned A 0 1) h51shape)
    simpa only [aligned_cons,hJr,Y,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv] using hh
  have hY : bounded Y := by
    intro a ha
    apply h52 a
    rw [h52shape]
    exact List.mem_cons_of_mem 6 ha
  have hmap52 : phase52Prefix (6::Y)=(9::S)++[10] :=
    (congrArg phase52Prefix h52shape).symm.trans
      (h52map.trans (congrArg (fun A : List Nat => A++[10]) h53word))
  have hmap50 : phase50SevenResidual X 11=J++[16] := by
    have heq : phase50Prefix (11::X)=(3::J)++[16] :=
      (congrArg phase50Prefix h50shape).symm.trans
        (h50map.trans (congrArg (fun A : List Nat => A++[16]) h51shape))
    have hcat : 3::phase50SevenResidual X 11=3::(J++[16]) := by
      simpa only [List.cons_append] using (ffba_seven_five_fifty_factor X hX).symm.trans heq
    exact (List.cons.inj hcat).2
  have hnew52 := phase52_six_nine_sources J Y S hJ hY hS hJr rfl hmap52 hSr
  obtain ⟨hJne,hYne,hSne2,hres52,hrows52,hS9⟩ := hnew52
  have hnew50 := phase50_three_suffix_rows V X J Y S
    hV hX hJne hVr hXword hmap50 hrows52
  obtain ⟨hVne,hXne,hrows50⟩ := hnew50
  have hVset := ffba_seven_five_first_set (V.headD 0) (exitCarry V.tail.reverse 0)
    (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1)
    (exitCarry X.tail.reverse 0) hrows50
  exact ⟨V,X,J,Y,S,h49word,h50shape,h51shape,h52shape,h53word,
    hV,hVne,hX,hXne,hJ,hJne,hY,hYne,hS,hSne,hVf,hVr,hJf,hJr,hSr,
    hXword,rfl,hmap50,hres52,hrows52,hrows50,hS9,hVset⟩

/-- All physical predicates supplied to the generic join remain, and the
same original suffixes are retained with their complete terminal maps. -/
abbrev FiveHeadSixtyTrace (Q : Nat → List Nat) : Prop :=
  FiveZeroSameJWords Q ∧
  ∃ V X J Y S T A B : List Nat, ∃ t q a d : Nat,
    Q 49=5::V ∧ Q 50=11::X ∧ Q 51=3::J ∧
    Q 52=6::Y ∧ Q 53=9::S ∧ S=7::T ∧
    Q 54=(a::A)++[2] ∧ Q 55=a::B ∧
    Q 56=d::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 ∧
    bounded T ∧ T≠[] ∧ exitCarry T 0=1 ∧
    t=exitCarry T.reverse 1 ∧
    A=N152CarrySeparation.NeutralRunInverse.aligned T 0 1 ∧ bounded A ∧
    bounded B ∧ B≠[] ∧ exitCarry B 1=0 ∧ q=exitCarry B.reverse 0 ∧
    phase54Prefix (a::A)=a::B ∧ B.length=A.length+1 ∧
    ThreeSixtyRows 7 t q a d ∧
    J.headD 0=5 ∧ exitCarry J.tail.reverse 1=0 ∧ Y.headD 0=10 ∧
    ((V.headD 0=1 ∧ exitCarry V.tail.reverse 0=1 ∧ X.headD 0=3) ∨
      (V.headD 0=6 ∧ exitCarry V.tail.reverse 0=0 ∧ X.headD 0=12))

private theorem five_suffix_row_join
    (v b x j c r y s : Nat)
    (hs : s=7) (h52 : SixNineSourceRows j c y s)
    (h50 : ThreeTailSourceRows v b x j c r) :
    j=5 ∧ c=0 ∧ y=10 ∧
      ((v=1 ∧ b=1 ∧ x=3) ∨ (v=6 ∧ b=0 ∧ x=12)) := by
  rcases h52 with h52|h52|h52|h52|h52|h52|h52
  all_goals
    rcases h50 with h50|h50|h50|h50|h50
    all_goals omega

/-- The low inlet after phase52's literal6 remains zero. The new restriction
uses only the existing generic phase54 scalar, on the same actual S. -/
theorem five_same_j_sixty_sources
    (Q : Nat → List Nat) (hSame : FiveZeroSameJWords Q)
    (h54 : FiftyFourFiftyFiveTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q) :
    FiveHeadSixtyTrace Q := by
  have hSaved := hSame
  obtain ⟨V49,X,J,Y,S,h49,h50word,h51,h52,h53,hV49,hV49ne,hX,hXne,
    hJ,hJne,hY,hYne,hS,hSne,hV49f,hV49r,hJf,hJr,hSr,hXword,
    hYword,hmap50,hmap52,hrows52,hrows50,hS9,hVset⟩ := hSame
  obtain ⟨hEdges,h54bounded,h55bounded,h56bounded,hmap54,h54f,h55f,
    h55r,h56aligned,T0,V0,h53T,hT0,hT0ne,hT0r,hT0f,hV0word,
    hV0,hV0ne,hV0len,h54V0,hV0map⟩ := h54
  have hST : T0=S := (List.cons.inj (h53T.symm.trans h53)).2
  have hSf : exitCarry S 0=1 := by
    simpa only [hST] using hT0f
  obtain ⟨s,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hT : bounded T := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_cons_of_mem s hx
  let t := exitCarry T.reverse 1
  have ht : t≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hsquot : (s+t)/10=0 := by
    simpa only [hSshape,t,List.reverse_cons,exit_append,exitCarry] using hSr
  have hst : s+t<10 := by omega
  have hslt : s<10 := by omega
  have hs6 : 6≤s := by
    have hh := hrows52
    simp only [hSshape,List.headD_cons] at hh
    rcases hh with hh|hh|hh|hh|hh|hh|hh
    all_goals omega
  have hs : 5≤s := by omega
  have hfive : s=5 → t=1 := by
    intro hs5
    omega
  have hsq : s/10=0 := Nat.div_eq_of_lt hslt
  have hsm : s%10=s := Nat.mod_eq_of_lt hslt
  have hstm : (s+t)%10=s+t := Nat.mod_eq_of_lt hst
  have hTf : exitCarry T 0=1 := by
    simpa only [hSshape,exitCarry,Nat.add_zero,hsq] using hSf
  have hTne : T≠[] := by
    intro hn
    have hz : (0:Nat)=1 := by
      simpa only [hn,exitCarry] using hTf
    exact Nat.zero_ne_one hz
  let a := 2*s+t
  let V := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
  have ha10 : 10≤a := by
    dsimp only [a]
    omega
  have ha18 : a≤18 := by
    dsimp only [a]
    omega
  have hsum : s+(s+t)=a := by
    dsimp only [a]
    omega
  have hAligned :
      N152CarrySeparation.NeutralRunInverse.aligned S 0 1=a::V := by
    have hh := aligned_cons s T 0 1
    change N152CarrySeparation.NeutralRunInverse.aligned (s::T) 0 1=
      (s%10+(s+t)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned T (s/10) 1 at hh
    rw [hsm,hstm,hsq,hsum] at hh
    simpa only [hSshape,V] using hh
  have hV0shape : V0=a::V := by
    calc
      V0=N152CarrySeparation.NeutralRunInverse.aligned T0 0 1 := hV0word
      _=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 := by rw [hST]
      _=a::V := hAligned
  have hV : bounded V := by
    intro x hx
    apply hV0 x
    rw [hV0shape]
    exact List.mem_cons_of_mem a hx
  have h54shape : Q 54=(a::V)++[2] := by
    simpa only [hV0shape] using h54V0
  have hmapV : phase54Prefix (a::V)=Q 55 := by
    simpa only [hV0shape] using hV0map
  have h55head : (Q 55).headD 0=a := by
    rw [←hmapV]
    exact ffba_seven_five_high_head a V ha10 ha18 hV
  have h55ne : Q 55≠[] := by
    intro hn
    have hz : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using h55r
    exact Nat.zero_ne_one hz
  obtain ⟨b,B,h55shape⟩ := List.exists_cons_of_ne_nil h55ne
  have hb : b=a := by
    simpa only [h55shape,List.headD_cons] using h55head
  have h55word : Q 55=a::B := by
    simpa only [hb] using h55shape
  have hB : bounded B := by
    intro x hx
    apply h55bounded x
    rw [h55word]
    exact List.mem_cons_of_mem a hx
  have haq : (a+1)/10=1 := by omega
  have hBf : exitCarry B 1=0 := by
    simpa only [h55word,exitCarry,haq] using h55f
  have hBne : B≠[] := by
    intro hn
    have hz : (1:Nat)=0 := by
      simpa only [hn,exitCarry] using hBf
    exact (by decide : (1:Nat)≠0) hz
  have hmap : phase54Prefix (a::V)=a::B := hmapV.trans h55word
  have hBlen : B.length=V.length+1 := by
    have hh := congrArg List.length hmap
    simp only [phase54Prefix,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  let q := exitCarry B.reverse 0
  have hq : q≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  let d := (a+1)%10+(a+q)%10
  have h56word :
      Q 56=d::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 := by
    have hh := h56aligned
    rw [h55word] at hh
    have hstep := aligned_cons a B 1 0
    change N152CarrySeparation.NeutralRunInverse.aligned (a::B) 1 0=
      d::N152CarrySeparation.NeutralRunInverse.aligned B ((a+1)/10) 0 at hstep
    rw [haq] at hstep
    exact hh.trans hstep
  have hdset : d=1 ∨ d=3 ∨ d=9 ∨ d=10 ∨ d=12 := by
    have hh := hHeads
    simp only [FiftySixSixtyHeadRows,FiftySixSixtyRows,h56word,
      List.headD_cons] at hh
    rcases hh with hh | hh | hh <;> omega
  have hsixty := ffba_seven_five_sixty_scalar s t q a d hs ht hq hst hfive
    rfl rfl hdset
  have hs7 : s=7 := by
    rcases hsixty with hh|hh|hh|hh
    all_goals omega
  have hSseven : S=7::T := by simpa only [hs7] using hSshape
  have hShead : S.headD 0=7 := by simp only [hSseven,List.headD_cons]
  have hsourceRows := five_suffix_row_join (V49.headD 0)
    (exitCarry V49.tail.reverse 0) (X.headD 0) (J.headD 0)
    (exitCarry J.tail.reverse 1) (exitCarry X.tail.reverse 0)
    (Y.headD 0) (S.headD 0) hShead hrows52 hrows50
  have hsixty7 : ThreeSixtyRows 7 t q a d := by
    simpa only [hs7] using hsixty
  exact ⟨hSaved,V49,X,J,Y,S,T,V,B,t,q,a,d,
    h49,h50word,h51,h52,h53,hSseven,h54shape,h55word,h56word,
    hT,hTne,hTf,rfl,rfl,hV,hB,hBne,hBf,rfl,hmap,hBlen,hsixty7,
    hsourceRows.1,hsourceRows.2.1,hsourceRows.2.2.1,hsourceRows.2.2.2⟩

/-- This endpoint is universal under the actual phase49 head5. It has no
K2, K3, K5, K6 or K7 premise and retains every universal producer. -/
theorem returning_phase49_five_sixty_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h5 : (Q 49).headD 0=5) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
      FiftyOneFiftyThreeTrace Q ∧ FortyNineFiftyTwoTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ FiveHeadSixtyTrace Q := by
  have hgeneric := returning_phase49_fiftytwo_head_rows Q h
  have hlate := returning_phase56_sixty_head_rows Q h
  obtain ⟨hHead12U,h50U,h5153,h5455,h5660,h60Rows⟩ := hlate
  have hSame := phase49_five_same_j_words Q hgeneric.2.2.1
    hgeneric.2.2.2 h5
  have hnew := five_same_j_sixty_sources Q hSame h5455 h60Rows
  exact ⟨hgeneric.1,hgeneric.2.1,hgeneric.2.2.1,hgeneric.2.2.2,
    h5455,h5660,h60Rows,hnew⟩

abbrev FiveHeadCompleteTrace (Q : Nat → List Nat) : Prop :=
  Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧
    FiftyOneFiftyThreeTrace Q ∧ FortyNineFiftyTwoTrace Q ∧
    FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
    FiftySixSixtyHeadRows Q ∧ FiveHeadSixtyTrace Q

private theorem phase48_twelve_residual_head_lower
    (Y H : List Nat) (hY : bounded Y) (hYne : Y≠[]) (hHne : H≠[])
    (hmap : sevenPhase48Residual Y 12=H++[4]) :
    2≤H.headD 0 := by
  cases Y with
  | nil => exact False.elim (hYne rfl)
  | cons y D =>
    have hr : exitCarry (y::D).reverse 0≤1 :=
      exit_bound (y::D).reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
    have hm : (12+exitCarry (y::D).reverse 0)%10=
        2+exitCarry (y::D).reverse 0 := by omega
    cases H with
    | nil => exact False.elim (hHne rfl)
    | cons h R =>
      have hh := congrArg (fun A : List Nat => A.headD 0) hmap
      have he : (y+1)%10+(12+exitCarry (y::D).reverse 0)%10=h := by
        simpa only [sevenPhase48Residual,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons] using hh
      rw [hm] at he
      change 2≤h
      omega

private theorem seven_five_tail_head_lower
    (Q : Nat → List Nat) (hActual : SevenActualTrace Q)
    (h5 : (Q 49).headD 0=5) : 2≤(Q 49).tail.headD 0 := by
  obtain ⟨h39,h39r,h41,h41r,L,U,W,V,c,h43,hL,hLne,hcdef,hc,
    h44,h45,hU,hUne,hUf,hUr,hUshape,hW,hWne,hWf,hWr,hW9,
    hVword,hV,h46,h46map,h47,h48,h48map,hFollowing,hRaw46,hRaw48,
    hRowsActual⟩ := hActual
  obtain ⟨hD,hMap,r,b,z,Y,H,hrdef,hr,hbdef,hblo,hbhi,hYword,hY,
    hYlen,h48word,h49word,hH,hHtwo,hHlen,hHf,hHr,hres,hRows⟩ := hRaw48
  have hz5 : z=5 := by
    simpa only [h49word,List.headD_cons] using h5
  have hb12 : b=12 := by
    rcases hRows with hh|hh|hh
    all_goals omega
  have hYtwo : 2≤Y.length := by omega
  have hYne : Y≠[] := by
    intro hn
    simp only [hn,List.length_nil] at hYtwo
    omega
  have hHne : H≠[] := by
    intro hn
    simp only [hn,List.length_nil] at hHtwo
    omega
  have hmap12 : sevenPhase48Residual Y 12=H++[4] := by
    simpa only [hb12] using hres
  have hlow := phase48_twelve_residual_head_lower Y H hY hYne hHne hmap12
  simpa only [h49word,List.tail_cons] using hlow

abbrev SevenFiveHeadTrace (Q : Nat → List Nat) : Prop :=
  (Q 49).tail.headD 0=6 ∧ exitCarry (Q 49).tail.tail.reverse 0=0 ∧
  (Q 50).tail.headD 0=12 ∧ (Q 51).tail.headD 0=5 ∧
  exitCarry (Q 51).tail.tail.reverse 1=0 ∧
  (Q 52).tail.headD 0=10 ∧ (Q 53).tail.headD 0=7

/-- The generic head1 row is removed only after joining the actual
K7 terminal4 map. All original K7 and generic physical predicates stay. -/
theorem returning_phase43_seven_five_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h5 : (Q 49).headD 0=5) :
    SevenContinuationTrace Q ∧ FiveHeadCompleteTrace Q ∧ SevenFiveHeadTrace Q := by
  have hprior := returning_phase43_seven_later_sources Q h hsix hp hk7
  have hSaved := hprior
  obtain ⟨hHead12,hSix,hRows,h50,h47,h5153,h4952,hActual⟩ := hprior
  have hgeneric := returning_phase49_five_sixty_sources Q h h5
  have hGenericSaved := hgeneric
  obtain ⟨hHead12U,h50U,h5153U,h4952U,h5455,h5660,h60Rows,hNew⟩ := hgeneric
  have hlow := seven_five_tail_head_lower Q hActual h5
  obtain ⟨hSame,V49,X,J,Y,S,T,A,B,t,q,a,d,h49,h50word,h51,h52,h53,
    hSshape,h54,h55,h56,hT,hTne,hTf,htdef,hAword,hA,hB,hBne,hBf,
    hqdef,hmap,hBlen,hSixty,hJ5,hJr,hY10,hVRows⟩ := hNew
  have hVlow : 2≤V49.headD 0 := by
    simpa only [h49,List.tail_cons] using hlow
  have hSixRow : V49.headD 0=6 ∧ exitCarry V49.tail.reverse 0=0 ∧
      X.headD 0=12 := by
    rcases hVRows with hh|hh
    · omega
    · exact hh
  have hS7 : S.headD 0=7 := by simp only [hSshape,List.headD_cons]
  have hnew : SevenFiveHeadTrace Q := by
    simpa only [SevenFiveHeadTrace,h49,h50word,h51,h52,h53,List.tail_cons] using
      And.intro hSixRow.1 (And.intro hSixRow.2.1 (And.intro hSixRow.2.2
        (And.intro hJ5 (And.intro hJr (And.intro hY10 hS7)))))
  exact ⟨hSaved,hGenericSaved,hnew⟩

/-- The original terminal2 and phase33-second9 premises remain explicit.
This is a necessary-row result, not an exclusion of the complete K7 arm. -/
theorem returning_phase12_two_second9_seven_five_same_j
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h5 : (Q 49).headD 0=5) :
    SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      FiveHeadCompleteTrace Q ∧ SevenFiveHeadTrace Q := by
  have hkeep := returning_phase12_two_second9_complete_continuation Q h P hrow12 h9
  have hsix : (Q 37).tail.headD 0=6 := hkeep.1.2.1.2.2.1
  have hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6 := hkeep.2.2.2.2.1
  exact ⟨hkeep,returning_phase43_seven_five_same_j Q h hsix hp hk7 h5⟩

#print axioms phase49_five_same_j_words
#print axioms five_same_j_sixty_sources
#print axioms returning_phase49_five_sixty_sources
#print axioms returning_phase43_seven_five_same_j
#print axioms returning_phase12_two_second9_seven_five_same_j
end PhaseFortyThreeSevenFiveSameJ
end UniformCapLeftTailDynamics
