import P196.UniformCapLeftTailDynamics.RootEightB581ThreeSixtyEighteenFollowingZero
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightLeadingSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoSixty

/-! Complete SAME-Q phase52--60 consequences of the literal phase53
third coefficient 18. Every tail remains attached to its full word and
the four residual maps retain their original forward/reflected inlets.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenEightLeadingSources
open PhaseFortyThreeThreeSixtySources PhaseFortyThreeTwoFiftyFive
open PhaseFortyThreeTwoSixty B581ThreeSixtyEighteenFollowingZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

namespace B581PhaseFiftyThreeEighteenLateChain

private theorem reverse_zero_head (W : List Nat) (i : Nat)
    (h : exitCarry W.reverse i=0) : W.headD 0≤9 := by
  cases W with
  | nil => simp only [List.headD_nil]; omega
  | cons a A =>
    rw [List.reverse_cons,exit_append] at h
    change (a+exitCarry A.reverse i)/10=0 at h
    simp only [List.headD_cons]
    omega

private theorem phase54_eighteen_scalar
    (c t j q d : Nat)
    (hc0 : 7≤c) (hc1 : c≤9) (ht : t≤1) (hj : j≤1)
    (hcr : (c+t)/10=0)
    (hq : q=(((c+1)%10+(c+t)%10)+j)/10)
    (hd : d=(((c+1)%10+(c+t)%10)+1)%10+6+q)
    (hd9 : d≤9) :
    c=9 ∧ t=0 ∧ q=j ∧ d=6+j := by
  by_cases hc9 : c=9
  · subst c
    have ht0 : t=0 := by omega
    subst t
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hq hd
    omega
  · have hc8 : c≤8 := by omega
    have hm1 : (c+1)%10=c+1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (c+t)%10=c+t := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hm2] at hq hd
    have hq1 : q=1 := by omega
    omega

private theorem small_zero_image_nine
    (f u w : Nat)
    (hf0 : 7≤f) (hf1 : f≤9) (hu : u≤1) (hw : w≤1)
    (hr : (f+u)/10=0)
    (hi : (((f+1)%10+(f+u)%10)+w)/10=0) :
    f=9 ∧ u=0 ∧ w=0 := by
  by_cases hf9 : f=9
  · subst f
    have hu0 : u=0 := by omega
    subst u
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at hi
    omega
  · have hf8 : f≤8 := by omega
    have hm1 : (f+1)%10=f+1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (f+u)%10=f+u := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hm2] at hi
    omega

private theorem phase58_eighteen_scalar
    (a d n k w : Nat)
    (ha : a≤1) (hd : d≤1) (hn : n≤1) (hw : w≤1)
    (hk : k=(7+4*a+2*d+n+w)/10)
    (hfirst : (7+4*a+2*d+n)%10+6+k=9) :
    a=1 ∧ d=0 ∧ n=1 := by
  have hg0 : 7≤7+4*a+2*d+n := by omega
  have hg1 : 7+4*a+2*d+n≤14 := by omega
  by_cases hsmall : 7+4*a+2*d+n<10
  · rw [Nat.mod_eq_of_lt hsmall] at hfirst
    omega
  · have hk1 : k=1 := by omega
    omega

private theorem head_word (W : List Nat) (n : Nat)
    (hn : 0<n) (hhead : W.headD 0=n) : W=n::W.tail := by
  cases W with
  | nil => simp only [List.headD_nil] at hhead; omega
  | cons a A =>
    simp only [List.headD_cons] at hhead
    simpa only [List.tail_cons,hhead]

structure EighteenLateChainData (Q : Nat → List Nat)
    (C D E F K : List Nat) : Prop where
  leading : SevenEightLeadingTrace Q
  sixty : ThreeSixtySourceTrace Q
  later : FiftySixSixtyTrace Q
  heads : FiftySixSixtyHeadRows Q
  phase53 : Q 53=[9,5,18,9]++C
  phase54 : Q 54=([11,16,9]++aligned C 1 1)++[2]
  phase55 : Q 55=[11,9,7]++D
  phase56 : Q 56=[3,9,15]++aligned D 0 0
  phase57 : Q 57=[8,13,5]++E
  phase58 : Q 58=[17,6,12]++aligned E 0 1
  phase59 : Q 59=[14,14,9]++F
  phase60 : Q 60=[9,9,9]++aligned F 1 1
  phase61 : Q 61=[9,9]++K
  canonical53 : C=(Q 53).drop 4
  canonical55 : D=(Q 55).drop 3
  canonical57 : E=(Q 57).drop 3
  canonical59 : F=(Q 59).drop 3
  canonical61 : K=(Q 61).drop 2
  source_bounded : bounded C
  first_bounded : bounded D
  second_bounded : bounded E
  third_bounded : bounded F
  final_bounded : bounded K
  image54_bounded : bounded (aligned C 1 1)
  image56_bounded : bounded (aligned D 0 0)
  image58_bounded : bounded (aligned E 0 1)
  image60_bounded : bounded (aligned F 1 1)
  source_reverse : exitCarry C.reverse 1=0
  image54_reverse : exitCarry (aligned C 1 1).reverse 0=1
  first_reverse : exitCarry D.reverse 0=0
  second_reverse : exitCarry E.reverse 1=1
  third_reverse : exitCarry F.reverse 1=0
  image60_reverse : exitCarry (aligned F 1 1).reverse 0=0
  source_state : Terminal16State (C++[10,13]) 1
  first_state : Terminal16State (D++[10]) 0
  second_state : Terminal16State (E++[16,16]) 6
  third_state : Terminal16State (F++[10,13]) 3
  final_state : Terminal16State (K++[10]) 10
  residual54 : paddedScan (aligned C 1 1) 1 0 0 2=D
  residual56 : paddedScan (aligned D 0 0) 1 0
    (5+exitCarry (aligned D 0 0).reverse 0) 8=E++[16]
  residual58 : paddedScan (aligned E 0 1) 1 1
    (2+exitCarry (aligned E 0 1).reverse 1) 4=F++[10]
  residual60 : paddedScan (aligned F 1 1) 1 0 9 2=K

theorem phase53_eighteen_late_chain
    (Q : Nat → List Nat) (R : List Nat)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (h53 : Q 53=[9,5,18]++R) :
    ∃ C D E F K, R=9::C ∧ EighteenLateChainData Q C D E F K := by
  have hLeadingKeep := hLeading
  have hSixtyKeep := hSixty
  have hLaterKeep := hLater
  have hHeadsKeep := hHeads
  have hRzero := three_sixty_eighteen_following_reverse_zero Q R hSixty h53
  obtain ⟨r,x,T49,B50,U51,F52,V53,h49,h50,h51,h52,h53Leading,hB50def,hF52def,
    hT49,hB50,hU51,hF52,hV53,hT49ne,hB50ne,hU51ne,hF52ne,hV53ne,
    hrlo,hrhi,hx7,hx,hUhead,hRf,hRr,hTf,hUr,hEr,hFr,hVr,hVf,
    hBT,hUB,hFU,hVF,hMap50,hMap52,hCut50,hCut52,hFhead,hVhead,hLeadingRows⟩ :=
    hLeading
  have hV53word : V53=18::R := by
    have hh := congrArg (List.drop 2) (h53Leading.symm.trans h53)
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,
      List.drop_zero] using hh
  have hR : bounded R := fun a ha => hV53 a
    (by rw [hV53word]; exact List.mem_cons_of_mem 18 ha)
  have hV18 : V53.headD 0=18 := by simp only [hV53word,List.headD_cons]
  have hF8 : F52.headD 0=8 := by
    rcases hLeadingRows with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9 <;> omega
  obtain ⟨f52,G52,hF52word⟩ := List.exists_cons_of_ne_nil hF52ne
  have hf52 : f52=8 := by simpa only [hF52word,List.headD_cons] using hF8
  subst f52
  have hG52 : bounded G52 := fun a ha => hF52 a
    (by rw [hF52word]; exact List.mem_cons_of_mem 8 ha)
  have hg52 : exitCarry G52.reverse 1≤1 := exit_bound G52.reverse 1 (by decide)
    (fun a ha => hG52 a (List.mem_reverse.mp ha))
  have hFull52 : paddedScan F52 1 1 9 4=V53++[10] := hCut52
  have hTail52 : paddedScan G52 0 1 (8+exitCarry G52.reverse 1) 4=R++[10] := by
    have hh := congrArg List.tail hFull52
    rw [hF52word,padded_scan_cons,hV53word] at hh
    simp only [List.tail_cons,List.cons_append] at hh
    change paddedScan G52 0 1 ((8+exitCarry G52.reverse 1)%10) 4=R++[10] at hh
    simpa only [Nat.mod_eq_of_lt (show 8+exitCarry G52.reverse 1<10 by omega)] using hh
  have hRState : Terminal16State (R++[10,13]) 8 := by
    have hh := padded_terminal16_state G52 (R++[10]) 0 1
      (8+exitCarry G52.reverse 1) 4 8 hG52
      (by decide) (by decide) (by decide) (by omega) hTail52.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hh
  have hRne : R≠[] := by
    intro hNil
    have hState0 : Terminal16State [10,13] 8 := by
      simpa only [hNil,List.nil_append] using hRState
    have hState1 := terminal16_normal_step [13] 8 10 hState0 (by decide) (by decide)
    have hBounds := terminal16_head_bounds [13] 2 (by simpa only [Nat.reduceSub] using hState1)
    simp only [List.cons_append,List.headD_cons] at hBounds
    omega
  obtain ⟨c,C,hRword⟩ := List.exists_cons_of_ne_nil hRne
  have hC : bounded C := fun a ha => hR a
    (by rw [hRword]; exact List.mem_cons_of_mem c ha)
  have hCbit : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun a ha => hC a (List.mem_reverse.mp ha))
  have hc9 : c≤9 := by
    simpa only [hRword,List.headD_cons] using reverse_zero_head R 1 hRzero
  have hc7 : 7≤c := by
    have hh := terminal16_head_bounds (R++[10,13]) 8 hRState
    simp only [hRword,List.cons_append,List.headD_cons] at hh
    omega
  have hRquot : (c+exitCarry C.reverse 1)/10=0 := by
    have hh := hRzero
    rw [hRword,List.reverse_cons,exit_append] at hh
    exact hh

  obtain ⟨z0,s,t,q0,a0,d0,R0,X0,J0,Y0,S0,T0,V0,B0,
    h49S,h50S,h51S,h52S,h53S,hS0,h54,h55,h56,hR0,hX0,hJ0,hY0,hSBound,
    hT0,hTne,hV0,hB0,hBne,ht,hq0,hSReverse,hTForward,hBForward,hVDef,
    haRelation,hd0,hMap54,hLength54,hMap50S,hMap52S,hSixtyRows,hRows52,hRows50⟩ :=
    hSixty
  have hST : s::T0=5::18::R := by
    have hh := congrArg List.tail (h53S.symm.trans h53)
    simpa only [hS0,List.cons_append,List.nil_append,List.tail_cons] using hh
  have hs5 : s=5 := (List.cons.inj hST).1
  have hTword : T0=18::R := (List.cons.inj hST).2
  have hValues : t=1 ∧ q0=0 ∧ a0=11 ∧ d0=3 := by
    rcases hSixtyRows with h0|h1|h2|h3 <;> omega
  have hA11 : a0=11 := hValues.2.2.1
  have hD3 : d0=3 := hValues.2.2.2
  let J := aligned R 1 1
  have hVword : V0=16::J := by
    have hh := aligned_cons 18 R 0 1
    have hStep : aligned (18::R) 0 1=16::J := by
      simpa only [hRzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,J] using hh
    exact hVDef.trans ((congrArg (fun W : List Nat => aligned W 0 1) hTword).trans hStep)
  have hJ : bounded J := fun a ha => hV0 a
    (by rw [hVword]; exact List.mem_cons_of_mem 16 ha)
  have hJbit : exitCarry J.reverse 0≤1 := exit_bound J.reverse 0 (by decide)
    (fun a ha => hJ a (List.mem_reverse.mp ha))
  have hVReverse : exitCarry V0.reverse 0=1 := by
    rw [hVword,List.reverse_cons,exit_append]
    change (16+exitCarry J.reverse 0)/10=1
    omega
  have hBMap : paddedScan V0 1 0 2 2=B0 := by
    change paddedScan (a0::V0) 1 0
      (8+exitCarry (a0::V0).reverse 0) 2=a0::B0 at hMap54
    have hh := congrArg List.tail hMap54
    rw [hA11,padded_scan_cons] at hh
    simp only [List.tail_cons] at hh
    change paddedScan V0 1 0 ((11+exitCarry V0.reverse 0)%10) 2=B0 at hh
    simpa only [hVReverse,Nat.reduceAdd,Nat.reduceMod] using hh
  obtain ⟨b,D0,hBword⟩ := List.exists_cons_of_ne_nil hBne
  have hb9 : b=9 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hBMap
    rw [hVword,padded_scan_cons,hBword] at hh
    simp only [List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  subst b
  have hD0 : bounded D0 := fun a ha => hB0 a
    (by rw [hBword]; exact List.mem_cons_of_mem 9 ha)
  have hBzero : exitCarry B0.reverse 0=0 := hq0.symm.trans hValues.2.1
  have hD0zero : exitCarry D0.reverse 0=0 := by
    have hh := hBzero
    rw [hBword,List.reverse_cons,exit_append] at hh
    change (9+exitCarry D0.reverse 0)/10=0 at hh
    omega
  have hD0Map : paddedScan J 1 0 (6+exitCarry J.reverse 0) 2=D0 := by
    have hh := congrArg List.tail hBMap
    rw [hVword,padded_scan_cons,hBword] at hh
    simp only [List.tail_cons] at hh
    change paddedScan J 1 0 ((16+exitCarry J.reverse 0)%10) 2=D0 at hh
    have hm : (16+exitCarry J.reverse 0)%10=6+exitCarry J.reverse 0 := by omega
    simpa only [hm] using hh
  have hD0ne : D0≠[] := by
    intro hNil
    have hh := congrArg List.length hD0Map
    simp only [padded_scan_length,hNil,List.length_nil] at hh
    omega
  obtain ⟨d,D,hD0word⟩ := List.exists_cons_of_ne_nil hD0ne
  have hD : bounded D := fun a ha => hD0 a
    (by rw [hD0word]; exact List.mem_cons_of_mem d ha)
  let H := aligned C ((c+1)/10) 1
  let g := (c+1)%10+(c+exitCarry C.reverse 1)%10
  have hJword0 : J=g::H := by
    simpa only [J,hRword,g,H] using aligned_cons c C 1 1
  have hH : bounded H := fun a ha => hJ a
    (by rw [hJword0]; exact List.mem_cons_of_mem g ha)
  have hHbit : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
    (fun a ha => hH a (List.mem_reverse.mp ha))
  have hJquot : exitCarry J.reverse 0=(g+exitCarry H.reverse 0)/10 := by
    simp only [hJword0,List.reverse_cons,exit_append,exitCarry]
  have hdFormula : d=(g+1)%10+6+exitCarry J.reverse 0 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hD0Map
    rw [hJword0,padded_scan_cons,hD0word] at hh
    simp only [List.headD_cons] at hh
    rw [← hJword0] at hh
    omega
  have hd9 : d≤9 := by
    simpa only [hD0word,List.headD_cons] using reverse_zero_head D0 0 hD0zero
  have hScalar := phase54_eighteen_scalar c (exitCarry C.reverse 1)
    (exitCarry H.reverse 0) (exitCarry J.reverse 0) d
    hc7 hc9 hCbit hHbit hRquot hJquot hdFormula hd9
  have hcEq : c=9 := hScalar.1
  subst c
  have hCzero : exitCarry C.reverse 1=0 := hScalar.2.1
  let alpha := exitCarry (aligned C 1 1).reverse 0
  have hHCanonical : H=aligned C 1 1 := rfl
  have hAlpha : alpha≤1 := by simpa only [hHCanonical,alpha] using hHbit
  have hJreverse : exitCarry J.reverse 0=alpha := by
    simpa only [hHCanonical,alpha] using hScalar.2.2.1
  have hdEq : d=6+alpha := by
    simpa only [hHCanonical,alpha] using hScalar.2.2.2
  have hJword : J=9::aligned C 1 1 := by
    simpa only [g,H,hCzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hJword0
  have hD0word' : D0=(6+alpha)::D :=
    hD0word.trans (congrArg (fun n : Nat => n::D) hdEq)
  have hCState : Terminal16State (C++[10,13]) 1 := by
    have hh : Terminal16State (9::(C++[10,13])) 8 := by
      simpa only [hRword,List.cons_append] using hRState
    have hs := terminal16_normal_step (C++[10,13]) 8 9 hh (by decide) (by decide)
    simpa only [Nat.reduceSub] using hs
  have hD0State : Terminal16State (D0++[10]) 7 := by
    have hh := padded_terminal16_state V0 B0 1 0 2 2 2 hV0
      (by decide) (by decide) (by decide) (by rw [hVReverse]) hBMap.symm
    have hs0 : Terminal16State (9::(D0++[10])) 2 := by
      simpa only [hBword,Nat.reduceAdd,List.cons_append] using hh
    have hs := terminal16_normal_step (D0++[10]) 2 9 hs0 (by decide) (by decide)
    simpa only [Nat.reduceSub] using hs
  have hResidual54 : paddedScan (aligned C 1 1) 1 0
      ((9+alpha)%10) 2=D := by
    have hh := congrArg List.tail hD0Map
    rw [hJword,padded_scan_cons,hD0word'] at hh
    simp only [List.tail_cons] at hh
    exact hh

  obtain ⟨hEdges,h56Bound,h57Bound,h58Bound,h59Bound,h60Bound,h61Bound,
    hMap56,h57Forward,h57Reverse,h58Aligned,hMap58,h59Forward,h59Reverse,
    h60Aligned,hMap60⟩ := hLater
  have hHead56 : (Q 56).headD 0=3 := by
    simp only [h56,hD3,List.headD_cons]
  have hHeadRows :
      (Q 57).headD 0=8 ∧ exitCarry (Q 57).tail.reverse 1=1 ∧
      (Q 59).headD 0=14 ∧ exitCarry (Q 59).tail.reverse 1=1 ∧
      (Q 60).headD 0=9 ∧ exitCarry (Q 60).tail.reverse 0=0 := by
    rcases hHeads with h0|h1|h2 <;> omega
  let delta := exitCarry D.reverse 0
  have hDelta : delta≤1 := exit_bound D.reverse 0 (by decide)
    (fun a ha => hD a (List.mem_reverse.mp ha))
  let J56 := aligned D 0 0
  let g56 := 13+2*alpha+delta
  have hD0Image : aligned D0 1 0=g56::J56 := by
    rw [hD0word',aligned_cons]
    change ((6+alpha+1)%10+(6+alpha+delta)%10)::
      aligned D ((6+alpha+1)/10) 0=g56::J56
    have hLow : (6+alpha+1)/10=0 := by omega
    have hm1 : (6+alpha+1)%10=6+alpha+1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (6+alpha+delta)%10=6+alpha+delta := Nat.mod_eq_of_lt (by omega)
    rw [hLow,hm1,hm2]
    change (6+alpha+1+(6+alpha+delta))::J56=g56::J56
    congr 1 <;> dsimp only [g56] <;> omega
  have hBImage : aligned B0 1 0=9::aligned D0 1 0 := by
    rw [hBword,aligned_cons]
    simp only [hD0zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
  have hWord56 : Q 56=3::9::g56::J56 := by
    simpa only [hD3,hBImage,hD0Image] using h56
  have hJ56 : bounded J56 := fun a ha => h56Bound a
    (by rw [hWord56]; exact List.mem_cons_of_mem 3 (List.mem_cons_of_mem 9 (List.mem_cons_of_mem g56 ha)))
  have hJ56bit : exitCarry J56.reverse 0≤1 := exit_bound J56.reverse 0 (by decide)
    (fun a ha => hJ56 a (List.mem_reverse.mp ha))
  have hD0ImageReverse : exitCarry (aligned D0 1 0).reverse 0=1 := by
    rw [hD0Image,List.reverse_cons,exit_append]
    change (g56+exitCarry J56.reverse 0)/10=1
    dsimp only [g56]
    omega
  have hNineImageReverse : exitCarry (9::aligned D0 1 0).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (aligned D0 1 0).reverse 0)/10=1
    omega
  have h56Reverse : exitCarry (Q 56).reverse 0=0 := by
    have hWord : Q 56=3::9::aligned D0 1 0 := by
      simpa only [hD3,hBImage] using h56
    rw [hWord,List.reverse_cons,exit_append]
    change (3+exitCarry (9::aligned D0 1 0).reverse 0)/10=0
    omega
  have h57word0 : Q 57=8::(Q 57).tail :=
    head_word (Q 57) 8 (by decide) hHeadRows.1
  have hMap56Full : paddedScan (Q 56) 1 0 4 8=Q 57++[16] := by
    change paddedScan (Q 56) 1 0 (4+exitCarry (Q 56).reverse 0) 8=Q 57++[16] at hMap56
    simpa only [h56Reverse,Nat.add_zero] using hMap56
  have hTail56 : paddedScan (9::aligned D0 1 0) 0 0 4 8=(Q 57).tail++[16] := by
    have hh := congrArg List.tail hMap56Full
    have hWord : Q 56=3::9::aligned D0 1 0 := by
      simpa only [hD3,hBImage] using h56
    rw [hWord,padded_scan_cons,h57word0] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan (9::aligned D0 1 0) 0 0
      ((3+exitCarry (9::aligned D0 1 0).reverse 0)%10) 8=(Q 57).tail++[16] at hh
    simpa only [hNineImageReverse,Nat.reduceAdd,Nat.reduceMod] using hh
  have h57tailne : (Q 57).tail≠[] := by
    intro hNil
    have hh := congrArg List.length hTail56
    simp only [padded_scan_length,hD0Image,hNil,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨a57,E0,h57tailword⟩ := List.exists_cons_of_ne_nil h57tailne
  have ha57 : a57=13 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail56
    rw [padded_scan_cons,h57tailword] at hh
    simp only [List.cons_append,List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  subst a57
  have h57word1 : Q 57=8::13::E0 := h57word0.trans
    (congrArg (fun W : List Nat => 8::W) h57tailword)
  have hE0 : bounded E0 := fun a ha => h57Bound a
    (by rw [h57word1]; exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem 13 ha))
  have hE0bit : exitCarry E0.reverse 1≤1 := exit_bound E0.reverse 1 (by decide)
    (fun a ha => hE0 a (List.mem_reverse.mp ha))
  have hE0Map : paddedScan (aligned D0 1 0) 0 0 0 8=E0++[16] := by
    have hh := congrArg List.tail hTail56
    rw [padded_scan_cons,h57tailword] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan (aligned D0 1 0) 0 0
      ((9+exitCarry (aligned D0 1 0).reverse 0)%10) 8=E0++[16] at hh
    simpa only [hD0ImageReverse,Nat.reduceAdd,Nat.reduceMod] using hh
  have hE0ne : E0≠[] := by
    intro hNil
    have hh := congrArg List.length hE0Map
    simp only [hD0Image,padded_scan_length,hNil,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨e,E,hE0word⟩ := List.exists_cons_of_ne_nil hE0ne
  have hE : bounded E := fun a ha => hE0 a
    (by rw [hE0word]; exact List.mem_cons_of_mem e ha)
  have he : e=3+2*alpha+delta := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hE0Map
    rw [hD0Image,padded_scan_cons,hE0word] at hh
    simp only [List.cons_append,List.headD_cons,Nat.add_zero] at hh
    change g56%10=e at hh
    dsimp only [g56] at hh
    omega
  have hE0word' : E0=(3+2*alpha+delta)::E :=
    hE0word.trans (congrArg (fun n : Nat => n::E) he)
  let nu := exitCarry E.reverse 1
  have hNu : nu≤1 := exit_bound E.reverse 1 (by decide)
    (fun a ha => hE a (List.mem_reverse.mp ha))
  let zeta := exitCarry E0.reverse 1
  have hZeta : zeta≤1 := hE0bit
  have hImage57 : aligned (Q 57) 0 1=
      17::(6+zeta)::aligned E0 1 1 := by
    rw [h57word1,aligned_cons]
    have hTail : exitCarry (13::E0).reverse 1=1 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
      change (13+zeta)/10=1
      omega
    rw [hTail]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    rw [aligned_cons]
    change 17::((13+0)%10+(13+zeta)%10)::aligned E0 ((13+0)/10) 1=
      17::(6+zeta)::aligned E0 1 1
    have hm : (13+zeta)%10=3+zeta := by omega
    rw [hm]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    congr 2 <;> omega
  have hWord58 : Q 58=17::(6+zeta)::aligned E0 1 1 :=
    h58Aligned.trans hImage57
  have hImageE0 : bounded (aligned E0 1 1) := fun a ha => h58Bound a
    (by rw [hWord58]; exact List.mem_cons_of_mem 17 (List.mem_cons_of_mem (6+zeta) ha))
  have hImageE0bit : exitCarry (aligned E0 1 1).reverse 1≤1 :=
    exit_bound (aligned E0 1 1).reverse 1 (by decide)
      (fun a ha => hImageE0 a (List.mem_reverse.mp ha))
  have hTail58Reverse : exitCarry ((6+zeta)::aligned E0 1 1).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (6+zeta+exitCarry (aligned E0 1 1).reverse 1)/10=0
    omega
  have h58Reverse : exitCarry (Q 58).reverse 1=1 := by
    rw [hWord58,List.reverse_cons,exit_append]
    change (17+exitCarry ((6+zeta)::aligned E0 1 1).reverse 1)/10=1
    omega
  have h59word0 : Q 59=14::(Q 59).tail :=
    head_word (Q 59) 14 (by decide) hHeadRows.2.2.1
  have hMap58Full : paddedScan (Q 58) 1 1 6 4=Q 59++[10] := by
    change paddedScan (Q 58) 1 1 (5+exitCarry (Q 58).reverse 1) 4=Q 59++[10] at hMap58
    simpa only [h58Reverse,Nat.reduceAdd] using hMap58
  have hTail58 : paddedScan ((6+zeta)::aligned E0 1 1) 1 1 7 4=
      (Q 59).tail++[10] := by
    have hh := congrArg List.tail hMap58Full
    rw [hWord58,padded_scan_cons,h59word0] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan ((6+zeta)::aligned E0 1 1) 1 1
      ((17+exitCarry ((6+zeta)::aligned E0 1 1).reverse 1)%10) 4=
      (Q 59).tail++[10] at hh
    simpa only [hTail58Reverse,Nat.reduceAdd,Nat.reduceMod] using hh
  have h59tailne : (Q 59).tail≠[] := by
    intro hNil
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail58
    rw [padded_scan_cons,hNil] at hh
    simp only [List.nil_append,List.headD_cons] at hh
    change (6+zeta+1)%10+7=10 at hh
    omega
  obtain ⟨a59,F0,h59tailword⟩ := List.exists_cons_of_ne_nil h59tailne
  have ha59 : a59=14+zeta := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hTail58
    rw [padded_scan_cons,h59tailword] at hh
    simp only [List.cons_append,List.headD_cons] at hh
    change (6+zeta+1)%10+7=a59 at hh
    omega
  have h59tailword' : (Q 59).tail=(14+zeta)::F0 :=
    h59tailword.trans (congrArg (fun n : Nat => n::F0) ha59)
  have h59word1 : Q 59=14::(14+zeta)::F0 :=
    h59word0.trans (congrArg (fun W : List Nat => 14::W) h59tailword')
  have hF0 : bounded F0 := fun a ha => h59Bound a
    (by rw [h59word1]; exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem (14+zeta) ha))
  let rho := exitCarry F0.reverse 1
  have hRho : rho≤1 := exit_bound F0.reverse 1 (by decide)
    (fun a ha => hF0 a (List.mem_reverse.mp ha))
  let J60 := aligned F0 1 1
  have hImage59 : aligned (Q 59) 0 1=
      9::(9+2*zeta+rho)::J60 := by
    rw [h59word1,aligned_cons]
    have hTail : exitCarry ((14+zeta)::F0).reverse 1=1 := by
      rw [List.reverse_cons,exit_append]
      change (14+zeta+rho)/10=1
      omega
    rw [hTail]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    rw [aligned_cons]
    change 9::((14+zeta+1)%10+(14+zeta+rho)%10)::
      aligned F0 ((14+zeta+1)/10) 1=9::(9+2*zeta+rho)::J60
    have hLow : (14+zeta+1)/10=1 := by omega
    have hm1 : (14+zeta+1)%10=5+zeta := by omega
    have hm2 : (14+zeta+rho)%10=4+zeta+rho := by omega
    rw [hLow,hm1,hm2]
    change 9::(5+zeta+(4+zeta+rho))::J60=9::(9+2*zeta+rho)::J60
    congr 2 <;> omega
  have hWord60 : Q 60=9::(9+2*zeta+rho)::J60 :=
    h60Aligned.trans hImage59
  have hJ60 : bounded J60 := fun a ha => h60Bound a
    (by rw [hWord60]; exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem (9+2*zeta+rho) ha))
  have hJ60bit : exitCarry J60.reverse 0≤1 := exit_bound J60.reverse 0 (by decide)
    (fun a ha => hJ60 a (List.mem_reverse.mp ha))
  have hTail60zero : (9+2*zeta+rho+exitCarry J60.reverse 0)/10=0 := by
    have hh := hHeadRows.2.2.2.2.2
    simpa only [hWord60,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hh
  have hZeros : zeta=0 ∧ rho=0 ∧ exitCarry J60.reverse 0=0 := by omega
  have hE0zero : exitCarry E0.reverse 1=0 := hZeros.1
  have hF0zero : exitCarry F0.reverse 1=0 := hZeros.2.1
  have hImageF0zero : exitCarry (aligned F0 1 1).reverse 0=0 := hZeros.2.2
  have hF0Map : paddedScan (aligned E0 1 1) 0 1
      (6+exitCarry (aligned E0 1 1).reverse 1) 4=F0++[10] := by
    have hh := congrArg List.tail hTail58
    rw [padded_scan_cons,h59tailword'] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    have hm : (6+exitCarry (aligned E0 1 1).reverse 1)%10=
        6+exitCarry (aligned E0 1 1).reverse 1 :=
      Nat.mod_eq_of_lt (by omega)
    simpa only [hZeros.1,Nat.reduceAdd,Nat.reduceDiv,hm] using hh

  let K58 := aligned E 0 1
  let g58 := 7+4*alpha+2*delta+nu
  have hImageE0Word : aligned E0 1 1=g58::K58 := by
    rw [hE0word',aligned_cons]
    change ((3+2*alpha+delta+1)%10+(3+2*alpha+delta+nu)%10)::
      aligned E ((3+2*alpha+delta+1)/10) 1=g58::K58
    have hLow : (3+2*alpha+delta+1)/10=0 := by omega
    have hm1 : (3+2*alpha+delta+1)%10=3+2*alpha+delta+1 :=
      Nat.mod_eq_of_lt (by omega)
    have hm2 : (3+2*alpha+delta+nu)%10=3+2*alpha+delta+nu :=
      Nat.mod_eq_of_lt (by omega)
    rw [hLow,hm1,hm2]
    change (3+2*alpha+delta+1+(3+2*alpha+delta+nu))::K58=g58::K58
    congr 1 <;> dsimp only [g58] <;> omega
  have hK58 : bounded K58 := fun a ha => hImageE0 a
    (by rw [hImageE0Word]; exact List.mem_cons_of_mem g58 ha)
  have hK58bit : exitCarry K58.reverse 1≤1 := exit_bound K58.reverse 1 (by decide)
    (fun a ha => hK58 a (List.mem_reverse.mp ha))
  let q58 := exitCarry (aligned E0 1 1).reverse 1
  have hq58 : q58=(g58+exitCarry K58.reverse 1)/10 := by
    simp only [q58,hImageE0Word,List.reverse_cons,exit_append,exitCarry]
  have hF0ne : F0≠[] := by
    intro hNil
    have hh := congrArg List.length hF0Map
    simp only [hImageE0Word,padded_scan_length,hNil,List.length_append,
      List.length_cons,List.length_nil] at hh
    omega
  obtain ⟨f,F,hF0word⟩ := List.exists_cons_of_ne_nil hF0ne
  have hF : bounded F := fun a ha => hF0 a
    (by rw [hF0word]; exact List.mem_cons_of_mem f ha)
  have hFbit : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have hfFormula : f=g58%10+6+q58 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hF0Map
    rw [hImageE0Word,padded_scan_cons,hF0word] at hh
    simp only [List.cons_append,List.headD_cons,Nat.add_zero] at hh
    rw [← hImageE0Word] at hh
    change g58%10+(6+q58)=f at hh
    omega
  have hf9 : f≤9 := by
    simpa only [hF0word,List.headD_cons] using reverse_zero_head F0 1 hF0zero
  have hg58lo : 7≤g58 := by dsimp only [g58]; omega
  have hg58hi : g58≤14 := by dsimp only [g58]; omega
  have hf7 : 7≤f := by omega
  let H60 := aligned F ((f+1)/10) 1
  have hImageF0Word : aligned F0 1 1=
      ((f+1)%10+(f+exitCarry F.reverse 1)%10)::H60 := by
    simpa only [hF0word,H60] using aligned_cons f F 1 1
  have hH60 : bounded H60 := fun a ha => hJ60 a
    (by change a∈aligned F0 1 1; rw [hImageF0Word]
        exact List.mem_cons_of_mem
          ((f+1)%10+(f+exitCarry F.reverse 1)%10) ha)
  have hH60bit : exitCarry H60.reverse 0≤1 := exit_bound H60.reverse 0 (by decide)
    (fun a ha => hH60 a (List.mem_reverse.mp ha))
  have hFquot : (f+exitCarry F.reverse 1)/10=0 := by
    have hh := hF0zero
    rw [hF0word,List.reverse_cons,exit_append] at hh
    exact hh
  have hImageQuot :
      (((f+1)%10+(f+exitCarry F.reverse 1)%10)+exitCarry H60.reverse 0)/10=0 := by
    have hh := hImageF0zero
    rw [hImageF0Word,List.reverse_cons,exit_append] at hh
    exact hh
  have hNine := small_zero_image_nine f (exitCarry F.reverse 1)
    (exitCarry H60.reverse 0) hf7 hf9 hFbit hH60bit hFquot hImageQuot
  have hfEq : f=9 := hNine.1
  have hFzero : exitCarry F.reverse 1=0 := hNine.2.1
  have hH60zero : exitCarry H60.reverse 0=0 := hNine.2.2
  have hSelect := phase58_eighteen_scalar alpha delta nu q58
    (exitCarry K58.reverse 1) hAlpha hDelta hNu hK58bit hq58
    (hfFormula.symm.trans hfEq)
  have hAlphaOne : alpha=1 := hSelect.1
  have hDeltaZero : delta=0 := hSelect.2.1
  have hNuOne : nu=1 := hSelect.2.2
  have hH60Canonical : H60=aligned F 1 1 := by
    simp only [H60,hfEq,Nat.reduceAdd,Nat.reduceDiv]
  have hImage60zero : exitCarry (aligned F 1 1).reverse 0=0 := by
    simpa only [hH60Canonical] using hH60zero
  have hD0Final : D0=7::D := by
    simpa only [hAlphaOne,Nat.reduceAdd] using hD0word'
  have hE0Final : E0=5::E := by
    simpa only [hAlphaOne,hDeltaZero,Nat.reduceMul,Nat.reduceAdd] using hE0word'
  have hF0Final : F0=9::F := hF0word.trans (congrArg (fun n : Nat => n::F) hfEq)
  have hImageE0Final : aligned E0 1 1=12::aligned E 0 1 := by
    simpa only [g58,K58,hAlphaOne,hDeltaZero,hNuOne,
      Nat.reduceMul,Nat.reduceAdd] using hImageE0Word
  have hImageF0Final : aligned F0 1 1=9::aligned F 1 1 := by
    simpa only [hfEq,hFzero,H60,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hImageF0Word
  have h53Final : Q 53=[9,5,18,9]++C := by
    simpa only [hRword,List.cons_append,List.nil_append] using h53
  have h54Final : Q 54=([11,16,9]++aligned C 1 1)++[2] := by
    simpa only [hA11,hVword,hJword,List.cons_append,List.nil_append] using h54
  have h55Final : Q 55=[11,9,7]++D := by
    simpa only [hA11,hBword,hD0Final,List.cons_append,List.nil_append] using h55
  have h56Final : Q 56=[3,9,15]++aligned D 0 0 := by
    simpa only [g56,J56,hAlphaOne,hDeltaZero,Nat.reduceMul,Nat.reduceAdd,
      List.cons_append,List.nil_append] using hWord56
  have h57Final : Q 57=[8,13,5]++E := by
    simpa only [hE0Final,List.cons_append,List.nil_append] using h57word1
  have h58Final : Q 58=[17,6,12]++aligned E 0 1 := by
    simpa only [hZeros.1,hImageE0Final,Nat.add_zero,
      List.cons_append,List.nil_append] using hWord58
  have h59Final : Q 59=[14,14,9]++F := by
    simpa only [hZeros.1,hF0Final,Nat.add_zero,
      List.cons_append,List.nil_append] using h59word1
  have h60Final : Q 60=[9,9,9]++aligned F 1 1 := by
    simpa only [hZeros.1,hZeros.2.1,J60,hImageF0Final,
      Nat.reduceMul,Nat.reduceAdd,List.cons_append,List.nil_append] using hWord60
  have hResidual54Final : paddedScan (aligned C 1 1) 1 0 0 2=D := by
    simpa only [hAlphaOne,Nat.reduceAdd,Nat.reduceMod] using hResidual54
  have hResidual56 : paddedScan (aligned D 0 0) 1 0
      (5+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
    have hh := congrArg List.tail hE0Map
    rw [hD0Image,padded_scan_cons,hE0Final] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan J56 (g56/10) 0
      ((g56+exitCarry J56.reverse 0)%10) 8=E++[16] at hh
    have hg : g56=15 := by dsimp only [g56]; omega
    have hm : (15+exitCarry J56.reverse 0)%10=5+exitCarry J56.reverse 0 := by omega
    simpa only [hg,hm,J56,Nat.reduceDiv] using hh
  have hResidual58 : paddedScan (aligned E 0 1) 1 1
      (2+exitCarry (aligned E 0 1).reverse 1) 4=F++[10] := by
    have hh := congrArg List.tail hF0Map
    rw [hImageE0Final,padded_scan_cons,hF0Final] at hh
    simp only [List.cons_append,List.tail_cons] at hh
    change paddedScan (aligned E 0 1) 1 1
      ((12+exitCarry (aligned E 0 1).reverse 1)%10) 4=F++[10] at hh
    have hm : (12+exitCarry (aligned E 0 1).reverse 1)%10=
        2+exitCarry (aligned E 0 1).reverse 1 := by
      change (12+exitCarry K58.reverse 1)%10=2+exitCarry K58.reverse 1
      omega
    simpa only [hm] using hh

  let Z60 := aligned F 1 1
  have hZ60 : bounded Z60 := by
    simpa only [hH60Canonical,Z60] using hH60
  have hZ60zero : exitCarry Z60.reverse 0=0 := hImage60zero
  have hZ60nine : exitCarry (9::Z60).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry Z60.reverse 0)/10=0
    omega
  have hZ60two : exitCarry (9::9::Z60).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (9+exitCarry (9::Z60).reverse 0)/10=0
    omega
  have h60word : Q 60=9::9::9::Z60 := by
    simpa only [Z60,List.cons_append,List.nil_append] using h60Final
  have h60Reverse : exitCarry (Q 60).reverse 0=0 := by
    rw [h60word,List.reverse_cons,exit_append]
    change (9+exitCarry (9::9::Z60).reverse 0)/10=0
    omega
  have hMap60Full : paddedScan (Q 60) 1 0 5 2=5::Q 61 := by
    change paddedScan (Q 60) 1 0
      (5+exitCarry (Q 60).reverse 0) 2=5::Q 61 at hMap60
    simpa only [h60Reverse,Nat.add_zero] using hMap60
  have hTail60 : paddedScan (9::9::Z60) 1 0 9 2=Q 61 := by
    have hh := congrArg List.tail hMap60Full
    rw [h60word,padded_scan_cons] at hh
    simp only [List.tail_cons] at hh
    change paddedScan (9::9::Z60) 1 0
      ((9+exitCarry (9::9::Z60).reverse 0)%10) 2=Q 61 at hh
    simpa only [hZ60two,Nat.reduceAdd,Nat.reduceMod] using hh
  let K := paddedScan Z60 1 0 9 2
  have hExpand60 : paddedScan (9::9::Z60) 1 0 9 2=9::9::K := by
    rw [padded_scan_cons]
    change 9::paddedScan (9::Z60) 1 0
      ((9+exitCarry (9::Z60).reverse 0)%10) 2=9::9::K
    rw [hZ60nine]
    simp only [Nat.reduceAdd,Nat.reduceMod]
    rw [padded_scan_cons]
    change 9::9::paddedScan Z60 1 0
      ((9+exitCarry Z60.reverse 0)%10) 2=9::9::K
    simp only [hZ60zero,Nat.reduceAdd,Nat.reduceMod,K]
  have h61Final : Q 61=[9,9]++K := by
    simpa only [List.cons_append,List.nil_append] using hTail60.symm.trans hExpand60
  have hK : bounded K := fun a ha => h61Bound a
    (by rw [h61Final]; exact List.mem_cons_of_mem 9 (List.mem_cons_of_mem 9 ha))
  have hDState : Terminal16State (D++[10]) 0 := by
    have hh : Terminal16State (7::(D++[10])) 7 := by
      simpa only [hD0Final,List.cons_append] using hD0State
    have hs := terminal16_normal_step (D++[10]) 7 7 hh (by decide) (by decide)
    simpa only [Nat.reduceSub] using hs
  have hEState : Terminal16State (E++[16,16]) 6 := by
    have hh := padded_terminal16_state (Q 56) (Q 57++[16]) 1 0 4 8 5 h56Bound
      (by decide) (by decide) (by decide) (by rw [h56Reverse]) hMap56Full.symm
    have hs0 : Terminal16State (8::13::5::(E++[16,16])) 5 := by
      simpa only [h57Final,Nat.reduceAdd,List.append_assoc,List.cons_append,
        List.nil_append] using hh
    have hs1 := terminal16_normal_step (13::5::(E++[16,16])) 5 8 hs0
      (by decide) (by decide)
    have hs2 : Terminal16State ((3+10)::5::(E++[16,16])) 3 := by
      simpa only [Nat.reduceSub,Nat.reduceAdd] using hs1
    have hs3 := terminal16_excess_low_step (E++[16,16]) 3 5
      (by decide) (by decide) hs2
    simpa only [Nat.reduceAdd] using hs3
  have hFState : Terminal16State (F++[10,13]) 3 := by
    have hh := padded_terminal16_state (Q 58) (Q 59++[10]) 1 1 6 4 6 h58Bound
      (by decide) (by decide) (by decide) (by rw [h58Reverse]) hMap58Full.symm
    have hs0 : Terminal16State (14::14::9::(F++[10,13])) 6 := by
      simpa only [h59Final,Nat.reduceAdd,List.append_assoc,List.cons_append,
        List.nil_append] using hh
    have hs1 := terminal16_normal_step (14::9::(F++[10,13])) 6 14 hs0
      (by decide) (by decide)
    have hs2 : Terminal16State (14::9::(F++[10,13])) 8 := by
      simpa only [Nat.reduceSub] using hs1
    have hs3 := terminal16_normal_step (9::(F++[10,13])) 8 14 hs2
      (by decide) (by decide)
    have hs4 : Terminal16State (9::(F++[10,13])) 6 := by
      simpa only [Nat.reduceSub] using hs3
    have hs5 := terminal16_normal_step (F++[10,13]) 6 9 hs4
      (by decide) (by decide)
    simpa only [Nat.reduceSub] using hs5
  have hKState : Terminal16State (K++[10]) 10 := by
    have hh := padded_terminal16_state Z60 K 1 0 9 2 10 hZ60
      (by decide) (by decide) (by decide) (by rw [hZ60zero]) (by rfl)
    simpa only [Nat.reduceAdd] using hh
  have hCcan : C=(Q 53).drop 4 := by
    have hh := congrArg (List.drop 4) h53Final
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hDcan : D=(Q 55).drop 3 := by
    have hh := congrArg (List.drop 3) h55Final
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hEcan : E=(Q 57).drop 3 := by
    have hh := congrArg (List.drop 3) h57Final
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hFcan : F=(Q 59).drop 3 := by
    have hh := congrArg (List.drop 3) h59Final
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero] using hh.symm
  have hKcan : K=(Q 61).drop 2 := by
    have hh := congrArg (List.drop 2) h61Final
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero] using hh.symm
  refine ⟨C,D,E,F,K,hRword,
    { leading := hLeadingKeep
      sixty := hSixtyKeep
      later := hLaterKeep
      heads := hHeadsKeep
      phase53 := h53Final
      phase54 := h54Final
      phase55 := h55Final
      phase56 := h56Final
      phase57 := h57Final
      phase58 := h58Final
      phase59 := h59Final
      phase60 := h60Final
      phase61 := h61Final
      canonical53 := hCcan
      canonical55 := hDcan
      canonical57 := hEcan
      canonical59 := hFcan
      canonical61 := hKcan
      source_bounded := hC
      first_bounded := hD
      second_bounded := hE
      third_bounded := hF
      final_bounded := hK
      image54_bounded := ?_
      image56_bounded := hJ56
      image58_bounded := hK58
      image60_bounded := hZ60
      source_reverse := hCzero
      image54_reverse := hAlphaOne
      first_reverse := hDeltaZero
      second_reverse := hNuOne
      third_reverse := hFzero
      image60_reverse := hImage60zero
      source_state := hCState
      first_state := hDState
      second_state := hEState
      third_state := hFState
      final_state := hKState
      residual54 := hResidual54Final
      residual56 := hResidual56
      residual58 := hResidual58
      residual60 := by rfl }⟩
  simpa only [hHCanonical] using hH

end B581PhaseFiftyThreeEighteenLateChain
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581PhaseFiftyThreeEighteenLateChain.phase53_eighteen_late_chain
