import P196.UniformCapLeftTailDynamics.RootEightB581DHeadNinePhaseThirtyStateSeven
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadNineFollowingScanExclusion

/-! The phase29 head9 arm retains the complete phase30/32/34 history.
Its next source cell is forced to4; the actual following reverse inlet1
equals1. The phase29 heads6/8 are outside this conditional implication.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581DHeadNinePhaseThirtyStateSeven B581DHeadNineFollowingScanExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadNinePhaseTwentyNineNine

private theorem reverse_zero_head_upper (L : List Nat)
    (h : exitCarry L.reverse 0=0) : L.headD 0≤9 := by
  cases L with
  | nil => decide
  | cons x X =>
    have hq : (x+exitCarry X.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using h
    have hx : x≤9 := by omega
    simpa only [List.headD_cons] using hx

private theorem sixteen_cell (r u : Nat) (hr : r≤1) (hu : u≤1) :
    (16+1)/10=1 ∧
    (16+1)%10+(16+r)%10=13+r ∧
    (13+r+u)/10=1 ∧
    (13+r+1)%10+3=7+r := by
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem middle_cell (r s v : Nat)
    (hr : r≤1) (hs : s≤1) (hv : v≤1) :
    (7+r)/10=0 ∧
    (7+r)%10+(7+r+s)%10=14+2*r+s ∧
    (14+2*r+s+v)/10=1 ∧
    (14+2*r+s+1)%10+3=8+2*r+s := by
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem output_bound_forces_zero (r s d : Nat)
    (hHead : d=8+2*r+s) (hUpper : d≤9) : r=0 := by
  omega

private theorem sixteen_following_ports (A C D : List Nat)
    (h : HeadNineFollowingScanData A C D) (hHead : A.headD 0=16) :
    exitCarry A.tail.reverse 0=0 ∧ C.headD 0=7 ∧
      D.headD 0=8+exitCarry C.tail.reverse 1 := by
  have hANe : A≠[] := by
    intro hNil
    have hBad : (0 : Nat)=16 := by
      simpa only [hNil,List.headD_nil] using hHead
    omega
  obtain ⟨a,R,hAWord⟩ := List.exists_cons_of_ne_nil hANe
  obtain ⟨c,V,hCWord⟩ := List.exists_cons_of_ne_nil h.middle_nonempty
  obtain ⟨d,F,hDWord⟩ := List.exists_cons_of_ne_nil h.output_nonempty
  have ha : a=16 := by simpa only [hAWord,List.headD_cons] using hHead
  subst a
  have hR : bounded R := fun y hy => h.source_bounded y
    (by rw [hAWord]; exact List.mem_cons_of_mem 16 hy)
  let r := exitCarry R.reverse 0
  have hr : r≤1 := exit_bound R.reverse 0 (by decide)
    (fun y hy => hR y (List.mem_reverse.mp hy))
  let G := aligned R 1 0
  have hFirstWord : aligned A 1 0=(13+r)::G := by
    have hDigits := sixteen_cell r 0 hr (by decide)
    rw [hAWord,aligned_cons]
    change ((16+1)%10+(16+r)%10)::aligned R ((16+1)/10) 0=
      (13+r)::aligned R 1 0
    rw [hDigits.1,hDigits.2.1]
  have hG : bounded G := fun y hy => h.first_image_bounded y
    (by rw [hFirstWord]; exact List.mem_cons_of_mem (13+r) hy)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hFirstDigits := sixteen_cell r u hr hu
  have hFirstReverse : exitCarry (aligned A 1 0).reverse 0=1 := by
    simpa only [hFirstWord,List.reverse_cons,exit_append,exitCarry,u]
      using hFirstDigits.2.2.1
  have hFull32 : paddedScan (aligned A 1 0) 1 0 3 8=C++[16] := by
    simpa only [hFirstReverse,Nat.reduceAdd] using h.map32
  have hCHead : c=7+r := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull32
    simpa only [hFirstWord,padded_scan_cons,hCWord,List.cons_append,
      List.headD_cons,hFirstDigits.2.2.2] using hh.symm
  have hV : bounded V := fun y hy => h.middle_bounded y
    (by rw [hCWord]; exact List.mem_cons_of_mem c hy)
  let s := exitCarry V.reverse 1
  have hs : s≤1 := exit_bound V.reverse 1 (by decide)
    (fun y hy => hV y (List.mem_reverse.mp hy))
  let K := aligned V 0 1
  have hSecondWord : aligned C 0 1=(14+2*r+s)::K := by
    have hDigits := middle_cell r s 0 hr hs (by decide)
    rw [hCWord,aligned_cons]
    change ((c+0)%10+(c+s)%10)::aligned V ((c+0)/10) 1=
      (14+2*r+s)::aligned V 0 1
    rw [hCHead]
    simp only [Nat.add_zero,hDigits.1,hDigits.2.1]
  have hK : bounded K := fun y hy => h.second_image_bounded y
    (by rw [hSecondWord]; exact List.mem_cons_of_mem (14+2*r+s) hy)
  let v := exitCarry K.reverse 1
  have hv : v≤1 := exit_bound K.reverse 1 (by decide)
    (fun y hy => hK y (List.mem_reverse.mp hy))
  have hSecondDigits := middle_cell r s v hr hs hv
  have hSecondReverse : exitCarry (aligned C 0 1).reverse 1=1 := by
    simpa only [hSecondWord,List.reverse_cons,exit_append,exitCarry,v]
      using hSecondDigits.2.2.1
  have hFull34 : paddedScan (aligned C 0 1) 1 1 3 4=D++[10] := by
    simpa only [hSecondReverse,Nat.reduceAdd] using h.map34
  have hDHead : d=8+2*r+s := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull34
    simpa only [hSecondWord,padded_scan_cons,hDWord,List.cons_append,
      List.headD_cons,hSecondDigits.2.2.2] using hh.symm
  have hDUpper : d≤9 := by
    simpa only [hDWord,List.headD_cons] using h.output_head_upper
  have hrZero : r=0 := output_bound_forces_zero r s d hDHead hDUpper
  refine ⟨?_,?_,?_⟩
  · simpa only [hAWord,List.tail_cons,r] using hrZero
  · simpa only [hCWord,List.headD_cons,hrZero,Nat.add_zero] using hCHead
  · simpa only [hDWord,hCWord,List.headD_cons,List.tail_cons,
      hrZero,Nat.mul_zero,Nat.add_zero,s] using hDHead

private theorem tail_image_nine (g v : Nat)
    (hgLow : 2≤g) (hgHigh : g≤18) (hv : v≤1)
    (hOut : (g+1)%10+(8+(g+v)/10)≤9) : g=9 := by
  by_cases hSmall : g≤8
  · have hMod : (g+1)%10=g+1 := by omega
    have hDiv : (g+v)/10=0 := by omega
    rw [hMod,hDiv] at hOut
    omega
  · by_cases hNine : g=9
    · exact hNine
    · have hLarge : 10≤g := by omega
      have hMod : (g+1)%10=g-9 := by omega
      have hDiv : (g+v)/10=1 := by omega
      rw [hMod,hDiv] at hOut
      omega

structure PhaseTwentyNineNineData (T A C D : List Nat) : Prop where
  phase30 : PhaseThirtyStateSevenData T A
  following : HeadNineFollowingScanData A C D
  source_head_nine : T.headD 0=9
  source_tail_bounded : bounded T.tail
  source_tail_state : Terminal16State (T.tail++[10,13]) 2
  source_tail_reverse : exitCarry T.tail.reverse 1=0
  source_tail_nonempty : T.tail≠[]
  source_second_four : T.tail.headD 0=4
  source_word : T=9::4::T.tail.tail
  following_source_bounded : bounded T.tail.tail
  following_source_reverse : exitCarry T.tail.tail.reverse 1=1
  following_source_state : Terminal16State (T.tail.tail++[10,13]) 2
  output_head_sixteen : A.headD 0=16
  output_tail_reverse : exitCarry A.tail.reverse 0=0
  output_tail_state : Terminal16State (A.tail++[10]) 9
  middle_head_seven : C.headD 0=7
  last_head : D.headD 0=8+exitCarry C.tail.reverse 1
  following_image_bounded : bounded (aligned T.tail.tail 0 1)
  following_image_bit : exitCarry (aligned T.tail.tail 0 1).reverse 0≤1
  source_tail_image : aligned T.tail 0 1=9::aligned T.tail.tail 0 1
  source_tail_image_reverse :
    exitCarry (aligned T.tail 0 1).reverse 0=
      exitCarry (aligned T.tail.tail 0 1).reverse 0
  output_word : A=16::
    (8+exitCarry (aligned T.tail.tail 0 1).reverse 0)::A.tail.tail
  output_second_cases : A.tail.headD 0=8 ∨ A.tail.headD 0=9
  following_map : paddedScan (aligned T.tail.tail 0 1) 1 0
    ((9+exitCarry (aligned T.tail.tail 0 1).reverse 0)%10) 2=A.tail.tail


/-- The phase29 head9 arm forces its next source cell to4.
All earlier records and the full remaining phase30 map are retained. -/
theorem phase29_nine_requires_second_four
    (T A C D : List Nat)
    (hThirty : PhaseThirtyStateSevenData T A)
    (hFollowing : HeadNineFollowingScanData A C D)
    (hHead : T.headD 0=9) :
    PhaseTwentyNineNineData T A C D := by
  obtain ⟨x,U,hTWord⟩ := List.exists_cons_of_ne_nil hThirty.source_nonempty
  have hx : x=9 := by
    simpa only [hTWord,List.headD_cons] using hHead
  subst x
  have hU : bounded U := by
    simpa only [hTWord,List.tail_cons] using hThirty.source_tail_bounded
  have hUReverse : exitCarry U.reverse 1=0 := by
    have hh : (9+exitCarry U.reverse 1)/10=0 := by
      simpa only [hTWord,List.reverse_cons,exit_append,exitCarry]
        using hThirty.source_reverse
    omega
  have hStateWord : Terminal16State (9::(U++[10,13])) 7 := by
    simpa only [hTWord,List.cons_append] using hThirty.source_state
  have hUState : Terminal16State (U++[10,13]) 2 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (U++[10,13]) 7 9 hStateWord
        (by decide) (by decide)
  have hUNe : U≠[] := by
    intro hNil
    have hh : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hUReverse
    omega
  have hAHead : A.headD 0=16 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hThirty.output_word
    simpa only [hTWord,List.headD_cons,List.tail_cons,hUReverse,
      Nat.reduceMul,Nat.add_zero,Nat.reduceSub] using hh
  obtain ⟨a,R,hAWord⟩ := List.exists_cons_of_ne_nil hThirty.output_nonempty
  have ha : a=16 := by
    simpa only [hAWord,List.headD_cons] using hAHead
  subst a
  obtain ⟨hATailReverse,hCHead,hDHead⟩ :=
    sixteen_following_ports A C D hFollowing hAHead
  have hRReverse : exitCarry R.reverse 0=0 := by
    simpa only [hAWord,List.tail_cons] using hATailReverse
  have hAStateWord : Terminal16State (16::(R++[10])) 7 := by
    simpa only [hAWord,List.cons_append] using hThirty.output_state
  have hRState : Terminal16State (R++[10]) 9 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (R++[10]) 7 16 hAStateWord
        (by decide) (by decide)
  obtain ⟨y,V,hUWord⟩ := List.exists_cons_of_ne_nil hUNe
  have hV : bounded V := fun z hz => hU z
    (by rw [hUWord]; exact List.mem_cons_of_mem y hz)
  have hUStateWord : Terminal16State (y::(V++[10,13])) 2 := by
    simpa only [hUWord,List.cons_append] using hUState
  have hyLow : 1≤y := by
    have hh := (terminal16_head_bounds (y::(V++[10,13])) 2 hUStateWord).1
    simp only [List.cons_append,List.headD_cons] at hh
    omega
  let r := exitCarry V.reverse 1
  have hr : r≤1 := exit_bound V.reverse 1 (by decide)
    (fun z hz => hV z (List.mem_reverse.mp hz))
  have hZero : (y+r)/10=0 := by
    simpa only [hUWord,List.reverse_cons,exit_append,exitCarry,r]
      using hUReverse
  have hyDiv : y/10=0 := by omega
  have hyMod : y%10=y := by omega
  have hyrMod : (y+r)%10=y+r := by omega
  have hSum : y+(y+r)=2*y+r := by omega
  let g := 2*y+r
  have hgLow : 2≤g := by change 2≤2*y+r; omega
  have hgHigh : g≤18 := by change 2*y+r≤18; omega
  let G := aligned V 0 1
  have hImageU : aligned U 0 1=g::G := by
    rw [hUWord,aligned_cons]
    change ((y+0)%10+(y+r)%10)::aligned V ((y+0)/10) 1=
      (2*y+r)::aligned V 0 1
    simp only [Nat.add_zero,hyDiv,hyMod,hyrMod,hSum]
  have hImageUBase : bounded (aligned U 0 1) := by
    simpa only [hTWord,List.tail_cons] using hThirty.following_image_bounded
  have hG : bounded G := fun z hz => hImageUBase z
    (by rw [hImageU]; exact List.mem_cons_of_mem g hz)
  let v := exitCarry G.reverse 0
  have hv : v≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hImageUReverse : exitCarry (aligned U 0 1).reverse 0=(g+v)/10 := by
    simp only [hImageU,List.reverse_cons,exit_append,exitCarry,v]
  have hTailMap : paddedScan (aligned U 0 1) 1 0
      (8+exitCarry (aligned U 0 1).reverse 0) 2=R := by
    simpa only [hTWord,hAWord,List.headD_cons,List.tail_cons,hUReverse,
      Nat.reduceMul,Nat.add_zero,Nat.reduceSub] using hThirty.following_map
  have hTailCons :
      ((g+1)%10+(8+(g+v)/10))::
        paddedScan G ((g+1)/10) 0 ((g+v)%10) 2=R := by
    have hh := hTailMap
    rw [hImageUReverse,hImageU,padded_scan_cons] at hh
    change ((g+1)%10+(8+(g+v)/10))::
      paddedScan G ((g+1)/10) 0 ((g+v)%10) 2=R at hh
    exact hh
  have hRHead : R.headD 0=(g+1)%10+(8+(g+v)/10) := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hTailCons
    simpa only [List.headD_cons] using hh.symm
  have hOut : (g+1)%10+(8+(g+v)/10)≤9 := by
    rw [← hRHead]
    exact reverse_zero_head_upper R hRReverse
  have hgNine : g=9 := tail_image_nine g v hgLow hgHigh hv hOut
  have hEq : 2*y+r=9 := hgNine
  have hyFour : y=4 := by omega
  have hrOne : r=1 := by omega
  have hUFour : U=4::V := by
    simpa only [hyFour] using hUWord
  have hVStateWord : Terminal16State (4::(V++[10,13])) 2 := by
    simpa only [hUFour,List.cons_append] using hUState
  have hVState : Terminal16State (V++[10,13]) 2 := by
    simpa only [Nat.reduceSub] using
      terminal16_normal_step (V++[10,13]) 2 4 hVStateWord
        (by decide) (by decide)
  have hImageNine : aligned U 0 1=9::G :=
    hImageU.trans (congrArg (fun n : Nat => n::G) hgNine)
  have hOwn : (9+v)/10=v := by omega
  have hImageReverse : exitCarry (aligned U 0 1).reverse 0=v := by
    rw [hImageUReverse,hgNine,hOwn]
  have hTailFinal : (8+v)::paddedScan G 1 0 ((9+v)%10) 2=R := by
    simpa only [hgNine,hOwn,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,Nat.zero_add] using hTailCons
  have hResidual : paddedScan G 1 0 ((9+v)%10) 2=R.tail := by
    have hh := congrArg List.tail hTailFinal
    simpa only [List.tail_cons] using hh
  have hRWord : R=(8+v)::R.tail :=
    hTailFinal.symm.trans (congrArg (fun L : List Nat => (8+v)::L) hResidual)
  have hAFull : A=16::(8+v)::R.tail :=
    hAWord.trans (congrArg (fun L : List Nat => 16::L) hRWord)
  have hRHeadFinal : R.headD 0=8+v := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hRWord
    simpa only [List.headD_cons] using hh
  have hRHeadCases : R.headD 0=8 ∨ R.headD 0=9 := by omega
  refine
    { phase30 := hThirty
      following := hFollowing
      source_head_nine := hHead
      source_tail_bounded := ?_
      source_tail_state := ?_
      source_tail_reverse := ?_
      source_tail_nonempty := ?_
      source_second_four := ?_
      source_word := ?_
      following_source_bounded := ?_
      following_source_reverse := ?_
      following_source_state := ?_
      output_head_sixteen := hAHead
      output_tail_reverse := hATailReverse
      output_tail_state := ?_
      middle_head_seven := hCHead
      last_head := hDHead
      following_image_bounded := ?_
      following_image_bit := ?_
      source_tail_image := ?_
      source_tail_image_reverse := ?_
      output_word := ?_
      output_second_cases := ?_
      following_map := ?_ }
  · simpa only [hTWord,List.tail_cons] using hU
  · simpa only [hTWord,List.tail_cons] using hUState
  · simpa only [hTWord,List.tail_cons] using hUReverse
  · simpa only [hTWord,List.tail_cons] using hUNe
  · simp only [hTWord,hUFour,List.tail_cons,List.headD_cons]
  · simp only [hTWord,hUFour,List.tail_cons]
  · simpa only [hTWord,hUFour,List.tail_cons] using hV
  · simpa only [hTWord,hUFour,List.tail_cons,r] using hrOne
  · simpa only [hTWord,hUFour,List.tail_cons] using hVState
  · simpa only [hAWord,List.tail_cons] using hRState
  · simpa only [hTWord,hUFour,List.tail_cons,G] using hG
  · simpa only [hTWord,hUFour,List.tail_cons,G,v] using hv
  · simpa only [hTWord,hUFour,List.tail_cons,G] using hImageNine
  · simpa only [hTWord,hUFour,List.tail_cons,G,v] using hImageReverse
  · simpa only [hAWord,List.tail_cons,G,v,hTWord,hUFour] using hAFull
  · simpa only [hAWord,List.tail_cons] using hRHeadCases
  · simpa only [hAWord,hTWord,hUFour,List.tail_cons,G,v] using hResidual

end B581DHeadNinePhaseTwentyNineNine
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHeadNinePhaseTwentyNineNine.phase29_nine_requires_second_four
