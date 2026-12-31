import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete phase30 following map at original state7.
The literal [10,13] state border, source inlet1 and independent
following-image inlet0 are retained. This raw cut has no orbit premise.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581DHeadNinePhaseThirtyStateSeven

private theorem source_cell (x r : Nat)
    (hx : 6≤x) (hr : r≤1) (hZero : (x+r)/10=0)
    (hDeficit : x=6 → r=1) :
    x≤9 ∧ x/10=0 ∧ x%10=x ∧ (x+r)%10=x+r ∧
      13≤2*x+r ∧ 2*x+r≤18 := by
  have hSmall : x+r≤9 := by omega
  have hLower : 13≤2*x+r := by
    by_cases hSix : x=6
    · have hOne := hDeficit hSix
      omega
    · omega
  refine ⟨?_,?_,?_,?_,hLower,?_⟩ <;> omega

private theorem image_cell (g u : Nat)
    (hgLow : 13≤g) (hgHigh : g≤18) (hu : u≤1) :
    (g+u)/10=1 ∧ (g+1)/10=1 ∧
      (g+1)%10+7=g-2 ∧ (g+u)%10=g-10+u ∧
      11≤g-2 ∧ g-2≤16 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> omega

structure PhaseThirtyStateSevenData (T A : List Nat) : Prop where
  source_bounded : bounded T
  image_bounded : bounded (aligned T 0 1)
  output_bounded : bounded A
  source_state : Terminal16State (T++[10,13]) 7
  source_reverse : exitCarry T.reverse 1=0
  full_map : paddedScan (aligned T 0 1) 1 0
    (6+exitCarry (aligned T 0 1).reverse 0) 2=A
  source_nonempty : T≠[]
  source_tail_bounded : bounded T.tail
  source_head_lower : 6≤T.headD 0
  source_head_upper : T.headD 0≤9
  deficit_tail_one : T.headD 0=6 → exitCarry T.tail.reverse 1=1
  source_forward_zero : T.headD 0/10=0
  image_word : aligned T 0 1=
    (2*T.headD 0+exitCarry T.tail.reverse 1)::aligned T.tail 0 1
  following_image_bounded : bounded (aligned T.tail 0 1)
  following_image_bit : exitCarry (aligned T.tail 0 1).reverse 0≤1
  image_reverse : exitCarry (aligned T 0 1).reverse 0=1
  output_nonempty : A≠[]
  output_word : A=(2*T.headD 0+exitCarry T.tail.reverse 1-2)::A.tail
  output_head_lower : 11≤A.headD 0
  output_head_upper : A.headD 0≤16
  output_reverse : exitCarry A.reverse 0=1
  following_map : paddedScan (aligned T.tail 0 1) 1 0
    (2*T.headD 0+exitCarry T.tail.reverse 1-10+
      exitCarry (aligned T.tail 0 1).reverse 0) 2=A.tail
  output_state : Terminal16State (A++[10]) 7

theorem phase30_state_seven_following_cut
    (T A : List Nat)
    (hT : bounded T) (hImage : bounded (aligned T 0 1))
    (hA : bounded A)
    (hState : Terminal16State (T++[10,13]) 7)
    (hReverse : exitCarry T.reverse 1=0)
    (hMap : paddedScan (aligned T 0 1) 1 0
      (6+exitCarry (aligned T 0 1).reverse 0) 2=A) :
    PhaseThirtyStateSevenData T A := by
  have hTNe : T≠[] := by
    intro hNil
    have hBad : (1 : Nat)=0 := by
      simpa only [hNil,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨x,U,hWord⟩ := List.exists_cons_of_ne_nil hTNe
  have hU : bounded U := fun y hy => hT y
    (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  have hStateWord : Terminal16State (x::(U++[10,13])) 7 := by
    simpa only [hWord,List.cons_append] using hState
  have hxLow : 6≤x := by
    have hh := (terminal16_head_bounds (x::(U++[10,13])) 7 hStateWord).1
    simp only [List.cons_append,List.headD_cons] at hh
    omega
  let r := exitCarry U.reverse 1
  have hr : r≤1 := exit_bound U.reverse 1 (by decide)
    (fun y hy => hU y (List.mem_reverse.mp hy))
  have hZero : (x+r)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,r] using hReverse
  have hLiteral :
      exitCarry (U++[10,13]).reverse 1=exitCarry U.reverse 1 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv]
  have hDeficit : x=6 → r=1 := by
    intro hSix
    by_cases hrZero : r=0
    · have hDeficitState : Terminal16State ((7-1)::(U++[10,13])) 7 := by
        simpa only [hSix,Nat.reduceSub] using hStateWord
      exact False.elim (terminal16_deficit_reverse_zero_impossible (U++[10,13]) 7
        (by decide) hDeficitState (hLiteral.trans hrZero))
    · omega
  obtain ⟨hxHigh,hxDiv,hxMod,hxrMod,hgLow,hgHigh⟩ :=
    source_cell x r hxLow hr hZero hDeficit
  let g := 2*x+r
  let G := aligned U 0 1
  have hSum : x+(x+r)=2*x+r := by omega
  have hImageWord : aligned T 0 1=g::G := by
    rw [hWord,aligned_cons]
    change ((x+0)%10+(x+r)%10)::aligned U ((x+0)/10) 1=
      (2*x+r)::aligned U 0 1
    simp only [Nat.add_zero,hxDiv,hxMod,hxrMod,hSum]
  have hG : bounded G := fun y hy => hImage y
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hy)
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  obtain ⟨hImageCarry,hForward,hOut,hPad,hOutLow,hOutHigh⟩ :=
    image_cell g u hgLow hgHigh hu
  have hWholeReverse : exitCarry (aligned T 0 1).reverse 0=1 := by
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,u]
      using hImageCarry
  have hMapSeven : paddedScan (aligned T 0 1) 1 0 7 2=A := by
    simpa only [hWholeReverse,Nat.reduceAdd] using hMap
  have hCons : (g-2)::paddedScan G 1 0 (g-10+u) 2=A := by
    have hh := hMapSeven
    rw [hImageWord,padded_scan_cons] at hh
    change ((g+1)%10+7)::paddedScan G ((g+1)/10) 0 ((g+u)%10) 2=A at hh
    simpa only [hForward,hOut,hPad] using hh
  have hFollowing : paddedScan G 1 0 (g-10+u) 2=A.tail := by
    have hh := congrArg List.tail hCons
    simpa only [List.tail_cons] using hh
  have hAWord : A=(g-2)::A.tail :=
    hCons.symm.trans (congrArg (fun L : List Nat => (g-2)::L) hFollowing)
  have hANe : A≠[] := by
    intro hNil
    exact List.cons_ne_nil _ _ (hCons.trans hNil)
  have hAHead : A.headD 0=g-2 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hCons
    simpa only [List.headD_cons] using hh.symm
  have hATail : bounded A.tail := by
    intro y hy
    have hIn : y∈(g-2)::A.tail := List.mem_cons_of_mem (g-2) hy
    exact hA y (Eq.mp (congrArg (fun L : List Nat => y∈L) hAWord.symm) hIn)
  have hATailBit : exitCarry A.tail.reverse 0≤1 :=
    exit_bound A.tail.reverse 0 (by decide)
      (fun y hy => hATail y (List.mem_reverse.mp hy))
  have hAReverse : exitCarry A.reverse 0=1 := by
    calc
      exitCarry A.reverse 0=
          exitCarry (((g-2)::A.tail).reverse) 0 :=
        congrArg (fun L : List Nat => exitCarry L.reverse 0) hAWord
      _=(g-2+exitCarry A.tail.reverse 0)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
      _=1 := by omega
  have hAState : Terminal16State (A++[10]) 7 := by
    have hh := padded_terminal16_state (aligned T 0 1) A 1 0 7 2 7
      hImage (by decide) (by decide) (by decide)
      (by simpa only [hWholeReverse] using (rfl : (7 : Nat)+1=7+1))
      hMapSeven.symm
    simpa only [Nat.reduceAdd] using hh
  refine
    { source_bounded := hT
      image_bounded := hImage
      output_bounded := hA
      source_state := hState
      source_reverse := hReverse
      full_map := hMap
      source_nonempty := hTNe
      source_tail_bounded := ?_
      source_head_lower := ?_
      source_head_upper := ?_
      deficit_tail_one := ?_
      source_forward_zero := ?_
      image_word := ?_
      following_image_bounded := ?_
      following_image_bit := ?_
      image_reverse := hWholeReverse
      output_nonempty := hANe
      output_word := ?_
      output_head_lower := ?_
      output_head_upper := ?_
      output_reverse := hAReverse
      following_map := ?_
      output_state := hAState }
  · simpa only [hWord,List.tail_cons] using hU
  · simpa only [hWord,List.headD_cons] using hxLow
  · simpa only [hWord,List.headD_cons] using hxHigh
  · simpa only [hWord,List.headD_cons,List.tail_cons,r] using hDeficit
  · simpa only [hWord,List.headD_cons] using hxDiv
  · simpa only [hWord,List.headD_cons,List.tail_cons,g,G,r] using hImageWord
  · simpa only [hWord,List.tail_cons,G] using hG
  · simpa only [hWord,List.tail_cons,G,u] using hu
  · simpa only [hWord,List.headD_cons,List.tail_cons,g,r] using hAWord
  · simpa only [hAHead] using hOutLow
  · simpa only [hAHead] using hOutHigh
  · simpa only [hWord,List.headD_cons,List.tail_cons,g,G,r,u] using hFollowing

end B581DHeadNinePhaseThirtyStateSeven
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581DHeadNinePhaseThirtyStateSeven.phase30_state_seven_following_cut
