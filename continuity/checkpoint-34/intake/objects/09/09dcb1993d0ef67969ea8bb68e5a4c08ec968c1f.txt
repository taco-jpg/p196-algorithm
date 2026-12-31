import P196.UniformCapLeftTailDynamics.RootEightB581U9PhaseTwentyEightCarryRelation

/-! Reuse the existing phase26/28 carry relation at the SAME source-one,
target-zero ports. Retain the full phase28 map and both literal borders.
The two target heads have different complete following-port consequences.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open BackwardResidualCarryCompatibility B581U9PhaseTwentyEightCarryRelation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9PhaseTwentyEightOneZeroCut

private theorem selected_source_flags
    (t r u a x : Nat) (ht : t≤1) (hr : r≤1) (hu : u≤1) (ha : a≤1)
    (hX : x=(6+4*1+2*t+r+1)%10+(4+(6+4*1+2*t+r+u)/10))
    (hSource : (x+a)/10=1) :
    t=1 ∧ r=1 ∧ x=9 ∧ a=1 := by
  have hMod : (6+4*1+2*t+r+1)%10=1+2*t+r := by omega
  have hDiv : (6+4*1+2*t+r+u)/10=1 := by omega
  have hLinear : x=6+2*t+r := by
    rw [hMod,hDiv] at hX
    omega
  clear hX hMod hDiv
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem bit_decimal (b : Nat) (hb : b≤1) :
    (9+b)/10=b ∧ b/10=0 ∧ (7+b≠10) ∧ (b=0 ∨ b=1) := by
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem state_four_positive_image_scalar
    (x r k : Nat) (hx : x≤14) (hr : r≤1) (hk : k≤1)
    (hSource : (x+r)/10=1)
    (hImage : (x%10+(x+r)%10+k)/10=1)
    (hExcess : x=14 → r=0) :
    x=9 ∧ r=1 ∧ k=1 := by
  have hCases : x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 := by omega
  rcases hCases with h9|h10|h11|h12|h13|h14
  · subst x
    refine ⟨rfl,?_,?_⟩ <;> omega
  · subst x
    omega
  · subst x
    omega
  · subst x
    omega
  · subst x
    omega
  · have hr0 : r=0 := hExcess h14
    subst x
    subst r
    omega

structure PhaseTwentyEightEightTailData (A D : List Nat) : Prop where
  source_word : A=9::A.tail
  source_tail_reverse : exitCarry A.tail.reverse 1=1
  source_tail_bounded : bounded A.tail
  source_tail_image_bounded : bounded (aligned A.tail 0 1)
  source_tail_image_reverse : exitCarry (aligned A.tail 0 1).reverse 1=1
  source_tail_state : Terminal16State (A.tail++[16,16]) 5
  target_word : D=0::D.tail
  target_nonempty : D≠[]
  target_reverse : exitCarry D.reverse 1=0
  residual_map : paddedScan (aligned A.tail 0 1) 1 1 0 4=D.tail++[10]

private theorem state_four_image_one_complete_cut
    (A D : List Nat) (hA : bounded A) (hD : bounded D)
    (hImage : bounded (aligned A 0 1))
    (hState : Terminal16State (A++[16,16]) 4) (hANe : A≠[])
    (hSource : exitCarry A.reverse 1=1)
    (hImageOne : exitCarry (aligned A 0 1).reverse 1=1)
    (hMap : paddedScan (aligned A 0 1) 1 1 0 4=D++[10]) :
    PhaseTwentyEightEightTailData A D := by
  obtain ⟨x,C,hAWord⟩ := List.exists_cons_of_ne_nil hANe
  have hC : bounded C := fun y hy => hA y
    (by rw [hAWord]; exact List.mem_cons_of_mem x hy)
  let r := exitCarry C.reverse 1
  have hr : r≤1 := exit_bound C.reverse 1 (by decide)
    (fun y hy => hC y (List.mem_reverse.mp hy))
  have hx : x≤14 := by
    have hh := (terminal16_head_bounds (A++[16,16]) 4 hState).2
    simpa only [hAWord,List.cons_append,List.headD_cons] using hh
  have hSourceQuotient : (x+r)/10=1 := by
    simpa only [hAWord,List.reverse_cons,exit_append,exitCarry,r] using hSource
  have hExcess : x=14 → r=0 := by
    intro hx14
    by_cases hr0 : r=0
    · exact hr0
    · have hr1 : r=1 := by
        rcases (bit_decimal r hr).2.2.2 with hZero|hOne
        · exact False.elim (hr0 hZero)
        · exact hOne
      have hState14 : Terminal16State ((4+10)::(C++[16,16])) 4 := by
        simpa only [hAWord,hx14,List.cons_append] using hState
      have hPad : bounded (C++[16,16]) := by
        intro y hy
        rcases List.mem_append.mp hy with hy|hy
        · exact hC y hy
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with rfl|rfl <;> decide
      have hBorder : exitCarry (C++[16,16]).reverse 1=1 :=
        (terminal_sixteen_sixteen_reverse_one C).trans hr1
      exact False.elim (terminal16_excess_reverse_impossible
        (C++[16,16]) 4 hState14 hPad hBorder)
  let g := x%10+(x+r)%10
  let G := aligned C (x/10) 1
  have hImageWord : aligned A 0 1=g::G := by
    simp only [hAWord,aligned_cons,Nat.add_zero,g,G,r]
  have hG : bounded G := fun y hy => hImage y
    (by rw [hImageWord]; exact List.mem_cons_of_mem g hy)
  let k := exitCarry G.reverse 1
  have hk : k≤1 := exit_bound G.reverse 1 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hImageQuotient : (g+k)/10=1 := by
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,k]
      using hImageOne
  obtain ⟨hx9,hr1,hk1⟩ := state_four_positive_image_scalar x r k
    hx hr hk hSourceQuotient hImageQuotient hExcess
  have hg9 : g=9 := by
    simp only [g,hx9,hr1,Nat.reduceAdd,Nat.reduceMod]
  have hGWord : G=aligned C 0 1 := by
    simp only [G,hx9,Nat.reduceDiv]
  have hCImage : bounded (aligned C 0 1) :=
    Eq.mp (congrArg (fun L : List Nat => bounded L) hGWord) hG
  have hCImageOne : exitCarry (aligned C 0 1).reverse 1=1 :=
    Eq.mp (congrArg (fun L : List Nat => exitCarry L.reverse 1=1) hGWord) hk1
  have hFull : 0::paddedScan (aligned C 0 1) 1 1 0 4=D++[10] := by
    have hh := hMap
    rw [hImageWord,padded_scan_cons] at hh
    change ((g+1)%10+0)::paddedScan G ((g+1)/10) 1
      ((g+k)%10) 4=D++[10] at hh
    simpa only [hg9,hk1,hGWord,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] using hh
  have hDNe : D≠[] := by
    intro hNil
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull
    have hBad : (0 : Nat)=10 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    exact (by decide : (0 : Nat)≠10) hBad
  obtain ⟨d,E,hDWord⟩ := List.exists_cons_of_ne_nil hDNe
  have hCons : 0::paddedScan (aligned C 0 1) 1 1 0 4=d::(E++[10]) := by
    simpa only [hDWord,List.cons_append] using hFull
  have hd : 0=d := (List.cons.inj hCons).1
  have hDTail : D.tail=E := congrArg List.tail hDWord
  have hDZeroWord : D=0::E :=
    hDWord.trans (congrArg (fun n : Nat => n::E) hd.symm)
  have hDCanonical : D=0::D.tail :=
    hDZeroWord.trans (congrArg (fun L : List Nat => 0::L) hDTail.symm)
  have hE : bounded E := fun y hy => hD y
    (by rw [hDWord]; exact List.mem_cons_of_mem d hy)
  let z := exitCarry E.reverse 1
  have hz : z≤1 := exit_bound E.reverse 1 (by decide)
    (fun y hy => hE y (List.mem_reverse.mp hy))
  have hzDiv : z/10=0 := (bit_decimal z hz).2.1
  have hDReverse : exitCarry D.reverse 1=0 := by
    simpa only [hDZeroWord,List.reverse_cons,exit_append,exitCarry,
      Nat.zero_add,z] using hzDiv
  have hTailMap : paddedScan (aligned C 0 1) 1 1 0 4=D.tail++[10] :=
    (List.cons.inj hCons).2.trans
      (congrArg (fun L : List Nat => L++[10]) hDTail.symm)
  have hATail : A.tail=C := congrArg List.tail hAWord
  have hA9C : A=9::C := hAWord.trans (congrArg (fun n : Nat => n::C) hx9)
  have hA9 : A=9::A.tail :=
    hA9C.trans (congrArg (fun L : List Nat => 9::L) hATail.symm)
  have hState9 : Terminal16State (9::(C++[16,16])) 4 := by
    simpa only [hA9C,List.cons_append] using hState
  have hCState : Terminal16State (C++[16,16]) 5 :=
    terminal16_normal_step (C++[16,16]) 4 9 hState9 (by decide) (by decide)
  exact
    { source_word := hA9
      source_tail_reverse := by simpa only [hATail] using hr1
      source_tail_bounded := by simpa only [hATail] using hC
      source_tail_image_bounded := by simpa only [hATail] using hCImage
      source_tail_image_reverse := by simpa only [hATail] using hCImageOne
      source_tail_state := by simpa only [hATail] using hCState
      target_word := hDCanonical
      target_nonempty := hDNe
      target_reverse := hDReverse
      residual_map := by simpa only [hATail] using hTailMap }

structure PhaseTwentyEightOneZeroData
    (W A T : List Nat) (q t r u x : Nat) : Prop where
  original_word : W=x::A
  original_head_formula :
    x=(6+4*q+2*t+r+1)%10+(4+(6+4*q+2*t+r+u)/10)
  source_state : Terminal16State (W++[16,16]) 5
  target_bounded : bounded T
  original_target_state :
    Terminal16State (T++[10,13]) (7+exitCarry W.reverse 1)
  full_frame : AlignedPaddedState W (T++[10]) 0 1 1
    (7+exitCarry W.reverse 1) 4 (exitCarry W.reverse 1)
  full_map : paddedScan (aligned W 0 1) 1 1
    (6+exitCarry W.reverse 1+exitCarry (aligned W 0 1).reverse 1) 4=T++[10]
  source_reverse : exitCarry W.reverse 1=1
  target_reverse : exitCarry T.reverse 1=0
  q_one : q=1
  t_one : t=1
  r_one : r=1
  own26_image_bit : u≤1
  x_nine : x=9
  word27 : W=9::A
  source_tail_canonical : W.tail=A
  tail27_bounded : bounded A
  tail27_image_bounded : bounded (aligned A 0 1)
  tail27_nonempty : A≠[]
  tail27_state : Terminal16State (A++[16,16]) 4
  tail27_reverse : exitCarry A.reverse 1=1
  image27_word : aligned W 0 1=9::aligned A 0 1
  image27_reverse :
    exitCarry (aligned W 0 1).reverse 1=exitCarry (aligned A 0 1).reverse 1
  own28_image_bit : exitCarry (aligned A 0 1).reverse 1≤1
  target_nonempty : T≠[]
  word29 : T=(7+exitCarry (aligned A 0 1).reverse 1)::T.tail
  target_state : Terminal16State (T++[10,13]) 8
  tail29_bounded : bounded T.tail
  tail29_nonempty : T.tail≠[]
  tail29_length : T.tail.length=A.length
  residual_map : paddedScan (aligned A 0 1) 1 1
    ((9+exitCarry (aligned A 0 1).reverse 1)%10) 4=T.tail++[10]
  target_heads : T.headD 0=7 ∨ T.headD 0=8
  seven_branch : T.headD 0=7 →
    exitCarry (aligned A 0 1).reverse 1=0 ∧
    exitCarry T.tail.reverse 1=1 ∧
    paddedScan (aligned A 0 1) 1 1 9 4=T.tail++[10]
  eight_branch : T.headD 0=8 →
    exitCarry (aligned A 0 1).reverse 1=1 ∧
    Terminal16State (T.tail++[10,13]) 0 ∧
    PhaseTwentyEightEightTailData A T.tail

theorem phase28_source_one_target_zero_complete_cut
    (W A T : List Nat) (q t r u x : Nat)
    (hq : q≤1) (ht : t≤1) (hr : r≤1) (hu : u≤1)
    (hX : x=(6+4*q+2*t+r+1)%10+(4+(6+4*q+2*t+r+u)/10))
    (hWord : W=x::A)
    (hState : Terminal16State (W++[16,16]) 5)
    (hT : bounded T)
    (hTState : Terminal16State (T++[10,13]) (7+exitCarry W.reverse 1))
    (hFrame : AlignedPaddedState W (T++[10]) 0 1 1
      (7+exitCarry W.reverse 1) 4 (exitCarry W.reverse 1))
    (hMap : paddedScan (aligned W 0 1) 1 1
      (6+exitCarry W.reverse 1+exitCarry (aligned W 0 1).reverse 1) 4=T++[10])
    (hS : exitCarry W.reverse 1=1)
    (hV : exitCarry T.reverse 1=0) :
    PhaseTwentyEightOneZeroData W A T q t r u x := by
  have hRelation := phase28_terminal_five_phase26_carry_relation
    W A T q t r u x hq ht hr hu hX hWord hState hT hFrame hMap
  have hQOne : q=1 := by
    rcases hRelation with ⟨hQZero,hSame⟩|⟨hQOne,hOpposite⟩
    · have hBad : (0 : Nat)=1 := by simpa only [hV,hS] using hSame
      exact False.elim ((by decide : (0 : Nat)≠1) hBad)
    · exact hQOne
  have hA : bounded A := fun y hy => hFrame.source_bounded y
    (by rw [hWord]; exact List.mem_cons_of_mem x hy)
  let a := exitCarry A.reverse 1
  have ha : a≤1 := exit_bound A.reverse 1 (by decide)
    (fun y hy => hA y (List.mem_reverse.mp hy))
  have hSourceQuotient : (x+a)/10=1 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,a] using hS
  have hXOne : x=(6+4*1+2*t+r+1)%10+(4+(6+4*1+2*t+r+u)/10) := by
    simpa only [hQOne] using hX
  obtain ⟨hTOne,hROne,hXNine,hAOne⟩ :=
    selected_source_flags t r u a x ht hr hu ha hXOne hSourceQuotient
  have hAReverse : exitCarry A.reverse 1=1 := hAOne
  have hWWord : W=9::A := hWord.trans (congrArg (fun n : Nat => n::A) hXNine)
  have hACanonical : W.tail=A := congrArg List.tail hWord
  have hWState : Terminal16State (9::(A++[16,16])) 5 := by
    simpa only [hWWord,List.cons_append] using hState
  have hAState : Terminal16State (A++[16,16]) 4 :=
    terminal16_normal_step (A++[16,16]) 5 9 hWState (by decide) (by decide)
  have hANe : A≠[] := by
    intro hNil
    have hh := (terminal16_head_bounds (A++[16,16]) 4 hAState).2
    have hBad : (16 : Nat)≤14 := by
      simpa only [hNil,List.nil_append,List.cons_append,List.headD_cons] using hh
    exact (by decide : ¬((16 : Nat)≤14)) hBad
  let G := aligned A 0 1
  have hImageWord : aligned W 0 1=9::G := by
    simp only [hWWord,aligned_cons,hAReverse,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,G]
  have hG : bounded G := fun y hy => hFrame.image_bounded y
    (by rw [hImageWord]; exact List.mem_cons_of_mem 9 hy)
  let b := exitCarry G.reverse 1
  have hb : b≤1 := exit_bound G.reverse 1 (by decide)
    (fun y hy => hG y (List.mem_reverse.mp hy))
  have hDecimal := bit_decimal b hb
  have hWholeReverse : exitCarry (aligned W 0 1).reverse 1=b := by
    simpa only [hImageWord,List.reverse_cons,exit_append,exitCarry,b]
      using hDecimal.1
  have hFull : (7+b)::paddedScan G 1 1 ((9+b)%10) 4=T++[10] := by
    have hh := hMap
    rw [hS,hWholeReverse,hImageWord,padded_scan_cons] at hh
    simpa only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add,b] using hh
  have hTNe : T≠[] := by
    intro hNil
    have hh := congrArg (fun L : List Nat => L.headD 0) hFull
    have hBad : 7+b=10 := by
      simpa only [hNil,List.nil_append,List.headD_cons] using hh
    exact hDecimal.2.2.1 hBad
  obtain ⟨y,D,hTWord⟩ := List.exists_cons_of_ne_nil hTNe
  have hCons : (7+b)::paddedScan G 1 1 ((9+b)%10) 4=y::(D++[10]) := by
    simpa only [hTWord,List.cons_append] using hFull
  have hHead : 7+b=y := (List.cons.inj hCons).1
  have hDTail : T.tail=D := congrArg List.tail hTWord
  have hTCanonical : T=(7+b)::T.tail := by
    simp only [hTWord,List.tail_cons,hHead]
  have hTHead : T.headD 0=7+b := by
    simpa only [List.headD_cons] using
      congrArg (fun L : List Nat => L.headD 0) hTCanonical
  have hTailMap : paddedScan G 1 1 ((9+b)%10) 4=T.tail++[10] :=
    (List.cons.inj hCons).2.trans
      (congrArg (fun L : List Nat => L++[10]) hDTail.symm)
  have hD : bounded D := fun z hz => hT z
    (by rw [hTWord]; exact List.mem_cons_of_mem y hz)
  have hTailBound : bounded T.tail :=
    Eq.mp (congrArg (fun L : List Nat => bounded L) hDTail.symm) hD
  have hLength : T.tail.length=A.length := by
    have hh := congrArg List.length hTailMap
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    exact (Nat.add_right_cancel hh).symm
  have hTailNe : T.tail≠[] := by
    intro hNil
    have hZero : A.length=0 := by
      simpa only [hNil,List.length_nil] using hLength.symm
    exact hANe (List.length_eq_zero.mp hZero)
  have hTStateEight : Terminal16State (T++[10,13]) 8 := by
    simpa only [hS,Nat.reduceAdd] using hTState
  have hHeadCases : T.headD 0=7 ∨ T.headD 0=8 := by
    rcases hDecimal.2.2.2 with hb0|hb1
    · exact Or.inl (hTHead.trans (by simp only [hb0,Nat.add_zero]))
    · exact Or.inr (hTHead.trans (by simp only [hb1,Nat.reduceAdd]))
  have hSeven : T.headD 0=7 →
      b=0 ∧ exitCarry T.tail.reverse 1=1 ∧
      paddedScan G 1 1 9 4=T.tail++[10] := by
    intro hSevenHead
    have hb0 : b=0 := Nat.add_left_cancel (hTHead.symm.trans hSevenHead)
    have hTSeven : T=7::T.tail := by
      simpa only [hb0,Nat.add_zero] using hTCanonical
    have hTailSeven : paddedScan G 1 1 9 4=T.tail++[10] := by
      simpa only [hb0,Nat.reduceAdd,Nat.reduceMod] using hTailMap
    let c := exitCarry T.tail.reverse 1
    have hc : c≤1 := exit_bound T.tail.reverse 1 (by decide)
      (fun z hz => hTailBound z (List.mem_reverse.mp hz))
    have hcOne : c=1 := by
      by_cases hc0 : c=0
      · have hDeficit : Terminal16State ((8-1)::(T.tail++[10,13])) 8 := by
          have hh := Eq.mp (congrArg
            (fun L : List Nat => Terminal16State (L++[10,13]) 8) hTSeven) hTStateEight
          simpa only [List.cons_append] using hh
        have hBorder : exitCarry (T.tail++[10,13]).reverse 1=0 :=
          (terminal_ten_thirteen_reverse_one T.tail).trans hc0
        exact False.elim (terminal16_deficit_reverse_zero_impossible
          (T.tail++[10,13]) 8 (by decide) hDeficit hBorder)
      · rcases (bit_decimal c hc).2.2.2 with hZero|hOne
        · exact False.elim (hc0 hZero)
        · exact hOne
    exact ⟨hb0,hcOne,hTailSeven⟩
  have hEight : T.headD 0=8 →
      b=1 ∧ Terminal16State (T.tail++[10,13]) 0 ∧
      PhaseTwentyEightEightTailData A T.tail := by
    intro hEightHead
    have hb1 : b=1 := Nat.add_left_cancel (hTHead.symm.trans hEightHead)
    have hTEight : T=8::T.tail := by
      simpa only [hb1,Nat.reduceAdd] using hTCanonical
    have hTailZero : paddedScan G 1 1 0 4=T.tail++[10] := by
      simpa only [hb1,Nat.reduceAdd,Nat.reduceMod] using hTailMap
    have hState8 : Terminal16State (8::(T.tail++[10,13])) 8 := by
      have hh := Eq.mp (congrArg
        (fun L : List Nat => Terminal16State (L++[10,13]) 8) hTEight) hTStateEight
      simpa only [List.cons_append] using hh
    have hTailState : Terminal16State (T.tail++[10,13]) 0 :=
      terminal16_normal_step (T.tail++[10,13]) 8 8 hState8 (by decide) (by decide)
    have hCut := state_four_image_one_complete_cut A T.tail hA hTailBound hG
      hAState hANe hAReverse hb1 hTailZero
    exact ⟨hb1,hTailState,hCut⟩
  exact
    { original_word := hWord
      original_head_formula := hX
      source_state := hState
      target_bounded := hT
      original_target_state := hTState
      full_frame := hFrame
      full_map := hMap
      source_reverse := hS
      target_reverse := hV
      q_one := hQOne
      t_one := hTOne
      r_one := hROne
      own26_image_bit := hu
      x_nine := hXNine
      word27 := hWWord
      source_tail_canonical := hACanonical
      tail27_bounded := hA
      tail27_image_bounded := hG
      tail27_nonempty := hANe
      tail27_state := hAState
      tail27_reverse := hAReverse
      image27_word := hImageWord
      image27_reverse := hWholeReverse
      own28_image_bit := hb
      target_nonempty := hTNe
      word29 := hTCanonical
      target_state := hTStateEight
      tail29_bounded := hTailBound
      tail29_nonempty := hTailNe
      tail29_length := hLength
      residual_map := hTailMap
      target_heads := hHeadCases
      seven_branch := hSeven
      eight_branch := hEight }

end B581U9PhaseTwentyEightOneZeroCut
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581U9PhaseTwentyEightOneZeroCut.phase28_source_one_target_zero_complete_cut
