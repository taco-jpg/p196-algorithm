import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! Exact next12/16 obstructions after the opening target15.
The zero image carry and literal[10,13] boundary remain explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningFifteenNextObstructions

theorem opening_terminal_zero_base_eight_large_next_impossible
    (X R : List Nat) (d : Nat) (hd : d=12 ∨ d=16) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[10,13]) 0)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        d::R) : False := by
  have hStart : AlignedPaddedState X (d::R) 0 1 0 9 2 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0,
        by decide,by omega,hMap⟩ }
  rcases hd with rfl | rfl
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step X R 0 1 0 9 2 1 3 hStart hR
        (by decide) (by decide)
    have hUpper : x≤10 := by
      have hh := (terminal16_head_bounds (X++[10,13]) 0 hTerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons] using hh
    omega
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step X R 0 1 0 9 2 1 7 hStart hR
        (by decide) (by decide)
    have hUpper : x≤10 := by
      have hh := (terminal16_head_bounds (X++[10,13]) 0 hTerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons] using hh
    omega

theorem opening_terminal_five_zero_image_pad_nine_small_impossible
    (X R : List Nat) (d : Nat) (hd : d≤16)
    (hReverse : exitCarry X.reverse 1=0)
    (hImagePort : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0=0)
    (hTerminal : Terminal16State (X++[10,13]) 5)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 0 0 9 2=
      d::R) : False := by
  cases X with
  | nil => simp only [List.reverse_nil,exitCarry] at hReverse
  | cons x A =>
    let s := exitCarry A.reverse 1
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hLower : 5≤x+1 := by
      have hh := (terminal16_head_bounds ((x::A)++[10,13]) 5 hTerminal).1
      simpa only [List.cons_append,List.headD_cons] using hh
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hImageCell : (g+exitCarry G.reverse 0)/10=0 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry] using hImagePort
    have hHead : g%10+9=d := by
      have he := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using he
    dsimp [g] at hImageCell hHead
    omega

theorem opening_terminal_seven_base_eight_next
    (X R : List Nat) (d : Nat) (hd : d=12 ∨ d=16) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 7)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        d::R) :
    d=16 ∧ ∃ A, X=8::A ∧ bounded A ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
      exitCarry A.reverse 1=0 ∧ Terminal16State (A++[10,13]) 1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
        (6+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=R := by
  have hStart : AlignedPaddedState X (d::R) 0 1 0 9 2 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0,
        by decide,by omega,hMap⟩ }
  rcases hd with rfl | rfl
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step X R 0 1 0 9 2 0 3 hStart hR
        (by decide) (by decide)
    have hLower : 7≤x+1 := by
      have hh := (terminal16_head_bounds (X++[10,13]) 7 hTerminal).1
      simpa only [hShape,List.cons_append,List.headD_cons] using hh
    have hx6 : x=6 := by omega
    have hsZero : s=0 := by omega
    have hDeficit : Terminal16State (6::(A++[10,13])) 7 := by
      simpa only [hShape,hx6,List.cons_append] using hTerminal
    have hAr : exitCarry A.reverse 1=0 := by
      simpa only [hsZero] using hAfter.source_reverse
    have hPadReverse : exitCarry (A++[10,13]).reverse 1=0 :=
      (terminal_ten_thirteen_reverse_one A).trans hAr
    exact False.elim (terminal16_deficit_reverse_zero_impossible
      (A++[10,13]) 7 (by decide) hDeficit hPadReverse)
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step X R 0 1 0 9 2 0 7 hStart hR
        (by decide) (by decide)
    have hLower : 7≤x+1 := by
      have hh := (terminal16_head_bounds (X++[10,13]) 7 hTerminal).1
      simpa only [hShape,List.cons_append,List.headD_cons] using hh
    have hx8 : x=8 := by omega
    have hsZero : s=0 := by omega
    have hEight : Terminal16State (8::(A++[10,13])) 7 := by
      simpa only [hShape,hx8,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10,13]) 1 :=
      terminal16_normal_step (A++[10,13]) 7 8 hEight (by decide) (by decide)
    have hAState : AlignedPaddedState A R 0 1 0 7 2 0 := by
      simpa only [hsZero] using hAfter
    have hAr : exitCarry A.reverse 1=0 := hAState.source_reverse
    have hWord : X=8::A := by rw [hShape,hx8]
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
    have hG : bounded G := hAState.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 0 1=16::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun q hq => hG q (List.mem_reverse.mp hq))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        16::paddedScan G 1 0 (6+exitCarry G.reverse 0) 2=16::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨rfl,A,hWord,hAState.source_bounded,hG,hAr,hATerminal,
      (List.cons.inj hFull).2⟩

#print axioms opening_terminal_zero_base_eight_large_next_impossible
#print axioms opening_terminal_five_zero_image_pad_nine_small_impossible
#print axioms opening_terminal_seven_base_eight_next
end B537OpeningFifteenNextObstructions
end UniformCapLeftTailDynamics
