import P196.UniformCapLeftTailDynamics.RootEightTerminalSmallPositiveImageHead

/-! A complete opening map at terminal2/base2 cannot emit3 followed
by1 or6. Reuse the shared positive-image terminal-small head theorem.
The resulting terminal4 cut retains its literal deficit3 boundary.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSmallPositiveImageHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningFourteenTenThree

theorem opening_two_zero_three_positive_next_impossible
    (X R : List Nat) (e : Nat) (he : e=1 ∨ e=6)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 2)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        3::e::R) : False := by
  cases X with
  | nil => simp only [List.reverse_nil,exitCarry] at hReverse
  | cons x T =>
    have hT : bounded T := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry T.reverse 1
    have hs : s≤1 := exit_bound T.reverse 1 (by decide)
      (fun a ha => hT a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    have hLower : 2≤x+1 := by
      have hh := (terminal16_head_bounds ((x::T)++[10,13]) 2 hTerminal).1
      simpa only [List.cons_append,List.headD_cons] using hh
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned T (x/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::T) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hg : g≤18 := hImage g (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : (g+1)%10+(2+(g+u)/10)=3 := by
      have hh := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.headD_cons,
        List.reverse_cons,exit_append,exitCarry,u] using hh
    have hAlignedCases : g=0 ∨ (g=9 ∧ u=1) := by omega
    have hNine : g=9 ∧ u=1 := by
      rcases hAlignedCases with hZero | hNine
      · dsimp [g] at hZero
        omega
      · exact hNine
    have hxFour : x=4 := by
      have hh := hNine.1
      dsimp [g] at hh
      omega
    have hsOne : s=1 := by
      have hh := hNine.1
      dsimp [g] at hh
      omega
    have hLow : x/10=0 := by omega
    have hTImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) := by
      simpa only [G,hLow] using hG
    have hTr : exitCarry T.reverse 1=1 := hsOne
    have hImageOne : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0=1 := by
      simpa only [u,G,hLow] using hNine.2
    have hFour : Terminal16State (4::(T++[10,13])) 2 := by
      simpa only [hxFour,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[10,13]) 2 :=
      terminal16_normal_step (T++[10,13]) 2 4 hFour (by decide) (by decide)
    have hCut : paddedScan G ((g+1)/10) 0 ((g+u)%10) 2=e::R := by
      have hh := congrArg List.tail hMap
      simpa only [hAlign,padded_scan_cons,u,List.tail_cons] using hh
    have hTail : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0 0 2=e::R := by
      simpa only [G,hLow,hNine.1,hNine.2,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hCut
    have hTne : T≠[] := by
      intro hNil
      subst T
      change (0:Nat)=1 at hImageOne
      cases hImageOne
    have hZero : e=0 := terminal_small_low_zero_positive_image_head
      T [10,13] R 2 0 2 e hTne (by decide) (by decide) hT hTImage hTr
        hImageOne hTTerminal hTail
    rcases he with he | he <;> omega

theorem opening_four_zero_fourteen_ten_three_next
    (X R : List Nat) (e : Nat) (he : e=1 ∨ e=6)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 4)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 0 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        14::10::3::e::R) :
    ∃ T, X=3::T ∧ bounded T ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) ∧
      exitCarry T.reverse 1=1 ∧ Terminal16State (3::(T++[10,13])) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 0 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=
          10::3::e::R := by
  have hStart : AlignedPaddedState X (14::10::3::e::R) 0 1 0 7 2 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,T,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (10::3::e::R) 0 1 0 7 2 0 7 hStart
      (by intro hf; cases hf) (by decide) (by decide)
  have hCases : (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by omega
  rcases hCases with ⟨hxThree,hsOne⟩ | ⟨hxEight,hsZero⟩
  · have hTState : AlignedPaddedState T (10::3::e::R) 0 1 0 7 2 1 := by
      simpa only [hsOne] using hAfter
    have hWord : X=3::T := by rw [hShape,hxThree]
    have hTr : exitCarry T.reverse 1=1 := hTState.source_reverse
    have hMarked : Terminal16State (3::(T++[10,13])) 4 := by
      simpa only [hWord,List.cons_append] using hTerminal
    let G := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
    have hG : bounded G := hTState.image_bounded
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X 0 1=7::G := by
      simp only [hWord,aligned_cons,hTr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull : 14::paddedScan G 0 0 (7+exitCarry G.reverse 0) 2=
        14::10::3::e::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨T,hWord,hTState.source_bounded,hG,hTr,hMarked,(List.cons.inj hFull).2⟩
  · have hEight : Terminal16State (8::(T++[10,13])) 4 := by
      simpa only [hShape,hxEight,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[10,13]) 4 :=
      terminal16_normal_step (T++[10,13]) 4 8 hEight (by decide) (by decide)
    have hTState : AlignedPaddedState T (10::3::e::R) 0 1 0 7 2 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨t,U,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (3::e::R) 0 1 0 7 2 0 3 hTState
        (by intro hf; cases hf) (by decide) (by decide)
    have hLower : 4≤t+1 := by
      have hh := (terminal16_head_bounds (T++[10,13]) 4 hTTerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hh
    have htSix : t=6 := by omega
    have hvZero : v=0 := by omega
    have hSix : Terminal16State (6::(U++[10,13])) 4 := by
      simpa only [hShape2,htSix,List.cons_append] using hTTerminal
    have hUTerminal : Terminal16State (U++[10,13]) 2 :=
      terminal16_normal_step (U++[10,13]) 4 6 hSix (by decide) (by decide)
    have hUState : AlignedPaddedState U (3::e::R) 0 1 0 3 2 0 := by
      simpa only [hvZero] using hAfter2
    have hUr : exitCarry U.reverse 1=0 := hUState.source_reverse
    have hWord : X=8::6::U := by rw [hShape,hxEight,hShape2,htSix]
    let G := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
    have hG : bounded G := hUState.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 0 1=16::12::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hUr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull : 14::10::paddedScan G 1 0 (2+exitCarry G.reverse 0) 2=
        14::10::3::e::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact False.elim (opening_two_zero_three_positive_next_impossible U R e he
      hUState.source_bounded hG hUr hUTerminal
        (List.cons.inj (List.cons.inj hFull).2).2)

#print axioms opening_two_zero_three_positive_next_impossible
#print axioms opening_four_zero_fourteen_ten_three_next
end B537OpeningFourteenTenThree
end UniformCapLeftTailDynamics
