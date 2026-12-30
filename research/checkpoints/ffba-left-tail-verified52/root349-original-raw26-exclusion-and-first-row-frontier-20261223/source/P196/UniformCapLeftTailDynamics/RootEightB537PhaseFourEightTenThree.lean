import P196.UniformCapLeftTailDynamics.RootEightTerminalSmallPositiveImageHead

/-! The same complete phase4 map at target[8,10] forces source[8,6].
If the next target is3 and a further target remains, the following
coefficient is0. The literal
source deficit0/state1 is excluded with its actual reverse-zero port.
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
namespace B537PhaseFourEightTenThree

def EightTenResidual (X R : List Nat) : Prop :=
  ∃ D, X=8::6::D ∧ bounded D ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) ∧
    exitCarry D.reverse 1=0 ∧ Terminal16State D 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned D 0 1) 1 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned D 0 1).reverse 1) 4=R

theorem phase4_eight_ten_two
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State X 3)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
      8::10::R) : EightTenResidual X R := by
  have hStart : AlignedPaddedState X (8::10::R) 0 1 1 1 4 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (10::R) 0 1 1 1 4 0 7
      hStart (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by omega
  rcases hCases with ⟨hx3,hsOne⟩ | ⟨hx8,hsZero⟩
  · have hThree : Terminal16State (3::A) 3 := by
      simpa only [hShape,hx3] using hTerminal
    have hATerminal : Terminal16State A 0 :=
      terminal16_normal_step A 3 3 hThree (by decide) (by decide)
    have hAState : AlignedPaddedState A (10::R) 0 1 1 7 4 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,D,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A R 0 1 1 7 4 1 3
        hAState hR (by decide) (by decide)
    have hUpper : a≤10 := by
      have hBound := (terminal16_head_bounds A 0 hATerminal).2
      simpa only [hShape2,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    omega
  · have hEight : Terminal16State (8::A) 3 := by
      simpa only [hShape,hx8] using hTerminal
    have hATerminal : Terminal16State A 5 :=
      terminal16_normal_step A 3 8 hEight (by decide) (by decide)
    have hAState : AlignedPaddedState A (10::R) 0 1 1 7 4 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,D,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A R 0 1 1 7 4 0 3
        hAState hR (by decide) (by decide)
    have hLower : 5≤a+1 := by
      have hBound := (terminal16_head_bounds A 5 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    have ha6 : a=6 := by omega
    have htZero : t=0 := by omega
    have hDr : exitCarry D.reverse 1=0 := by
      simpa only [htZero] using hAfter2.source_reverse
    have hSix : Terminal16State (6::D) 5 := by
      simpa only [hShape2,ha6] using hATerminal
    have hDTerminal : Terminal16State D 1 :=
      terminal16_normal_step D 5 6 hSix (by decide) (by decide)
    let G := N152CarrySeparation.NeutralRunInverse.aligned D 0 1
    have hG : bounded G := hAfter2.image_bounded
    have hWord : X=8::6::D := by rw [hShape,hx8,hShape2,ha6]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 0 1=16::12::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hDr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    have hFull :
        8::10::paddedScan G 1 1 (2+exitCarry G.reverse 1) 4=8::10::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨D,hWord,hAfter2.source_bounded,hG,hDr,hDTerminal,
      (List.cons.inj (List.cons.inj hFull).2).2⟩

theorem phase4_eight_ten_three_next_zero
    (X R : List Nat) (y : Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State X 3)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
      8::10::3::y::R) : y=0 := by
  obtain ⟨D,hWord,hD,hDImage,hDr,hDTerminal,hCut⟩ :=
    phase4_eight_ten_two X (3::y::R) (by intro he; cases he)
      hX hImage hReverse hTerminal hMap
  cases D with
  | nil =>
    simp only [List.reverse_nil,exitCarry] at hDr
  | cons d L =>
    have hL : bounded L := fun a ha => hD a (List.mem_cons_of_mem d ha)
    let s := exitCarry L.reverse 1
    have hs : s≤1 := exit_bound L.reverse 1 (by decide)
      (fun a ha => hL a (List.mem_reverse.mp ha))
    have hSource : (d+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hDr
    let g := d%10+(d+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned L (d/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (d::L) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hg : g≤18 := hDImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hDImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : (g+1)%10+(2+(g+u)/10)=3 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hCut
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,u] using hEq
    have hCases : g=0 ∨ (g=9 ∧ u=1) := by omega
    rcases hCases with hgZero | ⟨hgNine,huOne⟩
    · have hdZero : d=0 := by dsimp [g] at hgZero; omega
      have hsZero : s=0 := by dsimp [g] at hgZero; omega
      have hLr : exitCarry L.reverse 1=0 := hsZero
      have hDeficit : Terminal16State (0::L) 1 := by
        simpa only [hdZero] using hDTerminal
      exact False.elim
        (terminal16_deficit_reverse_zero_impossible L 1 (by decide) hDeficit hLr)
    · have hd4 : d=4 := by dsimp [g] at hgNine; omega
      have hsOne : s=1 := by dsimp [g] at hgNine; omega
      have hLr : exitCarry L.reverse 1=1 := hsOne
      have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned L 0 1 := by
        dsimp [G]
        rw [hd4]
        rfl
      have hLImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) := by
        simpa only [hGWord] using hG
      have hLImageReverse : exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 1=1 := by
        simpa only [u,hGWord] using huOne
      have hFour : Terminal16State (4::L) 1 := by
        simpa only [hd4] using hDTerminal
      have hLTerminal : Terminal16State L 3 :=
        terminal16_normal_step L 1 4 hFour (by decide) (by decide)
      have hPeel :
          ((g+1)%10+(2+exitCarry (g::G).reverse 1))::
            paddedScan G ((g+1)/10) 1 ((g+u)%10) 4=3::y::R := by
        simpa only [hAlign,padded_scan_cons,u] using hCut
      have hMapL : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 1 0 4=y::R := by
        simpa only [hgNine,huOne,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hGWord]
          using (List.cons.inj hPeel).2
      have hLne : L≠[] := by
        intro hLnil
        have hLength := congrArg List.length hMapL
        rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length]
          at hLength
        simp only [hLnil,List.length_nil,List.length_cons] at hLength
        have hRLength : R.length=0 := by omega
        exact hR (List.length_eq_zero.mp hRLength)
      have hPadded : Terminal16State (L++[]) 3 := by
        simpa only [List.append_nil] using hLTerminal
      exact terminal_small_low_zero_positive_image_head
        L [] R 3 1 4 y hLne (by decide) (by decide)
        hL hLImage hLr hLImageReverse hPadded hMapL

#print axioms phase4_eight_ten_two
#print axioms phase4_eight_ten_three_next_zero
end B537PhaseFourEightTenThree
end UniformCapLeftTailDynamics
