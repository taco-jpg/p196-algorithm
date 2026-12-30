import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! A SAME phase8 state3 source feeding pairs9,13 or14,7 must
start8. The corresponding phase6 state2 source cannot emit8.
Literal [10] and [10,13] terminal borders remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537SecondThreePhaseSixEight

theorem phase8_three_nine_thirteen_impossible
    (X R : List Nat) (hX : bounded X)
    (hImage : bounded (aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 3)
    (hMap : paddedScan (aligned X 0 0) 0 0
      (6+exitCarry (aligned X 0 0).reverse 0) 8=9::13::R) : False := by
  have hFrame : AlignedPaddedState X (9::13::R) 0 0 0 6 8 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,6+exitCarry (aligned X 0 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (13::R) 0 0 0 6 8 0 3
      hFrame (by simp) (by decide) (by decide)
  have hLower : 3≤x+1 := by
    have hh := (terminal16_head_bounds (X++[10]) 3 hTerminal).1
    simpa only [hWord,List.cons_append,List.headD_cons] using hh
  have hx6 : x=6 := by omega
  have hs0 : s=0 := by omega
  have hX6 : X=6::A := by simpa only [hx6] using hWord
  have hAr : exitCarry A.reverse 0=0 := by
    simpa only [hs0] using hAfter.source_reverse
  let G := aligned A 0 0
  have hG : bounded G := hAfter.image_bounded
  let v := exitCarry G.reverse 0
  have hv : v≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  have hAlign : aligned X 0 0=12::G := by
    simp only [hX6,aligned_cons,hAr,G,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hWhole : exitCarry (12::G).reverse 0=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    change (12+v)/10=1
    omega
  have hMod : (12+v)%10=2+v := by omega
  have hFull : 9::paddedScan G 1 0 (2+v) 8=9::13::R := by
    have hh := hMap
    rw [hAlign,hWhole] at hh
    simpa only [padded_scan_cons,v,hMod,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hh
  have hCut : paddedScan G 1 0 (2+v) 8=13::R :=
    (List.cons.inj hFull).2
  cases hGWord : G with
  | nil =>
      have hBad : (11 : Nat)=13 := by
        simpa [v,hGWord,paddedScan,digits,exitCarry] using
          congrArg (fun S : List Nat => S.headD 0) hCut
      omega
  | cons g H =>
      have hg : g≤18 := hG g (by rw [hGWord]; exact List.mem_cons_self)
      have hH : bounded H := fun z hz => hG z
        (by rw [hGWord]; exact List.mem_cons_of_mem g hz)
      let w := exitCarry H.reverse 0
      have hw : w≤1 := exit_bound H.reverse 0 (by decide)
        (fun z hz => hH z (List.mem_reverse.mp hz))
      have hCons : paddedScan (g::H) 1 0
          (2+exitCarry (g::H).reverse 0) 8=13::R := by
        simpa only [v,hGWord] using hCut
      have hHead : (g+1)%10+(2+(g+w)/10)=13 := by
        simpa only [padded_scan_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,w] using
          congrArg (fun S : List Nat => S.headD 0) hCons
      omega

theorem phase8_three_fourteen_seven_source_eight
    (X R : List Nat) (hX : bounded X)
    (hImage : bounded (aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hTerminal : Terminal16State (X++[10]) 3)
    (hMap : paddedScan (aligned X 0 0) 0 0
      (6+exitCarry (aligned X 0 0).reverse 0) 8=14::7::R) :
    ∃ A, X=8::A := by
  have hFrame : AlignedPaddedState X (14::7::R) 0 0 0 6 8 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,6+exitCarry (aligned X 0 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (7::R) 0 0 0 6 8 0 8
      hFrame (by simp) (by decide) (by decide)
  have hCases : (x=4 ∧ s=0) ∨ (x=8 ∧ s=1) := by omega
  rcases hCases with ⟨hx4,hs0⟩|⟨hx8,hs1⟩
  · have hX4 : X=4::A := by simpa only [hx4] using hWord
    have hAr : exitCarry A.reverse 0=0 := by
      simpa only [hs0] using hAfter.source_reverse
    let G := aligned A 0 0
    have hG : bounded G := hAfter.image_bounded
    let v := exitCarry G.reverse 0
    have hv : v≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hAlign : aligned X 0 0=8::G := by
      simp only [hX4,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hWhole : exitCarry (8::G).reverse 0=0 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
      change (8+v)/10=0
      omega
    have hMod : (8+v)%10=8+v := by omega
    have hFull : 14::paddedScan G 0 0 (8+v) 8=14::7::R := by
      have hh := hMap
      rw [hAlign,hWhole] at hh
      simpa only [padded_scan_cons,v,hMod,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using hh
    have hCut : paddedScan G 0 0 (8+v) 8=7::R :=
      (List.cons.inj hFull).2
    have hImpossible : False := by
      cases hGWord : G with
      | nil =>
          have hHead : 8+(8+v)=7 := by
            simpa [hGWord,paddedScan,digits,exitCarry] using
              congrArg (fun S : List Nat => S.headD 0) hCut
          omega
      | cons g H =>
          have hHead : g%10+(8+v)=7 := by
            simpa only [hGWord,padded_scan_cons,List.headD_cons,Nat.add_zero]
              using congrArg (fun S : List Nat => S.headD 0) hCut
          omega
    exact False.elim hImpossible
  · exact ⟨A,by simpa only [hx8] using hWord⟩

theorem phase6_terminal_two_eight_impossible
    (L R : List Nat) (hL : bounded L)
    (hImage : bounded (aligned L 0 1))
    (hReverse : exitCarry L.reverse 1=1)
    (hTerminal : Terminal16State (L++[10,13]) 2)
    (hMap : paddedScan (aligned L 0 1) 1 0
      (2+exitCarry (aligned L 0 1).reverse 0) 2=8::R) : False := by
  cases L with
  | nil =>
      have hBad : (5 : Nat)=8 := by
        simpa [paddedScan,aligned,digits,exitCarry] using
          congrArg (fun S : List Nat => S.headD 0) hMap
      omega
  | cons x A =>
      have hA : bounded A := fun z hz => hL z (List.mem_cons_of_mem x hz)
      have hx : x≤12 := by
        have hh := (terminal16_head_bounds ((x::A)++[10,13]) 2 hTerminal).2
        simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      let s := exitCarry A.reverse 1
      have hs : s≤1 := exit_bound A.reverse 1 (by decide)
        (fun z hz => hA z (List.mem_reverse.mp hz))
      have hSource : (x+s)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
      let g := x%10+(x+s)%10
      let G := aligned A (x/10) 1
      have hAlign : aligned (x::A) 0 1=g::G := by
        simp only [aligned_cons,Nat.add_zero,g,G,s]
      have hG : bounded G := fun z hz => hImage z
        (by rw [hAlign]; exact List.mem_cons_of_mem g hz)
      let u := exitCarry G.reverse 0
      have hu : u≤1 := exit_bound G.reverse 0 (by decide)
        (fun z hz => hG z (List.mem_reverse.mp hz))
      have hHead : (g+1)%10+(2+(g+u)/10)=8 := by
        simpa only [hAlign,padded_scan_cons,List.headD_cons,List.reverse_cons,
          exit_append,exitCarry,u] using
          congrArg (fun S : List Nat => S.headD 0) hMap
      have hGValue : g=x%10+(x+s)%10 := rfl
      have hx12 : x=12 := by omega
      have hs1 : s=1 := by omega
      have hPaddedBound : bounded (A++[10,13]) := by
        intro z hz
        rcases List.mem_append.mp hz with hz|hz
        · exact hA z hz
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with rfl|rfl <;> decide
      have hPaddedReverse : exitCarry (A++[10,13]).reverse 1=1 := by
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.cons_append,exit_append,exitCarry,
          Nat.reduceAdd,Nat.reduceDiv,s] using hs1
      have hExcess : Terminal16State ((2+10)::(A++[10,13])) 2 := by
        simpa only [hx12,List.cons_append,Nat.reduceAdd] using hTerminal
      exact terminal16_excess_reverse_impossible
        (A++[10,13]) 2 hExcess hPaddedBound hPaddedReverse

#print axioms phase8_three_nine_thirteen_impossible
#print axioms phase8_three_fourteen_seven_source_eight
#print axioms phase6_terminal_two_eight_impossible
end B537SecondThreePhaseSixEight
end UniformCapLeftTailDynamics
