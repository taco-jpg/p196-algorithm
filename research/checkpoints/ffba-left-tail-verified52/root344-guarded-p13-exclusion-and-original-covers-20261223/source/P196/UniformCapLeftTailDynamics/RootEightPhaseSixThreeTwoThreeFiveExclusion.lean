import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! The phase6 continuation after actual Q5 prefix3,2,3,5 is impossible
against Q7's following8,8,1,c with c>=2. Both the Q5 terminal[10,13]
and the complete target's trailing4 are retained, including empty tails.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixThreeTwoThreeFiveExclusion

theorem phase6_terminal_zero_low_one_positive_impossible
    (X R : List Nat) (c : Nat) (hc : 2≤c)
    (hX : bounded X) (hImage : bounded (aligned X 1 1))
    (hState : Terminal16State (X++[10,13]) 0)
    (hSource : exitCarry X.reverse 1=1)
    (hExact : paddedScan (aligned X 1 1) 0 0
      (exitCarry (aligned X 1 1).reverse 0) 2=c::(R++[4])) :
    False := by
  cases X with
  | nil =>
    have hh := congrArg List.length hExact
    simp only [padded_scan_length,aligned_length,List.length_nil,
      List.length_cons,List.length_append] at hh
    omega
  | cons x D =>
    have hD : bounded D := fun z hz => hX z (List.mem_cons_of_mem x hz)
    let s := exitCarry D.reverse 1
    have hs : s≤1 := exit_bound D.reverse 1 (by decide)
      (fun z hz => hD z (List.mem_reverse.mp hz))
    have hSourceCell : (x+s)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hSource
    have hx : x≤10 := by
      have hh := (terminal16_head_bounds ((x::D)++[10,13]) 0 hState).2
      simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    let g := (x+1)%10+(x+s)%10
    let G := aligned D ((x+1)/10) 1
    have hForm : aligned (x::D) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hG : bounded G := fun z hz => hImage z
      (by rw [hForm]; exact List.mem_cons_of_mem g hz)
    let v := exitCarry G.reverse 0
    have hv : v≤1 := exit_bound G.reverse 0 (by decide)
      (fun z hz => hG z (List.mem_reverse.mp hz))
    have hHead : g%10+(g+v)/10=c := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hExact
      simpa only [hForm,padded_scan_cons,List.reverse_cons,exit_append,
        exitCarry,List.headD_cons,Nat.add_zero,v] using hh
    have hg : g=(x+1)%10+(x+s)%10 := rfl
    have hxTen : x=10 := by omega
    have hsOne : s=1 := by omega
    have hTail : bounded (D++[10,13]) := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hD z hz
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl | rfl <;> decide
    have hExcess : Terminal16State ((0+10)::(D++[10,13])) 0 := by
      simpa only [hxTen,List.cons_append,Nat.reduceAdd] using hState
    have hTailReverse : exitCarry (D++[10,13]).reverse 1=1 :=
      (terminal_ten_thirteen_reverse_one D).trans hsOne
    exact terminal16_excess_reverse_impossible (D++[10,13]) 0
      hExcess hTail hTailReverse

theorem phase6_terminal_two_eight_eight_one_large_impossible
    (X R : List Nat) (c : Nat) (hc : 2≤c)
    (hState : Terminal16State (X++[10,13]) 2)
    (hMap : AlignedPaddedState X (8::8::1::c::(R++[4])) 0 1 0 1 2 0) :
    False := by
  obtain ⟨x,E,s,k,hXword,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step X (8::1::c::(R++[4])) 0 1 0 1 2 0 7
      hMap (by intro hn; cases hn) (by decide) (by decide)
  have hCases : (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by omega
  rcases hCases with ⟨hxThree,hsOne⟩ | ⟨hxEight,hsZero⟩
  · have hEState : Terminal16State (E++[10,13]) 1 :=
      terminal16_normal_step (E++[10,13]) 2 3
        (by simpa only [hXword,hxThree,List.cons_append] using hState)
        (by decide) (by decide)
    have hEMap : AlignedPaddedState E (8::1::c::(R++[4])) 0 1 0 7 2 1 := by
      simpa only [hsOne] using hNext
    obtain ⟨e,G,s2,k2,hEword,he,hs2,hk2,hCell2,hNextG⟩ :=
      aligned_padded_normal_step E (1::c::(R++[4])) 0 1 0 7 2 1 1
        hEMap (by intro hn; cases hn) (by decide) (by decide)
    have heUpper : e≤11 := by
      have hh := (terminal16_head_bounds (E++[10,13]) 1 hEState).2
      simpa only [hEword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
    have heTen : e=10 := by omega
    have hs2One : s2=1 := by omega
    have hGState : Terminal16State (G++[10,13]) 9 :=
      terminal16_normal_step (G++[10,13]) 1 10
        (by simpa only [hEword,heTen,List.cons_append] using hEState)
        (by decide) (by decide)
    have hGMap : AlignedPaddedState G (1::c::(R++[4])) 1 1 0 1 2 1 := by
      simpa only [hs2One] using hNextG
    have hEImage : aligned E 0 1=1::aligned G 1 1 := by
      simp only [hEword,heTen,aligned_cons,hGMap.source_reverse,
        Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hGImageBit : exitCarry (aligned G 1 1).reverse 0≤1 :=
      exit_bound _ 0 (by decide)
        (fun z hz => hGMap.image_bounded z (List.mem_reverse.mp hz))
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hEMap.scan
    have hDiv : (1+i)/10=0 := by omega
    have hMod : (1+exitCarry (aligned G 1 1).reverse 0)%10=
        1+exitCarry (aligned G 1 1).reverse 0 := by omega
    have hGExact : paddedScan (aligned G 1 1) 0 0
        (1+exitCarry (aligned G 1 1).reverse 0) 2=1::c::(R++[4]) := by
      have hh := congrArg List.tail hScan
      simpa only [hEImage,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
    cases G with
    | nil =>
      have hh := congrArg List.length hGExact
      simp only [padded_scan_length,aligned_length,List.length_nil,
        List.length_cons,List.length_append] at hh
      omega
    | cons g H =>
      have hgBound : g≤18 := hGMap.source_bounded g List.mem_cons_self
      have hH : bounded H := fun z hz =>
        hGMap.source_bounded z (List.mem_cons_of_mem g hz)
      let r := exitCarry H.reverse 1
      have hr : r≤1 := exit_bound H.reverse 1 (by decide)
        (fun z hz => hH z (List.mem_reverse.mp hz))
      have hSourceCell : (g+r)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,r]
          using hGMap.source_reverse
      let a := (g+1)%10+(g+r)%10
      let A := aligned H ((g+1)/10) 1
      have hImage : aligned (g::H) 1 1=a::A := by
        simp only [aligned_cons,a,A,r]
      have hA : bounded A := fun z hz => hGMap.image_bounded z
        (by rw [hImage]; exact List.mem_cons_of_mem a hz)
      let v := exitCarry A.reverse 0
      have hv : v≤1 := exit_bound A.reverse 0 (by decide)
        (fun z hz => hA z (List.mem_reverse.mp hz))
      have hHead : a%10+(1+(a+v)/10)=1 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hGExact
        simpa only [hImage,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,List.headD_cons,Nat.add_zero,v] using hh
      have haZero : a=0 := by omega
      have ha : a=(g+1)%10+(g+r)%10 := rfl
      have hgNine : g=9 := by omega
      have hrOne : r=1 := by omega
      have hHState : Terminal16State (H++[10,13]) 0 :=
        terminal16_normal_step (H++[10,13]) 9 9
          (by simpa only [hgNine,List.cons_append] using hGState)
          (by decide) (by decide)
      have hAWord : A=aligned H 1 1 := by
        simp only [A,hgNine,Nat.reduceAdd,Nat.reduceDiv]
      have hHImage : bounded (aligned H 1 1) := by
        simpa only [hAWord] using hA
      have hPad : (0+exitCarry A.reverse 0)%10=exitCarry A.reverse 0 := by
        change (0+v)%10=v
        omega
      have hHExactA : paddedScan A 0 0
          (exitCarry A.reverse 0) 2=c::(R++[4]) := by
        have hh := congrArg List.tail hGExact
        simpa only [hImage,padded_scan_cons,haZero,List.tail_cons,
          hPad,Nat.reduceAdd,Nat.reduceDiv] using hh
      have hHExact : paddedScan (aligned H 1 1) 0 0
          (exitCarry (aligned H 1 1).reverse 0) 2=c::(R++[4]) := by
        simpa only [hAWord] using hHExactA
      exact phase6_terminal_zero_low_one_positive_impossible H R c hc
        hH hHImage hHState hrOne hHExact
  · have hEState : Terminal16State (E++[10,13]) 6 :=
      terminal16_normal_step (E++[10,13]) 2 8
        (by simpa only [hXword,hxEight,List.cons_append] using hState)
        (by decide) (by decide)
    have hEMap : AlignedPaddedState E (8::1::c::(R++[4])) 0 1 0 7 2 0 := by
      simpa only [hsZero] using hNext
    obtain ⟨e,G,s2,k2,hEword,he,hs2,hk2,hCell2,hNextG⟩ :=
      aligned_padded_normal_step E (1::c::(R++[4])) 0 1 0 7 2 0 1
        hEMap (by intro hn; cases hn) (by decide) (by decide)
    have heLower : 6≤e+1 := by
      have hh := (terminal16_head_bounds (E++[10,13]) 6 hEState).1
      simpa only [hEword,List.cons_append,List.headD_cons] using hh
    have heFive : e=5 := by omega
    have hs2Zero : s2=0 := by omega
    have hGReverse : exitCarry G.reverse 1=0 := by
      simpa only [hs2Zero] using hNextG.source_reverse
    have hDeficit : Terminal16State ((6-1)::(G++[10,13])) 6 := by
      simpa only [hEword,heFive,List.cons_append,Nat.reduceSub] using hEState
    have hTailReverse : exitCarry (G++[10,13]).reverse 1=0 :=
      (terminal_ten_thirteen_reverse_one G).trans hGReverse
    exact terminal16_deficit_reverse_zero_impossible (G++[10,13]) 6
      (by decide) hDeficit hTailReverse

end PhaseSixThreeTwoThreeFiveExclusion
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseSixThreeTwoThreeFiveExclusion.phase6_terminal_zero_low_one_positive_impossible
#print axioms UniformCapLeftTailDynamics.PhaseSixThreeTwoThreeFiveExclusion.phase6_terminal_two_eight_eight_one_large_impossible
