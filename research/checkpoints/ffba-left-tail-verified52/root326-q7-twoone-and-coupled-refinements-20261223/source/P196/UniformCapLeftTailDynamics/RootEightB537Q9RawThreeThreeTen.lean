import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Continue the actual raw3 Q9 nine-cell prefix through target14 and
the original small Q11 residual head. Both complete maps and all ports
remain attached to the same source. SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace B537Q9RawThreeThreeTen

theorem terminal_seven_reverse_zero_low_head_impossible
    (X R : List Nat) (r : Nat) (hr : r≤8)
    (hTerminal : Terminal16State (X++[16,16]) 7)
    (hState : AlignedPaddedState X (r::R) 0 1 1 7 4 0) : False := by
  cases X with
  | nil =>
    obtain ⟨i,p,hi,hBalance,hMap⟩ := hState.scan
    have hBalance' : p+i=8 := by
      simpa [N152CarrySeparation.NeutralRunInverse.aligned,exitCarry] using hBalance
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
    omega
  | cons x A =>
    have hLower : 7≤x+1 := by
      have hBound := (terminal16_head_bounds ((x::A)++[16,16]) 7 hTerminal).1
      simpa only [List.cons_append,List.headD_cons] using hBound
    have hA : bounded A := fun a ha => hState.source_bounded a
      (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hState.source_reverse
    have hLow : (x+0)/10=0 := by omega
    have hLowMod : (x+0)%10=x := by omega
    have hReverseMod : (x+s)%10=x+s := by omega
    let g := 2*x+s
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      rw [aligned_cons]
      change ((x+0)%10+(x+s)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned A ((x+0)/10) 1=g::G
      rw [hLow,hLowMod,hReverseMod]
      congr 1
      dsimp [g]
      omega
    have hg : g≤18 := hState.image_bounded g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hState.image_bounded a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    obtain ⟨i,p,hi,hBalance,hMap⟩ := hState.scan
    have hBalance' : p+i=7+(g+u)/10 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u] using hBalance
    have hHead : (g+i)%10+p=r := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.headD_cons] using hEq
    have hgLower : 12≤g := by dsimp [g]; omega
    omega

def ThreeTenResidual (X R : List Nat) (r : Nat) : Prop :=
  ∃ W s, X=3::10::W ∧ s≤1 ∧ bounded W ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) ∧
    exitCarry W.reverse 1=s ∧ Terminal16State (W++[16,16]) 8 ∧
    r=7+s ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) 0 1
      (s+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 1 1).reverse 1) 4=R

theorem complete_three_ten_rigidity
    (X R : List Nat) (r : Nat) (hr : r≤8)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[16,16]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
      14::r::R) :
    ThreeTenResidual X R r := by
  have hStart : AlignedPaddedState X (14::r::R) 0 1 1 7 4 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s0,k,hShape,_,hs0,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (r::R) 0 1 1 7 4 0 7
      hStart (by intro hz; cases hz) (by decide) (by decide)
  have hCases : (x=3 ∧ s0=1) ∨ (x=8 ∧ s0=0) := by omega
  rcases hCases with ⟨hx3,hsOne⟩ | ⟨hx8,hsZero⟩
  · have hThree : Terminal16State (3::(A++[16,16])) 1 := by
      simpa only [hShape,hx3,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[16,16]) 2 :=
      terminal16_normal_step (A++[16,16]) 1 3 hThree (by decide) (by decide)
    have hAr : exitCarry A.reverse 1=1 := by
      simpa only [hsOne] using hAfter.source_reverse
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
    have hG : bounded G := hAfter.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 0 1=7::G := by
      simp only [hShape,hx3,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hGbit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImagePort : (7+exitCarry G.reverse 1)/10=0 := by omega
    have hPad : (7+exitCarry G.reverse 1)%10=7+exitCarry G.reverse 1 := by omega
    have hScan :
        14::paddedScan G 0 1 (7+exitCarry G.reverse 1) 4=14::r::R := by
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hImagePort,hPad,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hAMap := (List.cons.inj hScan).2
    cases A with
    | nil =>
      have hHead := congrArg (fun xs : List Nat => xs.headD 0) hAMap
      simp [G,N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
        at hHead
      omega
    | cons a W =>
      have hW : bounded W := fun z hz => hAfter.source_bounded z
        (List.mem_cons_of_mem a hz)
      let s := exitCarry W.reverse 1
      have hs : s≤1 := exit_bound W.reverse 1 (by decide)
        (fun z hz => hW z (List.mem_reverse.mp hz))
      have hSource : (a+s)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,s] using hAr
      have ha12 : a≤12 := by
        have hBound := (terminal16_head_bounds ((a::W)++[16,16]) 2 hATerminal).2
        simpa only [List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      let g := (a+0)%10+(a+s)%10
      let H := N152CarrySeparation.NeutralRunInverse.aligned W ((a+0)/10) 1
      have hGWord : G=g::H := by
        simp only [G,aligned_cons,g,H,s]
      have hH : bounded H := fun z hz => hG z
        (by rw [hGWord]; exact List.mem_cons_of_mem g hz)
      let u := exitCarry H.reverse 1
      have hu : u≤1 := exit_bound H.reverse 1 (by decide)
        (fun z hz => hH z (List.mem_reverse.mp hz))
      have hHead : g%10+(7+(g+u)/10)=r := by
        have hEq := congrArg (fun xs : List Nat => xs.headD 0) hAMap
        simpa only [hGWord,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          List.headD_cons,Nat.add_zero,u] using hEq
      have ha10 : a=10 := by
        dsimp [g] at hHead
        omega
      have hg : g=s := by dsimp [g]; rw [ha10]; omega
      have hLow : (a+0)/10=1 := by omega
      have hHWord : H=N152CarrySeparation.NeutralRunInverse.aligned W 1 1 := by
        dsimp [H]
        rw [hLow]
      have hWImage : bounded
          (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) := by
        simpa only [hHWord] using hH
      have hSmallDiv : (s+u)/10=0 := by omega
      have hSmallMod : (s+u)%10=s+u := by omega
      have hsMod : s%10=s := by omega
      have hsDiv : s/10=0 := by omega
      have hrExact : r=7+s := by
        have hEq : s%10+(7+(s+u)/10)=r := by simpa only [hg] using hHead
        rw [hsMod,hSmallDiv] at hEq
        omega
      have hPeel :
          ((g+0)%10+(7+exitCarry (g::H).reverse 1))::
            paddedScan H ((g+0)/10) 1 ((g+exitCarry H.reverse 1)%10) 4=r::R := by
        simpa only [hGWord,padded_scan_cons] using hAMap
      have hTail : paddedScan H (g/10) 1 ((g+u)%10) 4=R := by
        simpa only [Nat.add_zero,u] using (List.cons.inj hPeel).2
      have hCut : paddedScan H 0 1 (s+u) 4=R := by
        simpa only [hg,hsDiv,hSmallMod] using hTail
      have hFinal : paddedScan
          (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) 0 1
          (s+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned W 1 1).reverse 1) 4=R := by
        simpa only [u,hHWord] using hCut
      have hTen : Terminal16State (10::(W++[16,16])) 2 := by
        simpa only [ha10,List.cons_append] using hATerminal
      have hWTerminal : Terminal16State (W++[16,16]) 8 :=
        terminal16_normal_step (W++[16,16]) 2 10 hTen (by decide) (by decide)
      have hWord : X=3::10::W := by
        simpa only [hx3,ha10] using hShape
      exact ⟨W,s,hWord,hs,hW,hWImage,rfl,hWTerminal,hrExact,hFinal⟩
  · have hEight : Terminal16State (8::(A++[16,16])) 1 := by
      simpa only [hShape,hx8,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[16,16]) 7 :=
      terminal16_normal_step (A++[16,16]) 1 8 hEight (by decide) (by decide)
    have hAState : AlignedPaddedState A (r::R) 0 1 1 7 4 0 := by
      simpa only [hsZero] using hAfter
    exact False.elim
      (terminal_seven_reverse_zero_low_head_impossible A R r hr hATerminal hAState)

#print axioms terminal_seven_reverse_zero_low_head_impossible
#print axioms complete_three_ten_rigidity
end B537Q9RawThreeThreeTen
end UniformCapLeftTailDynamics
