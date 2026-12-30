import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The complete phase6 residual at target[3,9,13] has two
source prefixes[6,7,4] and[6,7,8]. Its original positive image
port and outer inlet0 are retained through the exceptional first cell.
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
namespace B537PhaseSixThreeNineThirteen

def PhaseSixThreeResidual (X R : List Nat) : Prop :=
  ∃ L, bounded L ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) ∧
    ((X=6::7::4::L ∧ exitCarry L.reverse 1=0 ∧
      Terminal16State (L++[10,13]) 2 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 0 0
        (8+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R) ∨
     (X=6::7::8::L ∧ exitCarry L.reverse 1=1 ∧
      Terminal16State (L++[10,13]) 6 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
        (7+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=R))

theorem phase6_three_nine_thirteen
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0=1)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0 0 2=
      3::9::13::R) : PhaseSixThreeResidual X R := by
  cases X with
  | nil =>
    simp [N152CarrySeparation.NeutralRunInverse.aligned,exitCarry]
      at hImageReverse
  | cons x A =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := (x+1)%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((x+1)/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=g::G := by
      simp only [aligned_cons,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hImagePort : (g+u)/10=1 := by
      simpa only [hAlign,List.reverse_cons,exit_append,exitCarry,u]
        using hImageReverse
    have hHead : g%10=3 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    have hg13 : g=13 := by omega
    have hx6 : x=6 := by dsimp [g] at hg13; omega
    have hsZero : s=0 := by dsimp [g] at hg13; omega
    have hAr : exitCarry A.reverse 1=0 := hsZero
    have hGWord : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
      dsimp [G]
      rw [hx6]
      rfl
    have hAImage : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) := by
      simpa only [hGWord] using hG
    have hSix : Terminal16State (6::(A++[10,13])) 1 := by
      simpa only [hx6,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10,13]) 5 :=
      terminal16_normal_step (A++[10,13]) 1 6 hSix (by decide) (by decide)
    have hPeel :
        (g%10)::paddedScan G (g/10) 0 ((g+u)%10) 2=3::9::13::R := by
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,u] using hMap
    have hPad : (13+u)%10=3+u := by omega
    have hCut : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0) 2=
        9::13::R := by
      simpa only [hg13,Nat.reduceDiv,hPad,u,hGWord]
        using (List.cons.inj hPeel).2
    have hAState : AlignedPaddedState A (9::13::R) 0 1 0 4 2 0 :=
      { source_bounded := hA
        image_bounded := hAImage
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := hAr
        source_reverse_bit := by decide
        scan := ⟨1,3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0,
          by decide,by omega,hCut⟩ }
    obtain ⟨a,D,t,k,hShape2,_,ht,hk,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (13::R) 0 1 0 4 2 0 5
        hAState (by intro he; cases he) (by decide) (by decide)
    have hLower2 : 5≤a+1 := by
      have hBound := (terminal16_head_bounds (A++[10,13]) 5 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    have ha7 : a=7 := by omega
    have htZero : t=0 := by omega
    have hSeven : Terminal16State (7::(D++[10,13])) 5 := by
      simpa only [hShape2,ha7,List.cons_append] using hATerminal
    have hDTerminal : Terminal16State (D++[10,13]) 2 :=
      terminal16_normal_step (D++[10,13]) 5 7 hSeven (by decide) (by decide)
    have hDState : AlignedPaddedState D (13::R) 0 1 0 5 2 0 := by
      simpa only [htZero] using hAfter2
    obtain ⟨c,L,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step D R 0 1 0 5 2 0 8
        hDState hR (by decide) (by decide)
    have hCases : (c=4 ∧ v=0) ∨ (c=8 ∧ v=1) := by omega
    rcases hCases with ⟨hc4,hvZero⟩ | ⟨hc8,hvOne⟩
    · have hLr : exitCarry L.reverse 1=0 := by
        simpa only [hvZero] using hAfter3.source_reverse
      have hFour : Terminal16State (4::(L++[10,13])) 2 := by
        simpa only [hShape3,hc4,List.cons_append] using hDTerminal
      have hLTerminal : Terminal16State (L++[10,13]) 2 :=
        terminal16_normal_step (L++[10,13]) 2 4 hFour (by decide) (by decide)
      let H := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
      have hH : bounded H := hAfter3.image_bounded
      have hWord : x::A=6::7::4::L := by
        rw [hx6,hShape2,ha7,hShape3,hc4]
      have hFullAlign :
          N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=13::14::8::H := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hLr,H,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
        (fun y hy => hH y (List.mem_reverse.mp hy))
      have hPort : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
      have hFull :
          3::9::13::paddedScan H 0 0 (8+exitCarry H.reverse 0) 2=
            3::9::13::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hFullAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨L,hAfter3.source_bounded,hH,
        Or.inl ⟨hWord,hLr,hLTerminal,
          (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2⟩⟩
    · have hLr : exitCarry L.reverse 1=1 := by
        simpa only [hvOne] using hAfter3.source_reverse
      have hEight : Terminal16State (8::(L++[10,13])) 2 := by
        simpa only [hShape3,hc8,List.cons_append] using hDTerminal
      have hLTerminal : Terminal16State (L++[10,13]) 6 :=
        terminal16_normal_step (L++[10,13]) 2 8 hEight (by decide) (by decide)
      let H := N152CarrySeparation.NeutralRunInverse.aligned L 0 1
      have hH : bounded H := hAfter3.image_bounded
      have hWord : x::A=6::7::8::L := by
        rw [hx6,hShape2,ha7,hShape3,hc8]
      have hFullAlign :
          N152CarrySeparation.NeutralRunInverse.aligned (x::A) 1 1=13::14::17::H := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hLr,H,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry H.reverse 0≤1 := exit_bound H.reverse 0 (by decide)
        (fun y hy => hH y (List.mem_reverse.mp hy))
      have hPort : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
      have hFull :
          3::9::13::paddedScan H 1 0 (7+exitCarry H.reverse 0) 2=
            3::9::13::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hFullAlign,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨L,hAfter3.source_bounded,hH,
        Or.inr ⟨hWord,hLr,hLTerminal,
          (List.cons.inj (List.cons.inj (List.cons.inj hFull).2).2).2⟩⟩

theorem terminal_two_zero_source_equal_eight_impossible
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 2)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 0 0
      (8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=8::R) :
    False := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hLower : 2≤x+1 := by
      have hBound := (terminal16_head_bounds ((x::A)++[10,13]) 2 hTerminal).1
      simpa only [List.cons_append,List.headD_cons] using hBound
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,s] using hReverse
    let g := x%10+(x+s)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A (x/10) 1
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned (x::A) 0 1=g::G := by
      simp only [aligned_cons,Nat.add_zero,g,G,s]
    have hg : g≤18 := hImage g
      (by rw [hAlign]; exact List.mem_cons_self)
    have hG : bounded G := fun a ha => hImage a
      (by rw [hAlign]; exact List.mem_cons_of_mem g ha)
    let u := exitCarry G.reverse 0
    have hu : u≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : g%10+(8+(g+u)/10)=8 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,Nat.add_zero,List.reverse_cons,
        exit_append,exitCarry,List.headD_cons,u] using hEq
    have hgZero : g=0 := by omega
    dsimp [g] at hgZero
    omega

#print axioms phase6_three_nine_thirteen
#print axioms terminal_two_zero_source_equal_eight_impossible
end B537PhaseSixThreeNineThirteen
end UniformCapLeftTailDynamics
