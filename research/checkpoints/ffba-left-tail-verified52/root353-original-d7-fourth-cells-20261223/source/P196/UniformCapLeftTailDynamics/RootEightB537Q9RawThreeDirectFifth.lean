import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! New direct replacement for the unavailable20971 fifth-cell source.
This is a new source identity, not byte recovery. It uses only accepted
normal/excess APIs and preserves the complete phase10 map. The missing
20971 packet remains separately recorded. SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace B537Q9RawThreeDirectFifth

private theorem terminal_eight_inlet_one_ten_impossible
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[16,16]) 8)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 1 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      10::R) : False := by
  cases X with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hMap
    simp [N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry]
      at hHead
  | cons x A =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hA : bounded A := fun a ha => hX a (List.mem_cons_of_mem x ha)
    let s := exitCarry A.reverse 1
    have hs : s≤1 := exit_bound A.reverse 1 (by decide)
      (fun a ha => hA a (List.mem_reverse.mp ha))
    have hSource : (x+s)/10=1 := by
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
    let u := exitCarry G.reverse 1
    have hu : u≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hHead : (g+1)%10+(g+u)/10=10 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hMap
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        List.headD_cons,u] using hEq
    have hg18 : g=18 := by omega
    have hx18 : x=18 := by dsimp [g] at hg18; omega
    have hsOne : s=1 := by dsimp [g] at hg18; omega
    have hAr : exitCarry A.reverse 1=1 := hsOne
    have hExcess : Terminal16State (18::(A++[16,16])) 8 := by
      simpa only [hx18,List.cons_append] using hTerminal
    have hPadded : bounded (A++[16,16]) := by
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hA a ha
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
        rcases ha with rfl | rfl <;> decide
    have hPaddedReverse : exitCarry (A++[16,16]).reverse 1=1 := by
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv,hAr]
    exact terminal16_excess_reverse_impossible (A++[16,16]) 8
      hExcess hPadded hPaddedReverse

def DirectFifthResidual (X R : List Nat) : Prop :=
  ∃ A, X=10::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    exitCarry A.reverse 1=0 ∧ Terminal16State (A++[16,16]) 4 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=10::R

theorem phase10_raw_three_fifth_direct
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[16,16]) 6)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      3::10::R) :
    DirectFifthResidual X R := by
  have hStart : AlignedPaddedState X (3::10::R) 1 1 1 2 4 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (10::R) 1 1 1 2 4 1 1
      hStart (by intro hz; cases hz) (by decide) (by decide)
  have hCases : (x=10 ∧ s=0) ∨ (x=14 ∧ s=1) := by omega
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
  have hG : bounded G := hAfter.image_bounded
  have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
  rcases hCases with ⟨hx10,hsZero⟩ | ⟨hx14,hsOne⟩
  · have hAr : exitCarry A.reverse 1=0 := by
      simpa only [hsZero] using hAfter.source_reverse
    have hTen : Terminal16State (10::(A++[16,16])) 6 := by
      simpa only [hShape,hx10,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[16,16]) 4 :=
      terminal16_normal_step (A++[16,16]) 6 10 hTen (by decide) (by decide)
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1=1::G := by
      simp only [hShape,hx10,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hScan :
        3::paddedScan G 0 1 (1+exitCarry G.reverse 1) 4=3::10::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hWord : X=10::A := by simpa only [hx10] using hShape
    exact ⟨A,hWord,hAfter.source_bounded,hG,hAr,hATerminal,(List.cons.inj hScan).2⟩
  · have hAr : exitCarry A.reverse 1=1 := by
      simpa only [hsOne] using hAfter.source_reverse
    have hFourteen : Terminal16State (14::(A++[16,16])) 6 := by
      simpa only [hShape,hx14,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[16,16]) 8 :=
      terminal16_normal_step (A++[16,16]) 6 14 hFourteen (by decide) (by decide)
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1=10::G := by
      simp only [hShape,hx14,aligned_cons,hAr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hScan :
        3::paddedScan G 1 1 (exitCarry G.reverse 1) 4=3::10::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact False.elim (terminal_eight_inlet_one_ten_impossible A R
      hAfter.source_bounded hG hAr hATerminal (List.cons.inj hScan).2)

#print axioms terminal_eight_inlet_one_ten_impossible
#print axioms phase10_raw_three_fifth_direct
end B537Q9RawThreeDirectFifth
end UniformCapLeftTailDynamics
