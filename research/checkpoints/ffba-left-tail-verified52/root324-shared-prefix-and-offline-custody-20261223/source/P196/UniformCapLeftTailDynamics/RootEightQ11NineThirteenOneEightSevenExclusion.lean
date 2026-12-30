import P196.UniformCapLeftTailDynamics.RootEightQ11NineThirteenOneEightSevenScalar
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! A complete-map obstruction for the shared Q11 prefix [9,13,1,8,7].
The Q9 source and its exact terminal suffix [16,16] remain unchanged.
No finite inverse graph or terminal predicate is evaluated.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open Q11NineThirteenOneEightSevenScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q11NineThirteenOneEightSevenExclusion

theorem complete_q9_q11_shared_prefix_impossible
    (X R : List Nat) (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[16,16]) 8)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      9::13::1::8::7::(R++[10])) : False := by
  have hNonempty :
      ∀ (A : List Nat) (l i p y z : Nat) (Z : List Nat),
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A l 1)
          i 1 p 4=y::z::Z → A≠[] := by
    intro A l i p y z Z hm hn
    have hLength := congrArg List.length hm
    rw [padded_scan_length,aligned_length] at hLength
    simp only [hn,List.length_nil,List.length_cons] at hLength
    omega
  have hStart : AlignedPaddedState X (9::13::1::8::7::(R++[10]))
      1 1 1 6 4 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,T,s,k,hShape,hx,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step X (13::1::8::7::(R++[10]))
      1 1 1 6 4 1 3 hStart (by intro hn; cases hn)
      (by decide) (by decide)
  have hFirst := first_normal_head x s k hs hk
    (by simpa only [Nat.reduceMul] using hCell)
  let G := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  let u := exitCarry G.reverse 1
  have hG : bounded G := hNext.image_bounded
  have hu : u≤1 :=
    exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
  rcases hFirst with ⟨hxEleven,hsZero,_⟩ | ⟨hxFifteen,hsOne,_⟩
  · have hTr : exitCarry T.reverse 1=0 := by
      simpa only [hsZero] using hNext.source_reverse
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X 1 1=3::G := by
      simp only [hShape,hxEleven,aligned_cons,hTr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hDiv3 : (3+u)/10=0 := by omega
    have hMod3 : (3+u)%10=3+u := by omega
    have hScan :
        9::paddedScan G 0 1 (3+u) 4=9::13::1::8::7::(R++[10]) := by
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hDiv3,hMod3,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hMap
    have hMapT : paddedScan G 0 1 (3+u) 4=13::1::8::7::(R++[10]) :=
      (List.cons.inj hScan).2
    have hStateX : Terminal16State (11::(T++[16,16])) 8 := by
      simpa only [hShape,hxEleven,List.cons_append] using hTerminal
    have hStateT : Terminal16State (T++[16,16]) 3 :=
      terminal16_normal_step (T++[16,16]) 8 11 hStateX (by decide) (by decide)
    have hTne : T≠[] := hNonempty T 1 0 (3+u) 13 1
      (8::7::(R++[10])) hMapT
    obtain ⟨a,U,hT⟩ : ∃ a U, T=a::U := by
      cases T with
      | nil => exact False.elim (hTne rfl)
      | cons a U => exact ⟨a,U,rfl⟩
    have ha : a≤18 := hNext.source_bounded a
      (by rw [hT]; exact List.mem_cons_self)
    have hU : bounded U := fun z hz => hNext.source_bounded z
      (by rw [hT]; exact List.mem_cons_of_mem a hz)
    let s2 := exitCarry U.reverse 1
    let l := (a+1)/10
    let g := (a+1)%10+(a+s2)%10
    let H := N152CarrySeparation.NeutralRunInverse.aligned U l 1
    have hs2 : s2≤1 := exit_bound U.reverse 1 (by decide)
      (fun z hz => hU z (List.mem_reverse.mp hz))
    have hl : l≤1 := by dsimp only [l]; omega
    have hGword : G=g::H := by
      simp only [G,hT,aligned_cons,g,H,l,s2]
    have hg : g≤18 := hG g (by rw [hGword]; exact List.mem_cons_self)
    have hH : bounded H := fun z hz => hG z
      (by rw [hGword]; exact List.mem_cons_of_mem g hz)
    let u2 := exitCarry H.reverse 1
    have hu2 : u2≤1 := exit_bound H.reverse 1 (by decide)
      (fun z hz => hH z (List.mem_reverse.mp hz))
    have hReverse2 : (a+s2)/10=0 := by
      simpa only [hT,List.reverse_cons,exit_append,exitCarry,s2] using hTr
    have hRaw2 :
        (g%10+(3+(g+u2)/10))::
          paddedScan H (g/10) 1 ((g+u2)%10) 4=
        13::1::8::7::(R++[10]) := by
      simpa only [u,hGword,padded_scan_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_zero,u2] using hMapT
    obtain ⟨hgNine,hu2One⟩ :=
      excess_thirteen_image g u2 hg hu2 (List.cons.inj hRaw2).1
    have hACases := excess_thirteen_source a s2 ha hs2 hReverse2
      (by simpa only [g] using hgNine)
    have hs2Zero : s2=0 := by
      rcases hACases with h4 | h9
      · exact h4.2
      · exact h9.2
    have hAChoice : a=4 ∨ a=9 := hACases.imp And.left And.left
    have hUr : exitCarry U.reverse 1=0 := hs2Zero
    have hHr : exitCarry H.reverse 1=1 := hu2One
    have hMapU : paddedScan H 0 1 0 4=1::8::7::(R++[10]) := by
      simpa only [hgNine,hu2One,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using
        (List.cons.inj hRaw2).2
    have hUne : U≠[] := hNonempty U l 0 0 1 8 (7::(R++[10])) hMapU
    obtain ⟨b,V,hUword⟩ : ∃ b V, U=b::V := by
      cases U with
      | nil => exact False.elim (hUne rfl)
      | cons b V => exact ⟨b,V,rfl⟩
    have hb : b≤18 := hU b (by rw [hUword]; exact List.mem_cons_self)
    have hV : bounded V := fun z hz => hU z
      (by rw [hUword]; exact List.mem_cons_of_mem b hz)
    let s3 := exitCarry V.reverse 1
    let g2 := (b+l)%10+(b+s3)%10
    let J := N152CarrySeparation.NeutralRunInverse.aligned V ((b+l)/10) 1
    have hs3 : s3≤1 := exit_bound V.reverse 1 (by decide)
      (fun z hz => hV z (List.mem_reverse.mp hz))
    have hHword : H=g2::J := by
      simp only [H,hUword,aligned_cons,g2,J,s3]
    have hg2 : g2≤18 := hH g2 (by rw [hHword]; exact List.mem_cons_self)
    have hJ : bounded J := fun z hz => hH z
      (by rw [hHword]; exact List.mem_cons_of_mem g2 hz)
    let u3 := exitCarry J.reverse 1
    have hu3 : u3≤1 := exit_bound J.reverse 1 (by decide)
      (fun z hz => hJ z (List.mem_reverse.mp hz))
    have hReverse3 : (b+s3)/10=0 := by
      simpa only [hUword,List.reverse_cons,exit_append,exitCarry,s3] using hUr
    have hImageReverse3 : (g2+u3)/10=1 := by
      simpa only [hHword,List.reverse_cons,exit_append,exitCarry,u3] using hHr
    have hRaw3 :
        (g2%10)::paddedScan J (g2/10) 1 ((g2+u3)%10) 4=
        1::8::7::(R++[10]) := by
      simpa only [hHword,padded_scan_cons,Nat.add_zero,u3] using hMapU
    have hg2Eleven := next_one_image g2 u3 hg2 hu3 hImageReverse3
      (List.cons.inj hRaw3).1
    obtain ⟨hbFive,hCarrySum⟩ := next_one_source b l s3 hb hl hs3 hReverse3
      (by simpa only [g2] using hg2Eleven)
    have hForward3 : (b+l)/10=0 := by omega
    have hMod11 : (11+u3)%10=1+u3 := by omega
    have hMapVraw : paddedScan J 1 1 (1+u3) 4=8::7::(R++[10]) := by
      simpa only [hg2Eleven,Nat.reduceDiv,hMod11] using
        (List.cons.inj hRaw3).2
    have hVImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) := by
      simpa only [J,hForward3] using hJ
    have hMapV : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 1 1
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1) 4=
        8::7::(R++[10]) := by
      simpa only [u3,J,hForward3] using hMapVraw
    have hStateA : Terminal16State (a::(U++[16,16])) 3 := by
      simpa only [hT,List.cons_append] using hStateT
    rcases hAChoice with haFour | haNine
    · have hlZero : l=0 := by simp only [l,haFour,Nat.reduceAdd,Nat.reduceDiv]
      have hs3One : s3=1 := by omega
      have hStateFour : Terminal16State (4::(U++[16,16])) 3 := by
        simpa only [haFour] using hStateA
      have hStateU : Terminal16State (U++[16,16]) 1 :=
        terminal16_normal_step (U++[16,16]) 3 4 hStateFour (by decide) (by decide)
      have hStateFive : Terminal16State (5::(V++[16,16])) 1 := by
        simpa only [hUword,hbFive,List.cons_append] using hStateU
      have hStateV : Terminal16State (V++[16,16]) 4 :=
        terminal16_normal_step (V++[16,16]) 1 5 hStateFive (by decide) (by decide)
      have hVr : exitCarry V.reverse 1=1 := hs3One
      have hNormalV : AlignedPaddedState V (8::7::(R++[10])) 0 1 1 2 4 1 :=
        { source_bounded := hV
          image_bounded := hVImage
          low_bit := by decide
          high_bit := by decide
          reflected_bit := by decide
          source_reverse := hVr
          source_reverse_bit := by decide
          scan := ⟨1,1+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1,
            by decide,by omega,hMapV⟩ }
      obtain ⟨c,W,s4,k4,hVword,hc,hs4,hk4,hCell4,hNormalW⟩ :=
        aligned_padded_normal_step V (7::(R++[10])) 0 1 1 2 4 1 6
          hNormalV (by intro hn; cases hn) (by decide) (by decide)
      have hc14 : c≤14 := by
        have hBound := (terminal16_head_bounds (V++[16,16]) 4 hStateV).2
        simpa only [hVword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      obtain ⟨hcThirteen,hs4Zero,_⟩ := fourth_normal_head c s4 k4 hc14 hs4 hk4
        (by simpa only [Nat.add_zero,Nat.reduceMul] using hCell4)
      have hStateThirteen : Terminal16State (13::(W++[16,16])) 4 := by
        simpa only [hVword,hcThirteen,List.cons_append] using hStateV
      have hStateW : Terminal16State (W++[16,16]) 9 :=
        terminal16_normal_step (W++[16,16]) 4 13
          hStateThirteen (by decide) (by decide)
      have hNormalW0 : AlignedPaddedState W (7::(R++[10])) 1 1 1 6 4 0 := by
        simpa only [hs4Zero] using hNormalW
      have hRNonempty : R++[10]≠[] := by
        intro hn
        have hLength := congrArg List.length hn
        simp only [List.length_append,List.length_cons,List.length_nil] at hLength
        omega
      obtain ⟨d,Y,s5,k5,hWword,_,hs5,hk5,hCell5,_⟩ :=
        aligned_padded_normal_step W (R++[10]) 1 1 1 6 4 0 1
          hNormalW0 hRNonempty (by decide) (by decide)
      have hLower : 9≤d+1 := by
        have hBound := (terminal16_head_bounds (W++[16,16]) 9 hStateW).1
        simpa only [hWword,List.cons_append,List.headD_cons] using hBound
      exact last_normal_head_impossible d s5 k5 hLower hs5 hk5
        (by simpa only [Nat.reduceMul,Nat.add_zero] using hCell5)
    · have hlOne : l=1 := by simp only [l,haNine,Nat.reduceAdd,Nat.reduceDiv]
      have hs3Zero : s3=0 := by omega
      have hStateNine : Terminal16State (9::(U++[16,16])) 3 := by
        simpa only [haNine] using hStateA
      have hStateU : Terminal16State (U++[16,16]) 6 :=
        terminal16_normal_step (U++[16,16]) 3 9 hStateNine (by decide) (by decide)
      have hStateFive : Terminal16State (5::(V++[16,16])) 6 := by
        simpa only [hUword,hbFive,List.cons_append] using hStateU
      have hVr : exitCarry V.reverse 1=0 := hs3Zero
      have hPadReverse : exitCarry (V++[16,16]).reverse 1=0 := by
        rw [BackwardResidualCarryCompatibility.terminal_sixteen_sixteen_reverse_one]
        exact hVr
      exact terminal16_deficit_reverse_zero_impossible (V++[16,16]) 6
        (by decide) hStateFive hPadReverse
  · have hTr : exitCarry T.reverse 1=1 := by
      simpa only [hsOne] using hNext.source_reverse
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X 1 1=12::G := by
      simp only [hShape,hxFifteen,aligned_cons,hTr,G,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hDiv12 : (12+u)/10=1 := by omega
    have hMod12 : (12+u)%10=2+u := by omega
    have hScan :
        9::paddedScan G 1 1 (2+u) 4=9::13::1::8::7::(R++[10]) := by
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hDiv12,hMod12,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] using hMap
    have hTail : paddedScan G 1 1 (2+u) 4=13::1::8::7::(R++[10]) :=
      (List.cons.inj hScan).2
    have hBound := (scan4_head_bounds G 1 1 (2+u) (by decide)).2
    have hBad : 13≤(2+u)+9 := by
      simpa only [hTail,List.headD_cons] using hBound
    omega

#print axioms complete_q9_q11_shared_prefix_impossible
end Q11NineThirteenOneEightSevenExclusion
end UniformCapLeftTailDynamics
