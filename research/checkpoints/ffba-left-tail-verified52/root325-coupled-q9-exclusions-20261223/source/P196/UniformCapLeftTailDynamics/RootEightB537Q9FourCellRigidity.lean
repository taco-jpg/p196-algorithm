import P196.UniformCapLeftTailDynamics.RootEightB537Q9FourCellScalar
import P196.UniformCapLeftTailDynamics.RootEightQ11NineThirteenOneEightSevenScalar
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Actual Q9 rigidity for the original B537 Q11 four-cell prefixes.
The terminal suffix [16,16] and complete phase10 map remain literal.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open Q11NineThirteenOneEightSevenScalar B537Q9FourCellScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9FourCellRigidity

private theorem zero_state_normal_impossible
    (X Z : List Nat) (b d : Nat)
    (hState : AlignedPaddedState X ((b+d)::Z) 0 1 1 b 4 1)
    (hZne : Z≠[]) (hd2 : 2≤d) (hd8 : d≤8)
    (hTerminal : Terminal16State (X++[16,16]) 0) : False := by
  obtain ⟨x,A,s,k,hShape,_,hs,_,hCell,_⟩ :=
    aligned_padded_normal_step X Z 0 1 1 b 4 1 d
      hState hZne (by omega) hd8
  have hBound := (terminal16_head_bounds (X++[16,16]) 0 hTerminal).2
  have hx10 : x≤10 := by
    simpa only [hShape,List.cons_append,List.headD_cons,Nat.zero_add] using hBound
  exact zero_positive_normal_impossible x s d k hx10 hs hd2
    (by simpa only [Nat.add_zero,Nat.reduceMul] using hCell)

private theorem state_nine_zero_source_normal_impossible
    (X Z : List Nat) (b d : Nat)
    (hState : AlignedPaddedState X ((b+d)::Z) 1 1 1 b 4 0)
    (hZne : Z≠[]) (hd1 : 1≤d) (hd6 : d≤6)
    (hTerminal : Terminal16State (X++[16,16]) 9) : False := by
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,_⟩ :=
    aligned_padded_normal_step X Z 1 1 1 b 4 0 d
      hState hZne hd1 (by omega)
  have hBound := (terminal16_head_bounds (X++[16,16]) 9 hTerminal).1
  have hLower : 9≤x+1 := by
    simpa only [hShape,List.cons_append,List.headD_cons] using hBound
  exact large_terminal_zero_source_impossible x s d k hLower hs hk hd6
    (by simpa only [Nat.add_zero,Nat.reduceMul] using hCell)

private theorem phase10_four_scan
    (G : List Nat) (d : Nat) (hG : bounded G) (hd : d=2 ∨ d=6) :
    paddedScan (12::8::2::d::G) 0 1
      (6+exitCarry (12::8::2::d::G).reverse 1) 4=
      9::11::10::(2+d)::paddedScan G 0 1 (d+exitCarry G.reverse 1) 4 := by
  have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun x hx => hG x (List.mem_reverse.mp hx))
  have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
  rcases hd with rfl | rfl <;> rcases hPort with hPort | hPort
  all_goals
    simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]

def Q9FourCellResidual (X R : List Nat) (d : Nat) : Prop :=
  ∃ A,
    ((d=2 ∧ X=15::13::10::10::A ∧ Terminal16State (A++[16,16]) 6) ∨
      (d=6 ∧ X=15::13::10::12::A ∧ Terminal16State (A++[16,16]) 8)) ∧
    bounded A ∧ bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    exitCarry A.reverse 1=1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (d+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=R++[10]

theorem complete_q9_q11_four_cell_rigidity
    (X R : List Nat) (d : Nat) (hd : d=2 ∨ d=6)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[16,16]) 8)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      9::11::10::(2+d)::(R++[10])) :
    Q9FourCellResidual X R d := by
  have hd1 : 1≤d := by omega
  have hd2 : 2≤d := by omega
  have hd6 : d≤6 := by omega
  have hd8 : d≤8 := by omega
  have hRne : R++[10]≠[] := by
    intro hz
    have hLength := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hStart : AlignedPaddedState X (9::11::10::(2+d)::(R++[10]))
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
  obtain ⟨x,T,s,k,hShape,_,hs,hk,hCell,hNext⟩ :=
    aligned_padded_normal_step X (11::10::(2+d)::(R++[10]))
      1 1 1 6 4 1 3 hStart (by intro hz; cases hz) (by decide) (by decide)
  have hFirst := first_normal_head x s k hs hk
    (by simpa only [Nat.reduceMul] using hCell)
  rcases hFirst with ⟨hxEleven,hsZero,_⟩ | ⟨hxFifteen,hsOne,_⟩
  · exfalso
    have hStateEleven : Terminal16State (11::(T++[16,16])) 8 := by
      simpa only [hShape,hxEleven,List.cons_append] using hTerminal
    have hStateT : Terminal16State (T++[16,16]) 3 :=
      terminal16_normal_step (T++[16,16]) 8 11
        hStateEleven (by decide) (by decide)
    have hNext0 : AlignedPaddedState T (11::10::(2+d)::(R++[10]))
        1 1 1 3 4 0 := by
      simpa only [hsZero] using hNext
    obtain ⟨a,U,s2,k2,hShape2,_,hs2,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (10::(2+d)::(R++[10]))
        1 1 1 3 4 0 8 hNext0 (by intro hz; cases hz) (by decide) (by decide)
    have hSecond := second_low_head a s2 k2 hs2 hk2
      (by simpa only [Nat.reduceMul,Nat.add_zero] using hCell2)
    rcases hSecond with ⟨haThree,hs2One,_⟩ | ⟨haEight,hs2Zero,_⟩
    · have hStateThree : Terminal16State (3::(U++[16,16])) 3 := by
        simpa only [hShape2,haThree,List.cons_append] using hStateT
      have hStateU : Terminal16State (U++[16,16]) 0 :=
        terminal16_normal_step (U++[16,16]) 3 3
          hStateThree (by decide) (by decide)
      have hNormalU : AlignedPaddedState U (10::(2+d)::(R++[10]))
          0 1 1 8 4 1 := by
        simpa only [hs2One] using hAfter2
      exact zero_state_normal_impossible U ((2+d)::(R++[10])) 8 2
        hNormalU (by intro hz; cases hz) (by decide) (by decide) hStateU
    · have hStateEight : Terminal16State (8::(U++[16,16])) 3 := by
        simpa only [hShape2,haEight,List.cons_append] using hStateT
      have hStateU : Terminal16State (U++[16,16]) 5 :=
        terminal16_normal_step (U++[16,16]) 3 8
          hStateEight (by decide) (by decide)
      have hNormalU : AlignedPaddedState U (10::(2+d)::(R++[10]))
          0 1 1 8 4 0 := by
        simpa only [hs2Zero] using hAfter2
      obtain ⟨b,V,s3,k3,hShape3,_,hs3,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step U ((2+d)::(R++[10]))
          0 1 1 8 4 0 2 hNormalU (by intro hz; cases hz) (by decide) (by decide)
      have hLower : 5≤b+1 := by
        have hBound := (terminal16_head_bounds (U++[16,16]) 5 hStateU).1
        simpa only [hShape3,List.cons_append,List.headD_cons] using hBound
      obtain ⟨hbFive,hs3One,_⟩ := third_low_head b s3 k3 hLower hs3 hk3
        (by simpa only [Nat.reduceMul,Nat.add_zero] using hCell3)
      have hStateFive : Terminal16State (5::(V++[16,16])) 5 := by
        simpa only [hShape3,hbFive,List.cons_append] using hStateU
      have hStateV : Terminal16State (V++[16,16]) 0 :=
        terminal16_normal_step (V++[16,16]) 5 5
          hStateFive (by decide) (by decide)
      have hNormalV : AlignedPaddedState V ((2+d)::(R++[10]))
          0 1 1 2 4 1 := by
        simpa only [hs3One] using hAfter3
      exact zero_state_normal_impossible V (R++[10]) 2 d
        hNormalV hRne hd2 hd8 hStateV
  · have hStateFifteen : Terminal16State (15::(T++[16,16])) 8 := by
      simpa only [hShape,hxFifteen,List.cons_append] using hTerminal
    have hStateT : Terminal16State (T++[16,16]) 7 :=
      terminal16_normal_step (T++[16,16]) 8 15
        hStateFifteen (by decide) (by decide)
    have hNext1 : AlignedPaddedState T (11::10::(2+d)::(R++[10]))
        1 1 1 3 4 1 := by
      simpa only [hsOne] using hNext
    obtain ⟨a,U,s2,k2,hShape2,_,hs2,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (10::(2+d)::(R++[10]))
        1 1 1 3 4 1 8 hNext1 (by intro hz; cases hz) (by decide) (by decide)
    have ha17 : a≤17 := by
      have hBound := (terminal16_head_bounds (T++[16,16]) 7 hStateT).2
      simpa only [hShape2,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    obtain ⟨haThirteen,hs2One,_⟩ := second_high_head a s2 k2 ha17 hs2 hk2
      (by simpa only [Nat.reduceMul] using hCell2)
    have hStateThirteen : Terminal16State (13::(U++[16,16])) 7 := by
      simpa only [hShape2,haThirteen,List.cons_append] using hStateT
    have hStateU : Terminal16State (U++[16,16]) 6 :=
      terminal16_normal_step (U++[16,16]) 7 13
        hStateThirteen (by decide) (by decide)
    have hNormalU : AlignedPaddedState U (10::(2+d)::(R++[10]))
        1 1 1 8 4 1 := by
      simpa only [hs2One] using hAfter2
    obtain ⟨b,V,s3,k3,hShape3,_,hs3,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step U ((2+d)::(R++[10]))
        1 1 1 8 4 1 2 hNormalU (by intro hz; cases hz) (by decide) (by decide)
    have hThird := third_high_head b s3 k3 hs3 hk3
      (by simpa only [Nat.reduceMul] using hCell3)
    rcases hThird with ⟨hbTen,hs3One,_⟩ | ⟨hbFifteen,hs3Zero,_⟩
    · have hStateTen : Terminal16State (10::(V++[16,16])) 6 := by
        simpa only [hShape3,hbTen,List.cons_append] using hStateU
      have hStateV : Terminal16State (V++[16,16]) 4 :=
        terminal16_normal_step (V++[16,16]) 6 10
          hStateTen (by decide) (by decide)
      have hNormalV : AlignedPaddedState V ((2+d)::(R++[10]))
          1 1 1 2 4 1 := by
        simpa only [hs3One] using hAfter3
      obtain ⟨c,A,s4,k4,hShape4,_,hs4,hk4,hCell4,hAfter4⟩ :=
        aligned_padded_normal_step V (R++[10]) 1 1 1 2 4 1 d
          hNormalV hRne hd1 hd8
      have hc14 : c≤14 := by
        have hBound := (terminal16_head_bounds (V++[16,16]) 4 hStateV).2
        simpa only [hShape4,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      have hFourth := fourth_high_head c s4 d k4 hc14 hs4 hk4 hd
        (by simpa only [Nat.reduceMul] using hCell4)
      rcases hFourth with ⟨hdTwo,hcTen,hs4One,_⟩ | ⟨hdSix,hcTwelve,hs4One,_⟩
      · subst d
        have hWord : X=15::13::10::10::A := by
          rw [hShape,hxFifteen,hShape2,haThirteen,hShape3,hbTen,hShape4,hcTen]
        have hStateLast : Terminal16State (10::(A++[16,16])) 4 := by
          simpa only [hShape4,hcTen,List.cons_append] using hStateV
        have hStateA : Terminal16State (A++[16,16]) 6 :=
          terminal16_normal_step (A++[16,16]) 4 10
            hStateLast (by decide) (by decide)
        have hAr : exitCarry A.reverse 1=1 := by
          simpa only [hs4One] using hAfter4.source_reverse
        have hAImage : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) :=
          hAfter4.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned X 1 1=
              12::8::2::2::(N152CarrySeparation.NeutralRunInverse.aligned A 1 1) := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,hAr,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hScan := hMap
        simp only [hAlign] at hScan
        rw [phase10_four_scan
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 2 hAImage
          (Or.inl rfl)] at hScan
        have hCut := (List.cons.inj (List.cons.inj
          (List.cons.inj (List.cons.inj hScan).2).2).2).2
        exact ⟨A,Or.inl ⟨rfl,hWord,hStateA⟩,
          hAfter4.source_bounded,hAImage,hAr,hCut⟩
      · subst d
        have hWord : X=15::13::10::12::A := by
          rw [hShape,hxFifteen,hShape2,haThirteen,hShape3,hbTen,hShape4,hcTwelve]
        have hStateLast : Terminal16State (12::(A++[16,16])) 4 := by
          simpa only [hShape4,hcTwelve,List.cons_append] using hStateV
        have hStateA : Terminal16State (A++[16,16]) 8 :=
          terminal16_normal_step (A++[16,16]) 4 12
            hStateLast (by decide) (by decide)
        have hAr : exitCarry A.reverse 1=1 := by
          simpa only [hs4One] using hAfter4.source_reverse
        have hAImage : bounded
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) :=
          hAfter4.image_bounded
        have hAlign :
            N152CarrySeparation.NeutralRunInverse.aligned X 1 1=
              12::8::2::6::(N152CarrySeparation.NeutralRunInverse.aligned A 1 1) := by
          simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,hAr,
            Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
        have hScan := hMap
        simp only [hAlign] at hScan
        rw [phase10_four_scan
          (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 6 hAImage
          (Or.inr rfl)] at hScan
        have hCut := (List.cons.inj (List.cons.inj
          (List.cons.inj (List.cons.inj hScan).2).2).2).2
        exact ⟨A,Or.inr ⟨rfl,hWord,hStateA⟩,
          hAfter4.source_bounded,hAImage,hAr,hCut⟩
    · exfalso
      have hStateFifteen : Terminal16State (15::(V++[16,16])) 6 := by
        simpa only [hShape3,hbFifteen,List.cons_append] using hStateU
      have hStateV : Terminal16State (V++[16,16]) 9 :=
        terminal16_normal_step (V++[16,16]) 6 15
          hStateFifteen (by decide) (by decide)
      have hNormalV : AlignedPaddedState V ((2+d)::(R++[10]))
          1 1 1 2 4 0 := by
        simpa only [hs3Zero] using hAfter3
      exact state_nine_zero_source_normal_impossible V (R++[10]) 2 d
        hNormalV hRne hd1 hd6 hStateV

#print axioms zero_state_normal_impossible
#print axioms state_nine_zero_source_normal_impossible
#print axioms phase10_four_scan
#print axioms complete_q9_q11_four_cell_rigidity
end B537Q9FourCellRigidity
end UniformCapLeftTailDynamics
