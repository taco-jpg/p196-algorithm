import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightFourThirteenBoundary

/-! The unique ten-cell Q7 source prefix for the original Q9 [4,13] row.
All earlier source alternatives are discharged using their complete maps;
the surviving low1/source0/image1 residual remains explicit.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107PhaseEightFirstSix
open B581Row107PhaseEightFourThirteenBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightFourThirteen

def q9FourThirteenPrefix : List Nat := [11,4,7,13,14,9,6,5,4,13]
def phase8FourThirteenSourcePrefix : List Nat := [11,10,7,8,8,1,6,10,11,9]

theorem phase8_four_thirteen_last_four
    (T H : List Nat)
    (hState : Terminal16State (T++[10]) 0)
    (hMap : AlignedPaddedState T (6::5::4::13::(H++[16])) 0 0 0 2 8 0) :
    ∃ Z, T=[6,10,11,9]++Z ∧ PhaseEightFourThirteenResidual Z H := by
  obtain ⟨x7,A,r7,k7,hW7,hx7,hr7,hk7,hC7,hM7⟩ :=
    aligned_padded_normal_step T (5::4::13::(H++[16]))
      0 0 0 2 8 0 4 hMap (by simp) (by decide) (by decide)
  have hSeventh : (x7=2 ∧ r7=0) ∨ (x7=6 ∧ r7=1) := by omega
  rcases hSeventh with ⟨hX7,hR7⟩ | ⟨hX7,hR7⟩
  · have hSA : Terminal16State (A++[10]) 2 :=
      terminal16_normal_step (A++[10]) 0 2
        (by simpa only [hW7,hX7,List.cons_append] using hState)
        (by decide) (by decide)
    have hMA : AlignedPaddedState A (5::4::13::(H++[16])) 0 0 0 4 8 0 := by
      simpa only [hR7] using hM7
    obtain ⟨x8,B,r8,k8,hW8,hx8,hr8,hk8,hC8,hM8⟩ :=
      aligned_padded_normal_step A (4::13::(H++[16]))
        0 0 0 4 8 0 1 hMA (by simp) (by decide) (by decide)
    have hLow8 : 2≤x8+1 := by
      have hh := (terminal16_head_bounds (A++[10]) 2 hSA).1
      simpa only [hW8,List.cons_append,List.headD_cons] using hh
    have hX8 : x8=5 := by omega
    have hR8 : r8=0 := by omega
    have hSB : Terminal16State (B++[10]) 3 :=
      terminal16_normal_step (B++[10]) 2 5
        (by simpa only [hW8,hX8,List.cons_append] using hSA)
        (by decide) (by decide)
    have hMB : AlignedPaddedState B (4::13::(H++[16])) 0 0 0 1 8 0 := by
      simpa only [hR8] using hM8
    obtain ⟨x9,C,r9,k9,hW9,hx9,hr9,hk9,hC9,hM9⟩ :=
      aligned_padded_normal_step B (13::(H++[16]))
        0 0 0 1 8 0 3 hMB (by simp) (by decide) (by decide)
    have hLow9 : 3≤x9+1 := by
      have hh := (terminal16_head_bounds (B++[10]) 3 hSB).1
      simpa only [hW9,List.cons_append,List.headD_cons] using hh
    have hX9 : x9=6 := by omega
    have hR9 : r9=0 := by omega
    have hMC : AlignedPaddedState C (13::(H++[16])) 0 0 0 3 8 0 := by
      simpa only [hR9] using hM9
    have hCReverse : exitCarry C.reverse 0=0 := hMC.source_reverse
    have hForm : aligned B 0 0=12::aligned C 0 0 := by
      simp only [hW9,hX9,aligned_cons,hCReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hImageBit : exitCarry (aligned C 0 0).reverse 0≤1 :=
      exit_bound _ 0 (by decide)
        (fun z hz => hMC.image_bounded z (List.mem_reverse.mp hz))
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hMB.scan
    have hDiv : (12+i)/10=1 := by omega
    have hMod : (12+exitCarry (aligned C 0 0).reverse 0)%10=
        2+exitCarry (aligned C 0 0).reverse 0 := by omega
    have hExact : paddedScan (aligned C 0 0) 1 0
        (2+exitCarry (aligned C 0 0).reverse 0) 8=13::(H++[16]) := by
      have hh := congrArg List.tail hScan
      simpa only [hForm,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
    exact False.elim (phase8_one_base_two_thirteen_impossible
      (aligned C 0 0) H hMC.image_bounded hExact)
  · have hSA : Terminal16State (A++[10]) 6 :=
      terminal16_normal_step (A++[10]) 0 6
        (by simpa only [hW7,hX7,List.cons_append] using hState)
        (by decide) (by decide)
    have hMA : AlignedPaddedState A (5::4::13::(H++[16])) 0 0 0 4 8 1 := by
      simpa only [hR7] using hM7
    obtain ⟨x8,B,r8,k8,hW8,hx8,hr8,hk8,hC8,hM8⟩ :=
      aligned_padded_normal_step A (4::13::(H++[16]))
        0 0 0 4 8 1 1 hMA (by simp) (by decide) (by decide)
    have hEighth : (x8=10 ∧ r8=1) ∨ (x8=15 ∧ r8=0) := by omega
    rcases hEighth with ⟨hX8,hR8⟩ | ⟨hX8,hR8⟩
    · have hSB : Terminal16State (B++[10]) 4 :=
        terminal16_normal_step (B++[10]) 6 10
          (by simpa only [hW8,hX8,List.cons_append] using hSA)
          (by decide) (by decide)
      have hMB : AlignedPaddedState B (4::13::(H++[16])) 1 0 0 1 8 1 := by
        simpa only [hR8] using hM8
      obtain ⟨x9,C,r9,k9,hW9,hx9,hr9,hk9,hC9,hM9⟩ :=
        aligned_padded_normal_step B (13::(H++[16]))
          1 0 0 1 8 1 3 hMB (by simp) (by decide) (by decide)
      have hUpper : x9≤14 := by
        have hh := (terminal16_head_bounds (B++[10]) 4 hSB).2
        simpa only [hW9,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      have hX9 : x9=11 := by omega
      have hR9 : r9=0 := by omega
      have hSC : Terminal16State (C++[10]) 7 :=
        terminal16_normal_step (C++[10]) 4 11
          (by simpa only [hW9,hX9,List.cons_append] using hSB)
          (by decide) (by decide)
      have hMC : AlignedPaddedState C (13::(H++[16])) 1 0 0 3 8 0 := by
        simpa only [hR9] using hM9
      have hCReverse : exitCarry C.reverse 0=0 := hMC.source_reverse
      have hForm : aligned B 1 0=3::aligned C 1 0 := by
        simp only [hW9,hX9,aligned_cons,hCReverse,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hImageBit : exitCarry (aligned C 1 0).reverse 0≤1 :=
        exit_bound _ 0 (by decide)
          (fun z hz => hMC.image_bounded z (List.mem_reverse.mp hz))
      obtain ⟨i,p,hi,hBalance,hScan⟩ := hMB.scan
      have hDiv : (3+i)/10=0 := by omega
      have hMod : (3+exitCarry (aligned C 1 0).reverse 0)%10=
          3+exitCarry (aligned C 1 0).reverse 0 := by omega
      have hExact : paddedScan (aligned C 1 0) 0 0
          (3+exitCarry (aligned C 1 0).reverse 0) 8=13::(H++[16]) := by
        have hh := congrArg List.tail hScan
        simpa only [hForm,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
      obtain ⟨Z,hNine,hResidual⟩ :=
        phase8_low_one_state_seven_thirteen_cut C H
          hMC.source_bounded hMC.image_bounded hSC hCReverse hExact
      refine ⟨Z,?_,hResidual⟩
      simp only [hW7,hX7,hW8,hX8,hW9,hX9,hNine,List.cons_append,List.nil_append]
    · have hSB : Terminal16State (B++[10]) 9 :=
        terminal16_normal_step (B++[10]) 6 15
          (by simpa only [hW8,hX8,List.cons_append] using hSA)
          (by decide) (by decide)
      have hMB : AlignedPaddedState B (4::13::(H++[16])) 1 0 0 1 8 0 := by
        simpa only [hR8] using hM8
      obtain ⟨x9,C,r9,k9,hW9,hx9,hr9,hk9,hC9,hM9⟩ :=
        aligned_padded_normal_step B (13::(H++[16]))
          1 0 0 1 8 0 3 hMB (by simp) (by decide) (by decide)
      have hLower : 9≤x9+1 := by
        have hh := (terminal16_head_bounds (B++[10]) 9 hSB).1
        simpa only [hW9,List.cons_append,List.headD_cons] using hh
      omega

theorem phase8_q9_four_thirteen_complete_cut
    (V H : List Nat)
    (hV : bounded V)
    (hImage : bounded (aligned V 0 0))
    (hState : Terminal16State (V++[10]) 7)
    (hReverse : exitCarry V.reverse 0=1)
    (hMap : paddedScan (aligned V 0 0) 1 0
      (7+exitCarry (aligned V 0 0).reverse 0) 8=
      q9FourThirteenPrefix++(H++[16])) :
    ∃ Z, V=phase8FourThirteenSourcePrefix++Z ∧
      PhaseEightFourThirteenResidual Z H := by
  have hAligned : AlignedPaddedState V
      (11::4::7::13::14::9::6::5::4::13::(H++[16])) 0 0 0 8 8 1 :=
    { source_bounded := hV
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,7+exitCarry (aligned V 0 0).reverse 0,by decide,
        by omega,by simpa only [q9FourThirteenPrefix,List.cons_append,List.nil_append] using hMap⟩ }
  obtain ⟨T,hVWord,hTState,hTMap⟩ :=
    phase8_prefix_eight_first_six V (4::13::(H++[16])) (by simp) hState hAligned
  obtain ⟨Z,hTWord,hResidual⟩ :=
    phase8_four_thirteen_last_four T H hTState hTMap
  refine ⟨Z,?_,hResidual⟩
  simp only [phase8FourThirteenSourcePrefix,hVWord,hTWord,
    List.cons_append,List.nil_append]

end B581Row107PhaseEightFourThirteen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightFourThirteen.phase8_four_thirteen_last_four
#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightFourThirteen.phase8_q9_four_thirteen_complete_cut
