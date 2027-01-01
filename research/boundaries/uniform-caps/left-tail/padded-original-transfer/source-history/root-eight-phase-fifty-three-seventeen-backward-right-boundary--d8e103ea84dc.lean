import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenPairedRightBoundary
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenEarlierPrefix

/-! Backward right-boundary coupling for the SAME head17 trace.
The existing aligned padded normal-step theorem is applied to the
complete reflected56 and54 maps. The earlier full52 terminal10 boundary
supplies the reflected state5 with its literal marker15. Only three
correlated D55/C53 right-end rows remain. The last15 excess row is kept,
and the original F59-last15 implication still supplies E57-last12.
Both whole input records, actual image carries and full tails remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiftyThreeSeventeenFollowingPositive PhaseFiftyThreeSeventeenLateRecurrence
open PhaseFiftyThreeSeventeenHeadSeventeenCollar PhaseFiftyThreeSeventeenEarlierPrefix
open PhaseFiftyThreeSeventeenReflectedTailChain PhaseFiftyThreeSeventeenPairedRightBoundary
open PaddedScanReflection PaddedTenReflectedBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenBackwardRightBoundary

private theorem reflected56_rows (d s k r : Nat)
    (hd : d≤12) (hs : s≤1) (hk : k≤1) (hr : r≤1)
    (heq : 2*d+s=8+9*k+20*r) :
    r=0 ∧ ((d=4 ∧ s=0) ∨ (d=8 ∧ s=1)) := by
  have hrZero : r=0 := by omega
  constructor
  · exact hrZero
  · rw [hrZero] at heq
    have hCases : k=0 ∨ k=1 := by omega
    rcases hCases with hkZero | hkOne
    · left
      omega
    · right
      omega

private theorem reflected54_rows (d s c v k : Nat)
    (hRows : (d=4 ∧ s=0) ∨ (d=8 ∧ s=1))
    (hc : c≤15) (hv : v≤1) (hk : k≤1)
    (heq : 2*c+1+v=d-2+9*k+20) :
    (d=4 ∧ s=0 ∧ c=10 ∧ v=1) ∨
    (d=4 ∧ s=0 ∧ c=15 ∧ v=0) ∨
    (d=8 ∧ s=1 ∧ c=12 ∧ v=1) := by
  rcases hRows with hFour | hEight
  · have hCases : k=0 ∨ k=1 := by omega
    rcases hCases with hkZero | hkOne
    · left
      omega
    · right
      left
      omega
  · right
    right
    omega

structure SeventeenBackwardRightBoundaryData
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat)
    (last57 last63 : Nat) (P T X : List Nat)
    (d c x : Nat) (U V W : List Nat) : Prop where
  earlier : SeventeenPairedRightBoundaryData Q C D E F K R A B a f J H last57 last63 P T
  phase51 : SeventeenPhase51PrefixData Q C X
  boundary52 : AlignedElevenTerminalTenRightData X C 7 x W
  reverse_word55 : D.reverse=d::U
  word55 : D=U.reverse++[d]
  bounded55_prefix : bounded U
  nonempty55_prefix : U≠[]
  forward55_tail : exitCarry D 0=0
  right_state55 : Terminal16State (D.reverse++[14]) 2
  right_state55_four : d=4 → Terminal16State (U++[14]) 2
  right_state55_eight : d=8 → Terminal16State (U++[14]) 6
  reverse_word53 : C.reverse=c::V
  word53 : C=V.reverse++[c]
  bounded53_prefix : bounded V
  right_state53 : Terminal16State (C.reverse++[15]) 5
  right_state53_ten : c=10 → Terminal16State (V++[15]) 5
  right_state53_twelve : c=12 → Terminal16State (V++[15]) 7
  full_reverse54 : paddedScan (aligned C 1 1).reverse 0 1
    (2+exitCarry (aligned C 1 1) 1) 5=D.reverse
  full_reverse56 : paddedScan (aligned D 0 0).reverse 0 1
    (8+exitCarry (aligned D 0 0) 1) 8=16::E.reverse
  full_image54 : (aligned C 1 1).reverse=
    ((c+1)%10+(c+exitCarry V.reverse 1)%10)::aligned V 1 1
  full_image56 : (aligned D 0 0).reverse=
    (d%10+(d+exitCarry U.reverse 0)%10)::aligned U 0 0
  bounded54_prefix_image : bounded (aligned V 1 1)
  bounded56_prefix_image : bounded (aligned U 0 0)
  full_tail54 : paddedScan (aligned V 1 1)
    (((c+1)%10+(c+exitCarry V.reverse 1)%10)/10) 1
    (((c+1)%10+(c+exitCarry V.reverse 1)%10+
      exitCarry (aligned V 1 1).reverse 1)%10) 5=U
  full_tail56 : paddedScan (aligned U 0 0)
    ((d%10+(d+exitCarry U.reverse 0)%10)/10) 1
    ((d%10+(d+exitCarry U.reverse 0)%10+
      exitCarry (aligned U 0 0).reverse 1)%10) 8=E.reverse
  step54 : AlignedPaddedState V U 1 1 1 (d-2) 5 (exitCarry V.reverse 1)
  step56 : AlignedPaddedState U E.reverse 0 0 1 8 8 (exitCarry U.reverse 0)
  rows :
    (d=4 ∧ exitCarry U.reverse 0=0 ∧ c=10 ∧ exitCarry V.reverse 1=1) ∨
    (d=4 ∧ exitCarry U.reverse 0=0 ∧ c=15 ∧ exitCarry V.reverse 1=0) ∨
    (d=8 ∧ exitCarry U.reverse 0=1 ∧ c=12 ∧ exitCarry V.reverse 1=1)
  excess15_word57 : f=15 → E.reverse=12::P
  excess15_prefix57_zero : f=15 → exitCarry P.reverse 1=0
  excess15_prefix57_state : f=15 → Terminal16State (P++[17]) 4

theorem phase53_head17_backward_right_boundaries
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat) (last57 last63 : Nat) (P T X : List Nat)
    (h : SeventeenPairedRightBoundaryData Q C D E F K R A B a f J H last57 last63 P T)
    (h51 : SeventeenPhase51PrefixData Q C X) :
    ∃ d c x U V W, SeventeenBackwardRightBoundaryData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W := by
  have h17 : SeventeenHeadSeventeenData Q C D E F K R A B := h.earlier.earlier
  obtain ⟨x,W,h52⟩ := aligned_eleven_terminal_ten_reflected_boundary X C 7
    h51.bounded51 h51.image52_bounded h51.nonempty51 h51.forward51 h51.residual52
  have hCState : Terminal16State (C.reverse++[15]) 5 := by
    simpa only [Nat.reduceAdd] using h52.reflected_state (by decide)
  have hDState : Terminal16State (D.reverse++[14]) 2 := by
    simpa only [Nat.reduceAdd] using
      padded_scan_reflected_terminal_state (aligned C 1 1) D 1 0 5 2
        h17.earlier.image54_bounded (by decide) (by decide) (by decide) h17.earlier.residual54
  have hFull54 : paddedScan (aligned C 1 1).reverse 0 1
      (2+exitCarry (aligned C 1 1) 1) 5=D.reverse := by
    have hh := congrArg List.reverse h17.earlier.residual54
    rw [padded_scan_reverse_carry_shift] at hh
    exact hh
  have hMap56 : paddedScan (aligned D 0 0) 1 0
      (8+exitCarry (aligned D 0 0).reverse 0) 8=E++[16] := by
    simpa only [Nat.reduceAdd] using h17.earlier.residual56
  have hFull56 : paddedScan (aligned D 0 0).reverse 0 1
      (8+exitCarry (aligned D 0 0) 1) 8=16::E.reverse := by
    have hh := congrArg List.reverse hMap56
    rw [padded_scan_reverse_carry_shift] at hh
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append] using hh
  have hEReverseNe : E.reverse≠[] := by
    intro hz
    have hh := congrArg List.reverse hz
    have he : E=[] := by simpa only [List.reverse_reverse,List.reverse_nil] using hh
    exact h.boundary58.source_nonempty he
  let r := exitCarry D 0
  have hr : r≤1 := exit_bound D 0 (by decide) h17.earlier.first_bounded
  have hAlignedD : bounded (aligned D.reverse 0 0) := by
    intro y hy
    apply h17.earlier.image56_bounded y
    apply List.mem_reverse.mp
    simpa only [aligned_reverse_exact] using hy
  have hNormal56 : AlignedPaddedState D.reverse (16::E.reverse) 0 0 1 8 8 r := by
    refine
      { source_bounded := fun y hy => h17.earlier.first_bounded y (List.mem_reverse.mp hy)
        image_bounded := hAlignedD
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := ?_
        source_reverse_bit := hr
        scan := ?_ }
    · simpa only [List.reverse_reverse] using (rfl : exitCarry D 0=r)
    · refine ⟨0,8+exitCarry (aligned D.reverse 0 0).reverse 1,by decide,by omega,?_⟩
      simpa only [aligned_reverse_exact,List.reverse_reverse] using hFull56
  obtain ⟨d,U,s,k,hDWord,hdBound,hs,hk,hEqD,hStepD⟩ :=
    aligned_padded_normal_step D.reverse E.reverse 0 0 1 8 8 r 8
      hNormal56 hEReverseNe (by decide) (by decide)
  have hdUpper : d≤12 := by
    have hh := (terminal16_head_bounds (D.reverse++[14]) 2 hDState).2
    simpa only [hDWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hDRows := reflected56_rows d s k r hdUpper hs hk hr
    (by simpa only [Nat.add_zero] using hEqD)
  have hrZero : r=0 := hDRows.1
  have hRowsD : (d=4 ∧ s=0) ∨ (d=8 ∧ s=1) := hDRows.2
  have hUPort : exitCarry U.reverse 0=s := hStepD.source_reverse
  have hUBound : bounded U := hStepD.source_bounded
  have hUImage : bounded (aligned U 0 0) := by
    simpa only [hrZero] using hStepD.image_bounded
  have hdLower : 4≤d := by rcases hRowsD with hh|hh <;> omega
  have hdEight : d≤8 := by rcases hRowsD with hh|hh <;> omega
  have hdQuot : d/10=0 := Nat.div_eq_of_lt (by omega)
  have hUNe : U≠[] := by
    intro hz
    have hh : exitCarry D.reverse 0=1 := h17.earlier.first_port.symm
    simp only [hDWord,hz,exitCarry,Nat.add_zero,hdQuot] at hh <;> omega
  have hAlignedC : bounded (aligned C.reverse 1 1) := by
    intro y hy
    apply h17.earlier.image54_bounded y
    apply List.mem_reverse.mp
    simpa only [aligned_reverse_exact] using hy
  have hDHead : 2+(d-2)=d := by omega
  have hNormal54 : AlignedPaddedState C.reverse ((2+(d-2))::U) 1 1 1 2 5 1 := by
    refine
      { source_bounded := fun y hy => h17.earlier.earlier.bounded_tail y (List.mem_reverse.mp hy)
        image_bounded := hAlignedC
        low_bit := by decide
        high_bit := by decide
        reflected_bit := by decide
        source_reverse := ?_
        source_reverse_bit := by decide
        scan := ?_ }
    · simpa only [List.reverse_reverse] using h17.earlier.earlier.forward_tail
    · refine ⟨0,2+exitCarry (aligned C.reverse 1 1).reverse 1,by decide,by omega,?_⟩
      simpa only [hDHead,hDWord,aligned_reverse_exact,List.reverse_reverse] using hFull54
  obtain ⟨c,V,v,kC,hCWord,hcBound,hv,hkC,hEqC,hStepC⟩ :=
    aligned_padded_normal_step C.reverse U 1 1 1 2 5 1 (d-2)
      hNormal54 hUNe (by omega) (by omega)
  have hcUpper : c≤15 := by
    have hh := (terminal16_head_bounds (C.reverse++[15]) 5 hCState).2
    simpa only [hCWord,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have hRows := reflected54_rows d s c v kC hRowsD hcUpper hv hkC
    (by simpa only [Nat.reduceMul] using hEqC)
  have hVPort : exitCarry V.reverse 1=v := hStepC.source_reverse
  have hVBound : bounded V := hStepC.source_bounded
  have hVImage : bounded (aligned V 1 1) := hStepC.image_bounded
  have hcLower : 10≤c := by
    rcases hRows with hh|hh|hh <;> omega
  have hcQuot : (c+1)/10=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hImageD : (aligned D 0 0).reverse=
      (d%10+(d+exitCarry U.reverse 0)%10)::aligned U 0 0 := by
    simp only [aligned_reverse_exact,hDWord,aligned_cons,Nat.add_zero,hdQuot]
  have hImageC : (aligned C 1 1).reverse=
      ((c+1)%10+(c+exitCarry V.reverse 1)%10)::aligned V 1 1 := by
    simp only [aligned_reverse_exact,hCWord,aligned_cons,hcQuot]
  have hTail56 : paddedScan (aligned U 0 0)
      ((d%10+(d+exitCarry U.reverse 0)%10)/10) 1
      ((d%10+(d+exitCarry U.reverse 0)%10+
        exitCarry (aligned U 0 0).reverse 1)%10) 8=E.reverse := by
    have hh := congrArg List.tail hFull56
    rw [hImageD,padded_scan_cons] at hh
    simpa only [List.tail_cons,Nat.add_zero] using hh
  have hTail54 : paddedScan (aligned V 1 1)
      (((c+1)%10+(c+exitCarry V.reverse 1)%10)/10) 1
      (((c+1)%10+(c+exitCarry V.reverse 1)%10+
        exitCarry (aligned V 1 1).reverse 1)%10) 5=U := by
    have hh := congrArg List.tail hFull54
    rw [hImageC,padded_scan_cons,hDWord] at hh
    simpa only [List.tail_cons,Nat.add_zero] using hh
  have hDBack : D=U.reverse++[d] := by
    simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hDWord
  have hCBack : C=V.reverse++[c] := by
    simpa only [List.reverse_reverse,List.reverse_cons] using congrArg List.reverse hCWord
  have hDStateFour : d=4 → Terminal16State (U++[14]) 2 := by
    intro hd
    have hh := terminal16_normal_step (U++[14]) 2 4
      (by simpa only [hDWord,hd,List.cons_append] using hDState) (by decide) (by decide)
    exact hh
  have hDStateEight : d=8 → Terminal16State (U++[14]) 6 := by
    intro hd
    have hh := terminal16_normal_step (U++[14]) 2 8
      (by simpa only [hDWord,hd,List.cons_append] using hDState) (by decide) (by decide)
    exact hh
  have hCStateTen : c=10 → Terminal16State (V++[15]) 5 := by
    intro hc
    have hh := terminal16_normal_step (V++[15]) 5 10
      (by simpa only [hCWord,hc,List.cons_append] using hCState) (by decide) (by decide)
    exact hh
  have hCStateTwelve : c=12 → Terminal16State (V++[15]) 7 := by
    intro hc
    have hh := terminal16_normal_step (V++[15]) 5 12
      (by simpa only [hCWord,hc,List.cons_append] using hCState) (by decide) (by decide)
    exact hh
  have hFifteenWord : f=15 → E.reverse=12::P := by
    intro hf
    simpa only [h.excess15_predecessor hf] using h.boundary58.reverse_word
  have hFifteenPort : f=15 → exitCarry P.reverse 1=0 := by
    intro hf
    have hLast := h.excess15_predecessor hf
    rcases h.boundary58.rows with hh|hh
    · exact hh.2
    · omega
  refine ⟨d,c,x,U,V,W,?_⟩
  exact
    { earlier := h
      phase51 := h51
      boundary52 := h52
      reverse_word55 := hDWord
      word55 := hDBack
      bounded55_prefix := hUBound
      nonempty55_prefix := hUNe
      forward55_tail := hrZero
      right_state55 := hDState
      right_state55_four := hDStateFour
      right_state55_eight := hDStateEight
      reverse_word53 := hCWord
      word53 := hCBack
      bounded53_prefix := hVBound
      right_state53 := hCState
      right_state53_ten := hCStateTen
      right_state53_twelve := hCStateTwelve
      full_reverse54 := hFull54
      full_reverse56 := hFull56
      full_image54 := hImageC
      full_image56 := hImageD
      bounded54_prefix_image := hVImage
      bounded56_prefix_image := hUImage
      full_tail54 := hTail54
      full_tail56 := hTail56
      step54 := by simpa only [hVPort] using hStepC
      step56 := by simpa only [hrZero,hUPort] using hStepD
      rows := by simpa only [hUPort,hVPort] using hRows
      excess15_word57 := hFifteenWord
      excess15_prefix57_zero := hFifteenPort
      excess15_prefix57_state := fun hf => h.right_state57_prefix_twelve (h.excess15_predecessor hf) }

theorem phase53_head17_backward_right_from_trace
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (a f : Nat) (J H : List Nat) (last57 last63 : Nat) (P T : List Nat)
    (h : SeventeenPairedRightBoundaryData Q C D E F K R A B a f J H last57 last63 P T) :
    ∃ X d c x U V W, SeventeenBackwardRightBoundaryData Q C D E F K R A B
      a f J H last57 last63 P T X d c x U V W := by
  have h17 : SeventeenHeadSeventeenData Q C D E F K R A B := h.earlier.earlier
  obtain ⟨X,h51⟩ := phase53_seventeen_phase51_complete_prefix Q C
    h17.earlier.earlier.returning h17.earlier.earlier.sixty h17.earlier.earlier.word53
  obtain ⟨d,c,x,U,V,W,hh⟩ := phase53_head17_backward_right_boundaries Q C D E F K R A B
    a f J H last57 last63 P T X h h51
  exact ⟨X,d,c,x,U,V,W,hh⟩

#print axioms phase53_head17_backward_right_boundaries
#print axioms phase53_head17_backward_right_from_trace
end PhaseFiftyThreeSeventeenBackwardRightBoundary
end UniformCapLeftTailDynamics
