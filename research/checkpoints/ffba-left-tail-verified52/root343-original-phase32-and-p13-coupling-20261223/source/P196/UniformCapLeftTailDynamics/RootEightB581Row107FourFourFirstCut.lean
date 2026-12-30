import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightNineZeroCut
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTenFifteenSixteenCut
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseTwelveFourMidSecond

/-! The Q9D head4 / following Q11 head4 branch forces phase8 source13
and phase10 source11, then the exact phase8 target16 cut. The apparent
target15 branch conflicts with the same phase12 positive target ports.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightNineZeroCut B581Row107PhaseTenFifteenSixteenCut
open B581Row107PhaseTwelveFourMidSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourFourFirstCut

theorem phase8_phase10_phase12_four_four_first_cut
    (T A D R : List Nat)
    (hTState : Terminal16State (T++[10]) 4)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 5 8 1)
    (hAState : Terminal16State (A++[16,16]) 5)
    (hAMap : AlignedPaddedState A ((4::D)++[10]) 0 1 1 1 4 1)
    (hUState : Terminal16State ((4::D)++[10,13]) 1)
    (hUMap : AlignedPaddedState (4::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R) (hRImage : bounded (aligned R 0 0))
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1) :
    ∃ F E, T=13::F ∧ A=11::E ∧
      Terminal16State (F++[10]) 9 ∧
      AlignedPaddedState F (E++[16]) 1 0 0 6 8 0 ∧
      PhaseEightNineZeroSixteenData F E ∧
      Terminal16State (E++[16,16]) 6 ∧
      AlignedPaddedState E (D++[10]) 1 1 1 3 4 1 ∧
      Terminal16State (D++[10,13]) 3 := by
  have hPadNe : ∀ (W : List Nat) (t : Nat), W++[t]≠[] := by
    intro W t hn
    have hh := congrArg List.length hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hh
    omega
  have hFirstA : AlignedPaddedState A (4::(D++[10])) 0 1 1 1 4 1 := by
    simpa only [List.cons_append] using hAMap
  obtain ⟨a,E,sA,kA,hAword,ha,hsA,hkA,hCellA,hNextA⟩ :=
    aligned_padded_normal_step A (D++[10]) 0 1 1 1 4 1 3
      hFirstA (hPadNe D 10) (by decide) (by decide)
  have haUpper : a≤15 := by
    have hh := (terminal16_head_bounds (A++[16,16]) 5 hAState).2
    simpa only [hAword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have haEleven : a=11 := by omega
  have hsAOne : sA=1 := by omega
  have hAEleven : A=11::E := by simpa only [haEleven] using hAword
  have hEState : Terminal16State (E++[16,16]) 6 :=
    terminal16_normal_step (E++[16,16]) 5 11
      (by simpa only [hAEleven,List.cons_append] using hAState)
      (by decide) (by decide)
  have hEMap : AlignedPaddedState E (D++[10]) 1 1 1 3 4 1 := by
    simpa only [hsAOne] using hNextA
  have hFirstT : AlignedPaddedState T (11::(E++[16])) 0 0 0 5 8 1 := by
    simpa only [hAEleven,List.cons_append] using hTMap
  obtain ⟨t,F,sT,kT,hTword,ht,hsT,hkT,hCellT,hNextT⟩ :=
    aligned_padded_normal_step T (E++[16]) 0 0 0 5 8 1 6
      hFirstT (hPadNe E 16) (by decide) (by decide)
  have htUpper : t≤14 := by
    have hh := (terminal16_head_bounds (T++[10]) 4 hTState).2
    simpa only [hTword,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
  have htThirteen : t=13 := by omega
  have hsTZero : sT=0 := by omega
  have hTThirteen : T=13::F := by simpa only [htThirteen] using hTword
  have hFState : Terminal16State (F++[10]) 9 :=
    terminal16_normal_step (F++[10]) 4 13
      (by simpa only [hTThirteen,List.cons_append] using hTState)
      (by decide) (by decide)
  have hFMap : AlignedPaddedState F (E++[16]) 1 0 0 6 8 0 := by
    simpa only [hsTZero] using hNextT
  have hFImage : aligned T 0 0=6::aligned F 1 0 := by
    simp only [hTThirteen,aligned_cons,hFMap.source_reverse,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hFBit : exitCarry (aligned F 1 0).reverse 0≤1 :=
    exit_bound _ 0 (by decide)
      (fun z hz => hFMap.image_bounded z (List.mem_reverse.mp hz))
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hTMap.scan
  have hDiv : (6+i)/10=0 := by omega
  have hMod : (6+exitCarry (aligned F 1 0).reverse 0)%10=
      6+exitCarry (aligned F 1 0).reverse 0 := by omega
  have hFExact : paddedScan (aligned F 1 0) 0 0
      (6+exitCarry (aligned F 1 0).reverse 0) 8=E++[16] := by
    have hh := congrArg List.tail hScan
    simpa only [hFImage,padded_scan_cons,hAEleven,List.cons_append,
      List.tail_cons,hDiv,hMod] using hh
  have hEne : E≠[] := by
    intro hn
    have hExcess : Terminal16State ((6+10)::[16]) 6 := by
      simpa only [hn,List.nil_append,Nat.reduceAdd] using hEState
    have hBound : bounded ([16] : List Nat) := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      subst z
      decide
    exact terminal16_excess_reverse_impossible [16] 6 hExcess hBound (by rfl)
  have hDState : Terminal16State (D++[10,13]) 3 :=
    terminal16_normal_step (D++[10,13]) 1 4
      (by simpa only [List.cons_append] using hUState)
      (by decide) (by decide)
  rcases phase8_state_nine_zero_fifteen_or_sixteen F E
    hFState hFMap hFExact hEne with hFifteen | hSixteen
  · cases E with
    | nil => exact False.elim (hEne rfl)
    | cons e C =>
      have he : e=15 := by simpa only [List.headD_cons] using hFifteen
      have hE15 : AlignedPaddedState (15::C) (D++[10]) 1 1 1 3 4 1 := by
        simpa only [he] using hEMap
      obtain ⟨d,J,hDword,hdValue,hCMap,hCExact⟩ :=
        phase10_fifteen_sixteen_complete_cut 15 C D (Or.inl rfl) hE15
      have hCBit : exitCarry C.reverse 1≤1 := hCMap.source_reverse_bit
      have hd5 : 5≤d := by omega
      have hd6 : d≤6 := by omega
      have hU4d : AlignedPaddedState (4::d::J) (R++[4]) 0 1 0 6 2 0 := by
        simpa only [hDword] using hUMap
      obtain ⟨P,hRword,hLower,_,_⟩ :=
        phase12_four_mid_second_prefix d J R hd5 (by omega)
          hU4d hR hRImage hRReverse hRImageReverse
      have hJ : bounded J := fun z hz => hU4d.source_bounded z
        (List.mem_cons_of_mem 4 (List.mem_cons_of_mem d hz))
      have hJBit : exitCarry J.reverse 1≤1 :=
        exit_bound J.reverse 1 (by decide)
          (fun z hz => hJ z (List.mem_reverse.mp hz))
      omega
  · exact ⟨F,E,hTThirteen,hAEleven,hFState,hFMap,hSixteen,
      hEState,hEMap,hDState⟩

end B581Row107FourFourFirstCut
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107FourFourFirstCut.phase8_phase10_phase12_four_four_first_cut
