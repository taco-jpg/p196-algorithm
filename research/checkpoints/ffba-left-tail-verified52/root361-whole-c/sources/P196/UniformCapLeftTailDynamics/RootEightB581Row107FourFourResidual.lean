import P196.UniformCapLeftTailDynamics.RootEightB581Row107FourFourFirstCut
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Complete strictly later SAME-word residuals for the Q9D head4 /
following Q11 head4 case. The source prefixes13,9 and11,16 and target
prefixes4,7 and14,14 are retained with all three exact residual maps.
The phase8 zero-pad/image1 map remains literal, without a natural
replacement for its negative initial balance.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open BackwardResidualCarryCompatibility B581Row107FourFourFirstCut
open B581Row107PhaseTenFifteenSixteenCut B581Row107PhaseTwelveFourMidSecond
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107FourFourResidual

structure FourFourResidualData (T A D R : List Nat) : Prop where
  tail_data :
    ∃ F C J P, T=13::9::F ∧ A=11::16::C ∧ D=7::J ∧ R=14::14::P ∧
      bounded F ∧ bounded (aligned F 1 0) ∧
      Terminal16State (F++[10]) 0 ∧ exitCarry F.reverse 0=0 ∧
      exitCarry (aligned F 1 0).reverse 0=1 ∧
      paddedScan (aligned F 1 0) 0 0 0 8=C++[16] ∧
      Terminal16State (16::(C++[16,16])) 6 ∧
      AlignedPaddedState C (J++[10]) 1 1 1 4 4 0 ∧
      paddedScan (aligned C 1 1) 1 1
        (3+exitCarry (aligned C 1 1).reverse 1) 4=J++[10] ∧
      Terminal16State (J++[10,13]) 4 ∧
      AlignedPaddedState J (P++[4]) 0 1 0 6 2 1 ∧
      paddedScan (aligned J 0 1) 1 0
        (5+exitCarry (aligned J 0 1).reverse 0) 2=P++[4] ∧
      Terminal16State (P++[4,10]) 6 ∧ bounded P ∧ bounded (aligned P 1 0) ∧
      1≤exitCarry P.reverse 0+exitCarry (aligned P 1 0).reverse 0

theorem phase8_phase10_phase12_four_four_residual
    (T A D R : List Nat)
    (hTState : Terminal16State (T++[10]) 4)
    (hTMap : AlignedPaddedState T (A++[16]) 0 0 0 5 8 1)
    (hAState : Terminal16State (A++[16,16]) 5)
    (hAMap : AlignedPaddedState A ((4::D)++[10]) 0 1 1 1 4 1)
    (hUState : Terminal16State ((4::D)++[10,13]) 1)
    (hUMap : AlignedPaddedState (4::D) (R++[4]) 0 1 0 6 2 0)
    (hR : bounded R) (hRImage : bounded (aligned R 0 0))
    (hRState : Terminal16State (R++[4,10]) 6)
    (hRReverse : exitCarry R.reverse 0=1)
    (hRImageReverse : exitCarry (aligned R 0 0).reverse 0=1) :
    FourFourResidualData T A D R := by
  obtain ⟨F,E,hT13,hA11,hFState,hFMap,hSixteen,hEState,hEMap,hDState⟩ :=
    phase8_phase10_phase12_four_four_first_cut T A D R
      hTState hTMap hAState hAMap hUState hUMap
      hR hRImage hRReverse hRImageReverse
  obtain ⟨L,C,hFword,hEword,hL,hLImage,hLState,hLReverse,hLImageReverse,hLScan⟩ :=
    hSixteen.tail_data
  have hC : bounded C := fun z hz => hEMap.source_bounded z
    (by rw [hEword]; exact List.mem_cons_of_mem 16 hz)
  have hCBit : exitCarry C.reverse 1≤1 :=
    exit_bound C.reverse 1 (by decide)
      (fun z hz => hC z (List.mem_reverse.mp hz))
  have hCMarker : Terminal16State (16::(C++[16,16])) 6 := by
    simpa only [hEword,List.cons_append] using hEState
  have hCReverse : exitCarry C.reverse 1=0 := by
    by_cases hZero : exitCarry C.reverse 1=0
    · exact hZero
    · have hOne : exitCarry C.reverse 1=1 := by omega
      have hTail : bounded (C++[16,16]) := by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hC z hz
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with rfl | rfl <;> decide
      have hTailReverse : exitCarry (C++[16,16]).reverse 1=1 :=
        (terminal_sixteen_sixteen_reverse_one C).trans hOne
      exact False.elim
        (terminal16_excess_reverse_impossible (C++[16,16]) 6
          hCMarker hTail hTailReverse)
  have hE16 : AlignedPaddedState (16::C) (D++[10]) 1 1 1 3 4 1 := by
    simpa only [hEword] using hEMap
  obtain ⟨d,J,hDword,hdValue,hCNext,hCExact⟩ :=
    phase10_fifteen_sixteen_complete_cut 16 C D (Or.inr rfl) hE16
  have hdSeven : d=7 := by omega
  have hDSeven : D=7::J := by simpa only [hdSeven] using hDword
  have hCMapFour : AlignedPaddedState C (J++[10]) 1 1 1 4 4 0 := by
    simpa only [hdSeven,hCReverse,Nat.reduceSub] using hCNext
  have hCScan : paddedScan (aligned C 1 1) 1 1
      (3+exitCarry (aligned C 1 1).reverse 1) 4=J++[10] := by
    simpa only [hCReverse,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] using hCExact
  have hJState : Terminal16State (J++[10,13]) 4 :=
    terminal16_normal_step (J++[10,13]) 3 7
      (by simpa only [hDSeven,List.cons_append] using hDState)
      (by decide) (by decide)
  have hU47 : AlignedPaddedState (4::7::J) (R++[4]) 0 1 0 6 2 0 := by
    simpa only [hDSeven] using hUMap
  obtain ⟨P,hRword,hNextLower,hTargetTailReverse,hTargetTailImageReverse⟩ :=
    phase12_four_mid_second_prefix 7 J R (by decide) (by decide)
      hU47 hR hRImage hRReverse hRImageReverse
  have hJ : bounded J := fun z hz => hU47.source_bounded z
    (List.mem_cons_of_mem 4 (List.mem_cons_of_mem 7 hz))
  have hJBit : exitCarry J.reverse 1≤1 :=
    exit_bound J.reverse 1 (by decide)
      (fun z hz => hJ z (List.mem_reverse.mp hz))
  have hJReverse : exitCarry J.reverse 1=1 := by omega
  have hR14 : R=14::14::P := by
    simpa only [hJReverse,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub] using hRword
  have hTargetTail : exitCarry (14::P).reverse 0=1 := by
    simpa only [hJReverse,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
      using hTargetTailReverse
  have hTargetImageTail : exitCarry (aligned (14::P) 1 0).reverse 0=1 := by
    simpa only [hJReverse,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
      using hTargetTailImageReverse
  let G := aligned J 0 1
  have hImage : aligned (4::7::J) 0 1=8::15::G := by
    simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hJReverse,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,G]
  have hG : bounded G := fun z hz => hU47.image_bounded z
    (by rw [hImage]; exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem 15 hz))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun z hz => hG z (List.mem_reverse.mp hz))
  obtain ⟨i,p,hi,hBalance,hScan⟩ := hU47.scan
  have hFirstDiv : (8+i)/10=0 := by omega
  have hLastPad : (15+exitCarry G.reverse 0)%10=5+exitCarry G.reverse 0 := by
    change (15+u)%10=5+u
    omega
  have hJScan : paddedScan (aligned J 0 1) 1 0
      (5+exitCarry (aligned J 0 1).reverse 0) 2=P++[4] := by
    have hh := congrArg (fun W : List Nat => W.tail.tail) hScan
    simpa only [hImage,padded_scan_cons,hFirstDiv,hLastPad,hR14,
      List.cons_append,List.tail_cons,Nat.add_zero,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,G] using hh
  have hJMap : AlignedPaddedState J (P++[4]) 0 1 0 6 2 1 :=
    { source_bounded := hJ
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hJReverse
      source_reverse_bit := by decide
      scan := ⟨1,5+exitCarry (aligned J 0 1).reverse 0,
        by decide,by omega,hJScan⟩ }
  have hRNextState : Terminal16State (14::(P++[4,10])) 8 :=
    terminal16_normal_step (14::(P++[4,10])) 6 14
      (by simpa only [hR14,List.cons_append] using hRState)
      (by decide) (by decide)
  have hPState : Terminal16State (P++[4,10]) 6 :=
    terminal16_normal_step (P++[4,10]) 8 14 hRNextState (by decide) (by decide)
  have hP : bounded P := fun z hz => hR z
    (by rw [hR14]; exact List.mem_cons_of_mem 14 (List.mem_cons_of_mem 14 hz))
  have hRImageWord : aligned R 0 0=9::aligned (14::P) 1 0 := by
    rw [hR14,aligned_cons,hTargetTail]
    simp only [Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hTailImage : bounded (aligned (14::P) 1 0) := fun z hz => hRImage z
    (by rw [hRImageWord]; exact List.mem_cons_of_mem 9 hz)
  let t := exitCarry P.reverse 0
  have ht : t≤1 := exit_bound P.reverse 0 (by decide)
    (fun z hz => hP z (List.mem_reverse.mp hz))
  let H := aligned P 1 0
  have hFourteenMod : (14+exitCarry P.reverse 0)%10=4+t := by
    change (14+t)%10=4+t
    omega
  have hImageSum : 5+(4+t)=9+t := by omega
  have hTailForm : aligned (14::P) 1 0=(9+t)::H := by
    simp only [aligned_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      hFourteenMod,hImageSum,H]
  have hH : bounded H := fun z hz => hTailImage z
    (by rw [hTailForm]; exact List.mem_cons_of_mem (9+t) hz)
  let w := exitCarry H.reverse 0
  have hw : w≤1 := exit_bound H.reverse 0 (by decide)
    (fun z hz => hH z (List.mem_reverse.mp hz))
  have hPortCell : (9+t+w)/10=1 := by
    simpa only [hTailForm,List.reverse_cons,exit_append,exitCarry,w]
      using hTargetImageTail
  have hPPorts : 1≤exitCarry P.reverse 0+exitCarry (aligned P 1 0).reverse 0 := by
    change 1≤t+w
    omega
  have hTFull : T=13::9::L :=
    hT13.trans (congrArg (fun W : List Nat => 13::W) hFword)
  have hAFull : A=11::16::C :=
    hA11.trans (congrArg (fun W : List Nat => 11::W) hEword)
  exact
    { tail_data := ⟨L,C,J,P,hTFull,hAFull,hDSeven,hR14,
        hL,hLImage,hLState,hLReverse,hLImageReverse,hLScan,
        hCMarker,hCMapFour,hCScan,hJState,hJMap,hJScan,hPState,hP,hH,hPPorts⟩ }

end B581Row107FourFourResidual
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107FourFourResidual.phase8_phase10_phase12_four_four_residual
