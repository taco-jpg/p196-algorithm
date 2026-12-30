import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The actual Q5 head3 tail against the common Q7 prefix11,10,7.
Literal source suffix[10,13], independent reflected ports, and exact
residual scans are retained. SOURCE_ONLY_NATIVE_PENDING. -/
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
namespace B581PhaseSixThreeTail

def PhaseSixThreeTailData (C Z : List Nat) : Prop :=
  (∃ X, C=2::3::X ∧ Terminal16State (X++[10,13]) 3 ∧
    AlignedPaddedState X (7::Z) 0 1 0 6 2 0 ∧
    paddedScan (aligned X 0 1) 0 0
      (6+exitCarry (aligned X 0 1).reverse 0) 2=7::Z) ∨
  (∃ X, C=2::7::X ∧ Terminal16State (X++[10,13]) 7 ∧
    AlignedPaddedState X (7::Z) 0 1 0 6 2 1 ∧
    paddedScan (aligned X 0 1) 1 0
      (5+exitCarry (aligned X 0 1).reverse 0) 2=7::Z)

theorem phase6_terminal_two_eleven_ten_seven
    (C Z : List Nat) (hZ : Z≠[])
    (hState : Terminal16State (C++[10,13]) 2)
    (hMap : AlignedPaddedState C (11::10::7::Z) 0 1 0 7 2 0)
    (hScan : paddedScan (aligned C 0 1) 0 0
      (7+exitCarry (aligned C 0 1).reverse 0) 2=11::10::7::Z) :
    PhaseSixThreeTailData C Z := by
  obtain ⟨x,D,s,k,hWord,hx,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step C (10::7::Z) 0 1 0 7 2 0 4
      hMap (by simp) (by decide) (by decide)
  have hCases : (x=2 ∧ s=0) ∨ (x=6 ∧ s=1) := by omega
  unfold PhaseSixThreeTailData
  rcases hCases with ⟨hX,hS⟩ | ⟨hX,hS⟩
  · have hDState : Terminal16State (D++[10,13]) 0 :=
      terminal16_normal_step (D++[10,13]) 2 2
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    have hDMap : AlignedPaddedState D (10::7::Z) 0 1 0 4 2 0 := by
      simpa only [hS] using hAfter
    obtain ⟨y,X,t,j,hDword,hy,ht,hj,hDcell,hNext⟩ :=
      aligned_padded_normal_step D (7::Z) 0 1 0 4 2 0 6
        hDMap (by simp) (by decide) (by decide)
    have hNextCases : (y=3 ∧ t=0) ∨ (y=7 ∧ t=1) := by omega
    rcases hNextCases with ⟨hY,hT⟩ | ⟨hY,hT⟩
    · have hXState : Terminal16State (X++[10,13]) 3 :=
        terminal16_normal_step (X++[10,13]) 0 3
          (by simpa only [hDword,hY,List.cons_append] using hDState)
          (by decide) (by decide)
      have hXMap : AlignedPaddedState X (7::Z) 0 1 0 6 2 0 := by
        simpa only [hT] using hNext
      have hReverse : exitCarry X.reverse 1=0 := hXMap.source_reverse
      have hCWord : C=2::3::X := by
        simpa only [hX,hDword,hY] using hWord
      have hAligned : aligned C 0 1=4::6::aligned X 0 1 := by
        simp only [hCWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry (aligned X 0 1).reverse 0≤1 :=
        exit_bound _ 0 (by decide)
          (fun a ha => hXMap.image_bounded a (List.mem_reverse.mp ha))
      have hBits : exitCarry (aligned X 0 1).reverse 0=0 ∨
          exitCarry (aligned X 0 1).reverse 0=1 := by omega
      have hExact : paddedScan (aligned X 0 1) 0 0
          (6+exitCarry (aligned X 0 1).reverse 0) 2=7::Z := by
        have h := congrArg (fun L : List Nat => L.drop 2) hScan
        rcases hBits with hI | hI
        all_goals
          simpa only [hAligned,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hI,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            List.drop_succ_cons,List.drop_zero] using h
      exact Or.inl ⟨X,hCWord,hXState,hXMap,hExact⟩
    · have hXState : Terminal16State (X++[10,13]) 7 :=
        terminal16_normal_step (X++[10,13]) 0 7
          (by simpa only [hDword,hY,List.cons_append] using hDState)
          (by decide) (by decide)
      have hXMap : AlignedPaddedState X (7::Z) 0 1 0 6 2 1 := by
        simpa only [hT] using hNext
      have hReverse : exitCarry X.reverse 1=1 := hXMap.source_reverse
      have hCWord : C=2::7::X := by
        simpa only [hX,hDword,hY] using hWord
      have hAligned : aligned C 0 1=4::15::aligned X 0 1 := by
        simp only [hCWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hReverse,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry (aligned X 0 1).reverse 0≤1 :=
        exit_bound _ 0 (by decide)
          (fun a ha => hXMap.image_bounded a (List.mem_reverse.mp ha))
      have hBits : exitCarry (aligned X 0 1).reverse 0=0 ∨
          exitCarry (aligned X 0 1).reverse 0=1 := by omega
      have hExact : paddedScan (aligned X 0 1) 1 0
          (5+exitCarry (aligned X 0 1).reverse 0) 2=7::Z := by
        have h := congrArg (fun L : List Nat => L.drop 2) hScan
        rcases hBits with hI | hI
        all_goals
          simpa only [hAligned,padded_scan_cons,List.reverse_cons,exit_append,
            exitCarry,hI,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
            List.drop_succ_cons,List.drop_zero] using h
      exact Or.inr ⟨X,hCWord,hXState,hXMap,hExact⟩
  · have hDState : Terminal16State (D++[10,13]) 4 :=
      terminal16_normal_step (D++[10,13]) 2 6
        (by simpa only [hWord,hX,List.cons_append] using hState)
        (by decide) (by decide)
    have hDMap : AlignedPaddedState D (10::7::Z) 0 1 0 4 2 1 := by
      simpa only [hS] using hAfter
    obtain ⟨y,X,t,j,hDword,hy,ht,hj,hDcell,hNext⟩ :=
      aligned_padded_normal_step D (7::Z) 0 1 0 4 2 1 6
        hDMap (by simp) (by decide) (by decide)
    have hUpper : y≤14 := by
      have h := (terminal16_head_bounds (D++[10,13]) 4 hDState).2
      simpa only [hDword,List.cons_append,List.headD_cons,Nat.reduceAdd] using h
    have hY : y=13 := by omega
    have hT : t=0 := by omega
    have hXState : Terminal16State (X++[10,13]) 9 :=
      terminal16_normal_step (X++[10,13]) 4 13
        (by simpa only [hDword,hY,List.cons_append] using hDState)
        (by decide) (by decide)
    have hXMap : AlignedPaddedState X (7::Z) 1 1 0 6 2 0 := by
      simpa only [hT] using hNext
    obtain ⟨z,A,r,l,hXword,hz,hr,hl,hXcell,hLast⟩ :=
      aligned_padded_normal_step X Z 1 1 0 6 2 0 1
        hXMap hZ (by decide) (by decide)
    have hLower : 9≤z+1 := by
      have h := (terminal16_head_bounds (X++[10,13]) 9 hXState).1
      simpa only [hXword,List.cons_append,List.headD_cons] using h
    omega

#print axioms phase6_terminal_two_eleven_ten_seven
end B581PhaseSixThreeTail
end UniformCapLeftTailDynamics
