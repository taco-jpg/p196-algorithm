import P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles
import P196.Direct196Nongrowth.Double

/-! SOURCE_ONLY_UNCOMPILED. Existing two-column guards prune the correlated fourteen/six return. No S growth or later-room premise is added. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.FourteenSixGuardedReturn

theorem fourteen_six_guarded_return_profiles
    (q s : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hRoom : 1<i ∧ i<N) (hGrow : carry q N=1)
    (hPrevMap : nextColumns q N (i-1)=s (i-1))
    (hMap : nextColumns q N i=s i)
    (hQBefore : q (i-2)=14) (hSBefore : s (i-2)=6)
    (hChoices :
      (q (i-1)=9 ∧ (q i=1 ∨ q i=2)) ∨
      (q (i-1)=17 ∧ q i=18) ∨
      (q (i-1)=18 ∧ q i=9))
    (previousAux currentAux : Nat)
    (hGuardPrevious : _root_.Direct196Nongrowth.DoubleLowGuard
      (s (i-1)) (carry s (i-1)+backCarry s (N+1) i) previousAux)
    (hGuardCurrent : _root_.Direct196Nongrowth.DoubleLowGuard
      (s i) (carry s i+backCarry s (N+1) (i+1)) currentAux) :
    carry q (i-1)=1 ∧ carry q i=1 ∧
    backCarry q N (i-2)=1 ∧
    carry s (i-1)=0 ∧ backCarry s (N+1) (i-2)=0 ∧
    1≤previousAux ∧
    ((q (i-1)=9 ∧ q i=1 ∧
      carry q (i+1)=0 ∧ backCarry q N (i-1)=0 ∧
      backCarry q N i=0 ∧ s (i-1)=4 ∧ s i=11 ∧
      carry s i=0 ∧ carry s (i+1)=1 ∧
      backCarry s (N+1) (i-1)=0 ∧ backCarry s (N+1) i=1 ∧
      2*backCarry s (N+1) (i+1)+currentAux≤5) ∨
     (q (i-1)=9 ∧ q i=2 ∧
      carry q (i+1)=0 ∧ backCarry q N (i-1)=0 ∧
      backCarry q N i=0 ∧ s (i-1)=4 ∧ s i=12 ∧
      carry s i=0 ∧ carry s (i+1)=1 ∧
      backCarry s (N+1) (i-1)=0 ∧ backCarry s (N+1) i=1 ∧
      backCarry s (N+1) (i+1)=0 ∧ currentAux≤1) ∨
     (q (i-1)=18 ∧ q i=9 ∧
      carry q (i+1)=1 ∧ backCarry q N (i-1)=1 ∧
      backCarry q N i=1 ∧ backCarry q N (i+1)=1 ∧
      s (i-1)=14 ∧ s i=9 ∧
      carry s i=1 ∧ carry s (i+1)=1 ∧
      backCarry s (N+1) (i-1)=1 ∧ backCarry s (N+1) i=1 ∧
      backCarry s (N+1) (i+1)=1)) := by
  have hProfile :=
    FourteenSixGrowingReturnProfiles.fourteen_six_growing_return_profiles
      q s N i hq hs hRoom hGrow hPrevMap hMap hQBefore hSBefore hChoices
  have hNoPreviousThree :=
    _root_.Direct196Nongrowth.double_guard_excludes_three
      (s (i-1)) (carry s (i-1)+backCarry s (N+1) i) previousAux hGuardPrevious
  have hNoCurrentThree :=
    _root_.Direct196Nongrowth.double_guard_excludes_three
      (s i) (carry s i+backCarry s (N+1) (i+1)) currentAux hGuardCurrent
  have hSBackBound : backCarry s (N+1) i≤1 :=
    carry_bounded s (N+1) hs.2.2.1 ((N+1)-i) (Nat.sub_le _ _)
  obtain ⟨hQLPrevious,hQLCurrent,hQBPreviousPrevious,hSLPrevious,hSBPreviousPrevious,hCases⟩ :=
    hProfile
  refine ⟨hQLPrevious,hQLCurrent,hQBPreviousPrevious,hSLPrevious,hSBPreviousPrevious,?_⟩
  rcases hCases with hSmall | hLarge | hNine
  · obtain ⟨hQP,hQN,hQLN,hQBP,hQBN,hSP,hSN,hSL,hSLN,hSBP,hSBN⟩ := hSmall
    have hPreviousAux : 1≤previousAux := by
      rw [hSP,hSLPrevious,hSBN] at hGuardPrevious
      unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuardPrevious
      omega
    refine ⟨hPreviousAux,?_⟩
    rcases hQN with hOne | hTwo
    · have hSN11 : s i=11 := by omega
      have hCurrentBound : 2*backCarry s (N+1) (i+1)+currentAux≤5 := by
        rw [hSN11,hSL] at hGuardCurrent
        unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuardCurrent
        omega
      exact Or.inl ⟨hQP,hOne,hQLN,hQBP,hQBN,hSP,hSN11,
        hSL,hSLN,hSBP,hSBN,hCurrentBound⟩
    · have hSN12 : s i=12 := by omega
      have hCurrentBounds : backCarry s (N+1) (i+1)=0 ∧ currentAux≤1 := by
        rw [hSN12,hSL] at hGuardCurrent
        unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuardCurrent
        omega
      exact Or.inr (Or.inl ⟨hQP,hTwo,hQLN,hQBP,hQBN,hSP,hSN12,
        hSL,hSLN,hSBP,hSBN,hCurrentBounds.1,hCurrentBounds.2⟩)
  · obtain ⟨hQP,hQN,hQLN,hQBP,hQBN,hSP,hSN,hSL,hSLN,hSBP,hSBN⟩ := hLarge
    omega
  · obtain ⟨hQP,hQN,hQLN,hQBP,hQBN,hSP,hSN,hSL,hSLN,hSBP,hSubcases⟩ := hNine
    rcases hSubcases with hZero | hOne
    · omega
    · obtain ⟨hQBNOne,hQBNNextOne,hSN9,hSLNOne,hSBEqual⟩ := hOne
      have hPreviousBounds : backCarry s (N+1) i=1 ∧ 1≤previousAux := by
        rw [hSP,hSLPrevious] at hGuardPrevious
        unfold _root_.Direct196Nongrowth.DoubleLowGuard at hGuardPrevious
        omega
      have hSBNextOne : backCarry s (N+1) (i+1)=1 := by omega
      exact ⟨hPreviousBounds.2,Or.inr (Or.inr ⟨hQP,hQN,hQLN,hQBP,hQBNOne,
        hQBNNextOne,hSP,hSN9,hSL,hSLNOne,hSBP,hPreviousBounds.1,hSBNextOne⟩)⟩

#print axioms P196.Direct196Nongrowth.FourteenSixGuardedReturn.fourteen_six_guarded_return_profiles
end P196.Direct196Nongrowth.FourteenSixGuardedReturn
