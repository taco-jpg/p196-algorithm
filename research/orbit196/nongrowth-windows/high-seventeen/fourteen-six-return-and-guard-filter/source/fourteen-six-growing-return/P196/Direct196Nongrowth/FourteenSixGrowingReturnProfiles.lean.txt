import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Correlated Q/S return profiles with both unforced reflected ports retained. No original196 occurrence or new guard is asserted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

theorem fourteen_six_growing_return_profiles
    (q s : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hRoom : 1<i ∧ i<N) (hGrow : carry q N=1)
    (hPrevMap : nextColumns q N (i-1)=s (i-1))
    (hMap : nextColumns q N i=s i)
    (hQBefore : q (i-2)=14) (hSBefore : s (i-2)=6)
    (hChoices :
      (q (i-1)=9 ∧ (q i=1 ∨ q i=2)) ∨
      (q (i-1)=17 ∧ q i=18) ∨
      (q (i-1)=18 ∧ q i=9)) :
    carry q (i-1)=1 ∧ carry q i=1 ∧
    backCarry q N (i-2)=1 ∧
    carry s (i-1)=0 ∧ backCarry s (N+1) (i-2)=0 ∧
    ((q (i-1)=9 ∧ (q i=1 ∨ q i=2) ∧
      carry q (i+1)=0 ∧ backCarry q N (i-1)=0 ∧
      backCarry q N i=0 ∧ s (i-1)=4 ∧ s i=q i+10 ∧
      carry s i=0 ∧ carry s (i+1)=1 ∧
      backCarry s (N+1) (i-1)=0 ∧ backCarry s (N+1) i=1) ∨
     (q (i-1)=17 ∧ q i=18 ∧
      carry q (i+1)=1 ∧ backCarry q N (i-1)=1 ∧
      backCarry q N i=1 ∧ s (i-1)=13 ∧ s i=17 ∧
      carry s i=1 ∧ carry s (i+1)=1 ∧
      backCarry s (N+1) (i-1)=1 ∧ backCarry s (N+1) i=1) ∨
     (q (i-1)=18 ∧ q i=9 ∧
      carry q (i+1)=1 ∧ backCarry q N (i-1)=1 ∧
      backCarry q N i=backCarry q N (i+1) ∧
      s (i-1)=14 ∧ s i=8+backCarry q N i ∧
      carry s i=1 ∧ carry s (i+1)=backCarry q N i ∧
      backCarry s (N+1) (i-1)=1 ∧
      ((backCarry q N i=0 ∧ backCarry q N (i+1)=0 ∧
        s i=8 ∧ carry s (i+1)=0 ∧ backCarry s (N+1) i=0) ∨
       (backCarry q N i=1 ∧ backCarry q N (i+1)=1 ∧
        s i=9 ∧ carry s (i+1)=1 ∧
        backCarry s (N+1) i=backCarry s (N+1) (i+1))))) := by
  have hTwoNext : (i-2)+1=i-1 := by omega
  have hOneNext : (i-1)+1=i := by omega
  have hOnePrev : (i-1)-1=i-2 := by omega
  have hQBeforeC := column_constraints q N (i-2) hq (by omega)
  have hQPrevC := column_constraints q N (i-1) hq (by omega)
  have hQNowC := column_constraints q N i hq hRoom.2
  have hSBeforeC := column_constraints s (N+1) (i-2) hs (by omega)
  have hSPrevC := column_constraints s (N+1) (i-1) hs (by omega)
  have hSNowC := column_constraints s (N+1) i hs (by omega)
  rw [hTwoNext] at hQBeforeC hSBeforeC
  rw [hOneNext] at hQPrevC hSPrevC
  have hQLPrev : carry q (i-1)=1 := by omega
  have hQBBefore : backCarry q N (i-2)=1 := by omega
  have hQLNow : carry q i=1 := by
    rcases hChoices with hSmall | hLarge | hNine <;> omega
  have hSLPrev : carry s (i-1)=0 := by omega
  have hSBBefore : backCarry s (N+1) (i-2)=0 := by omega
  have hBalancePrev := growing_balance q N (i-1) hq (by omega) (by omega) hGrow
  have hBalanceNow := growing_balance q N i hq (by omega) hRoom.2 hGrow
  rw [hPrevMap,hOneNext,hOnePrev,hQBefore,hQLPrev,hQLNow,hQBBefore] at hBalancePrev
  rw [hMap,hQLNow] at hBalanceNow
  refine ⟨hQLPrev,hQLNow,hQBBefore,hSLPrev,hSBBefore,?_⟩
  rcases hChoices with hSmall | hLarge | hNine
  · obtain ⟨hQPrev,hQNow⟩ := hSmall
    have hQLNext : carry q (i+1)=0 := by omega
    have hQBNow : backCarry q N i=0 := by omega
    have hQBPrev : backCarry q N (i-1)=0 := by omega
    have hSPrev : s (i-1)=4 := by omega
    have hSNow : s i=q i+10 := by omega
    have hSLNow : carry s i=0 := by omega
    have hSLNext : carry s (i+1)=1 := by omega
    have hSBNow : backCarry s (N+1) i=1 := by omega
    have hSBPrev : backCarry s (N+1) (i-1)=0 := by omega
    exact Or.inl ⟨hQPrev,hQNow,hQLNext,hQBPrev,hQBNow,hSPrev,hSNow,
      hSLNow,hSLNext,hSBPrev,hSBNow⟩
  · obtain ⟨hQPrev,hQNow⟩ := hLarge
    have hQLNext : carry q (i+1)=1 := by omega
    have hQBNow : backCarry q N i=1 := by omega
    have hQBPrev : backCarry q N (i-1)=1 := by omega
    have hSPrev : s (i-1)=13 := by omega
    have hSNow : s i=17 := by omega
    have hSLNow : carry s i=1 := by omega
    have hSLNext : carry s (i+1)=1 := by omega
    have hSBNow : backCarry s (N+1) i=1 := by omega
    have hSBPrev : backCarry s (N+1) (i-1)=1 := by omega
    exact Or.inr (Or.inl ⟨hQPrev,hQNow,hQLNext,hQBPrev,hQBNow,hSPrev,hSNow,
      hSLNow,hSLNext,hSBPrev,hSBNow⟩)
  · obtain ⟨hQPrev,hQNow⟩ := hNine
    have hQLNext : carry q (i+1)=1 := by omega
    have hQBPrev : backCarry q N (i-1)=1 := by omega
    have hQBNow : backCarry q N i=backCarry q N (i+1) := by omega
    have hSPrev : s (i-1)=14 := by omega
    have hSNow : s i=8+backCarry q N i := by omega
    have hSLNow : carry s i=1 := by omega
    have hSLNext : carry s (i+1)=backCarry q N i := by omega
    have hSBPrev : backCarry s (N+1) (i-1)=1 := by omega
    refine Or.inr (Or.inr ⟨hQPrev,hQNow,hQLNext,hQBPrev,hQBNow,hSPrev,hSNow,
      hSLNow,hSLNext,hSBPrev,?_⟩)
    by_cases hZero : backCarry q N i=0
    · exact Or.inl ⟨hZero,by omega,by omega,by omega,by omega⟩
    · have hOne : backCarry q N i=1 := by omega
      exact Or.inr ⟨hOne,by omega,by omega,by omega,by omega⟩

#print axioms P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles.fourteen_six_growing_return_profiles
end P196.Direct196Nongrowth.FourteenSixGrowingReturnProfiles
