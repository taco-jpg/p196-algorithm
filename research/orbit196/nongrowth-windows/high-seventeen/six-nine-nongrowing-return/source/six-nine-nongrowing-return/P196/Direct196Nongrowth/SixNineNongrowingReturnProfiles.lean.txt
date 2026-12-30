import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Same-row S/V/W nongrowing return with both unforced reflected ports retained. Future V/W are distinct from earlier canonical witnesses. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles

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

theorem six_nine_nongrowing_return_profiles
    (s v w : Nat → Nat) (L i : Nat)
    (hs : Admissible L s) (hv : Admissible L v)
    (hRoom : 1<i ∧ i<L)
    (hSNG : carry s L=0) (hVNG : carry v L=0)
    (hSBeforeMap : nextColumns s L (i-2)=v (i-2))
    (hSPrevMap : nextColumns s L (i-1)=v (i-1))
    (hSMap : nextColumns s L i=v i)
    (hVPrevMap : nextColumns v L (i-1)=w (i-1))
    (hVMap : nextColumns v L i=w i)
    (hSBefore : s (i-2)=6)
    (hSLPrev : carry s (i-1)=0)
    (hSBBefore : backCarry s L (i-2)=0)
    (hRows :
      (s (i-1)=4 ∧ s i=11 ∧ carry s i=0 ∧ carry s (i+1)=1 ∧
        backCarry s L (i-1)=0 ∧ backCarry s L i=1) ∨
      (s (i-1)=4 ∧ s i=12 ∧ carry s i=0 ∧ carry s (i+1)=1 ∧
        backCarry s L (i-1)=0 ∧ backCarry s L i=1 ∧
        backCarry s L (i+1)=0 ∧ carry v i+backCarry v L (i+1)≤1) ∨
      (s (i-1)=14 ∧ s i=9 ∧ carry s i=1 ∧ carry s (i+1)=1 ∧
        backCarry s L (i-1)=1 ∧ backCarry s L i=1 ∧
        backCarry s L (i+1)=1)) :
    carry v (i-1)=1 ∧ carry v i=1 ∧ carry v (i+1)=0 ∧
    backCarry v L (i-2)=1 ∧ backCarry v L (i-1)=0 ∧
    backCarry v L i=0 ∧ v (i-1)=9 ∧ w (i-1)=9 ∧
    ((s i=11 ∧ v (i-2)=12+carry s (i-2) ∧
      v i=2+backCarry s L (i+1) ∧
      w i=5+2*backCarry s L (i+1)+backCarry v L (i+1) ∧
      5≤w i ∧ w i≤8) ∨
     (s i=12 ∧ v (i-2)=12+carry s (i-2) ∧
      v i=4 ∧ backCarry v L (i+1)=0 ∧ w i=9) ∨
     (s i=9 ∧ v (i-2)=13+carry s (i-2) ∧
      v i=0 ∧ w i=1+backCarry v L (i+1) ∧
      1≤w i ∧ w i≤2)) := by
  have hTwoNext : (i-2)+1=i-1 := by omega
  have hOneNext : (i-1)+1=i := by omega
  have hSBeforeC := column_constraints s L (i-2) hs (by omega)
  have hSPrevC := column_constraints s L (i-1) hs (by omega)
  have hSNowC := column_constraints s L i hs hRoom.2
  have hVBeforeC := column_constraints v L (i-2) hv (by omega)
  have hVPrevC := column_constraints v L (i-1) hv (by omega)
  have hVNowC := column_constraints v L i hv hRoom.2
  rw [hTwoNext] at hSBeforeC hVBeforeC
  rw [hOneNext] at hSPrevC hVPrevC
  have hSBeforeBalance := nongrowing_balance s L (i-2) hs (by omega) hSNG
  have hSPrevBalance := nongrowing_balance s L (i-1) hs (by omega) hSNG
  have hSNowBalance := nongrowing_balance s L i hs hRoom.2 hSNG
  have hVPrevBalance := nongrowing_balance v L (i-1) hv (by omega) hVNG
  have hVNowBalance := nongrowing_balance v L i hv hRoom.2 hVNG
  rw [hSBeforeMap,hTwoNext] at hSBeforeBalance
  rw [hSPrevMap,hOneNext] at hSPrevBalance
  rw [hSMap] at hSNowBalance
  rw [hVPrevMap,hOneNext] at hVPrevBalance
  rw [hVMap] at hVNowBalance
  have hVBeforeRange : 12≤v (i-2) ∧ v (i-2)≤14 := by
    rcases hRows with hEleven | hTwelve | hNine <;> omega
  have hVLPrev : carry v (i-1)=1 := by omega
  have hVBBefore : backCarry v L (i-2)=1 := by omega
  have hVPrev : v (i-1)=9 := by
    rcases hRows with hEleven | hTwelve | hNine <;> omega
  have hVLNow : carry v i=1 := by omega
  have hVNowBound : v i≤4 := by
    rcases hRows with hEleven | hTwelve | hNine <;> omega
  have hVLNext : carry v (i+1)=0 := by omega
  have hVBNow : backCarry v L i=0 := by omega
  have hVBPrev : backCarry v L (i-1)=0 := by omega
  have hWPrev : w (i-1)=9 := by omega
  refine ⟨hVLPrev,hVLNow,hVLNext,hVBBefore,hVBPrev,hVBNow,hVPrev,hWPrev,?_⟩
  rcases hRows with hEleven | hTwelve | hNine
  · have hVBefore : v (i-2)=12+carry s (i-2) := by omega
    have hVNow : v i=2+backCarry s L (i+1) := by omega
    have hWNow : w i=5+2*backCarry s L (i+1)+backCarry v L (i+1) := by omega
    exact Or.inl ⟨hEleven.2.1,hVBefore,hVNow,hWNow,by omega,by omega⟩
  · have hVBefore : v (i-2)=12+carry s (i-2) := by omega
    have hVNow : v i=4 := by omega
    have hVBNext : backCarry v L (i+1)=0 := by omega
    have hWNow : w i=9 := by omega
    exact Or.inr (Or.inl ⟨hTwelve.2.1,hVBefore,hVNow,hVBNext,hWNow⟩)
  · have hVBefore : v (i-2)=13+carry s (i-2) := by omega
    have hVNow : v i=0 := by omega
    have hWNow : w i=1+backCarry v L (i+1) := by omega
    exact Or.inr (Or.inr ⟨hNine.2.1,hVBefore,hVNow,hWNow,by omega,by omega⟩)

#print axioms P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles.six_nine_nongrowing_return_profiles
end P196.Direct196Nongrowth.SixNineNongrowingReturnProfiles
