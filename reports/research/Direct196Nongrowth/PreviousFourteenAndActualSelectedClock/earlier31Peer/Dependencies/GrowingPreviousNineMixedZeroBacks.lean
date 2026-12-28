import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. A current-only M-to-K-to-J obstruction; no whole-map, forward guard, or ray induction is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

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

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

private theorem previous_nine_output_lower (m n b k : Nat)
    (hLow : 10*n≤m+1) (hEq : k+10*n=m+10+b) :
    9≤k := by
  omega

private theorem nine_zero_ports (n b : Nat)
    (hLow : 10*n≤9) (hBack : 9+b≤9) :
    n=0 ∧ b=0 := by
  omega

theorem growing_previous_nine_mixed_zero_backs_impossible
    (m k j : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j)
    (hRoom : 0<i ∧ i<N)
    (hMGrow : carry m N=1) (hKNG : carry k (N+1)=0)
    (hMK : nextColumns m N i=k i)
    (hKJ : nextColumns k (N+1) i=j i)
    (hPrevious : m (i-1)=9)
    (hLow : carry m i=1 ∧ carry k i=0)
    (hBackPrevious : backCarry m N (i-1)=0)
    (hBack : backCarry k (N+1) i=0 ∧ backCarry j (N+1) i=0) : False := by
  have hWide : i<N+1 := by omega
  rcases column_constraints m N i hm hRoom.2 with
    ⟨hMValueBound, hMLowBound, hMNextBound, hMBackBound, hMBackNextBound,
      hMLower, hMUpper, hMBackLower, hMBackUpper⟩
  rcases column_constraints k (N+1) i hk hWide with
    ⟨hKValueBound, hKLowBound, hKNextBound, hKBackBound, hKBackNextBound,
      hKLower, hKUpper, hKBackLower, hKBackUpper⟩
  rcases column_constraints j (N+1) i hj hWide with
    ⟨hJValueBound, hJLowBound, hJNextBound, hJBackBound, hJBackNextBound,
      hJLower, hJUpper, hJBackLower, hJBackUpper⟩
  have hMOrdinary : 10*carry m (i+1)≤m i+1 := by
    simpa only [hLow.1] using hMLower
  have hKReflectedUpper : k i+backCarry k (N+1) (i+1)≤9 := by
    simpa only [hBack.1, Nat.mul_zero, Nat.zero_add] using hKBackUpper
  have hJReflectedUpper : j i+backCarry j (N+1) (i+1)≤9 := by
    simpa only [hBack.2, Nat.mul_zero, Nat.zero_add] using hJBackUpper
  have hMG := growing_balance m N i hm hRoom.1 hRoom.2 hMGrow
  rw [hMK, hPrevious, hLow.1, hBackPrevious] at hMG
  have hMGEquation :
      k i+10*carry m (i+1)=m i+10+backCarry m N i := by omega
  have hKNineLower : 9≤k i :=
    previous_nine_output_lower (m i) (carry m (i+1)) (backCarry m N i) (k i)
      hMOrdinary hMGEquation
  have hKNine : k i=9 := by omega
  have hKOrdinary : 10*carry k (i+1)≤9 := by
    simpa only [hLow.2, hKNine, Nat.add_zero] using hKLower
  have hKReflected : 9+backCarry k (N+1) (i+1)≤9 := by
    simpa only [hKNine] using hKReflectedUpper
  have hKPorts : carry k (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 :=
    nine_zero_ports (carry k (i+1)) (backCarry k (N+1) (i+1))
      hKOrdinary hKReflected
  have hKG := nongrowing_balance k (N+1) i hk hWide hKNG
  rw [hKJ, hLow.2, hBack.1, hKNine, hKPorts.1, hKPorts.2] at hKG
  have hJEighteen : j i=18 := by omega
  omega

end P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks
