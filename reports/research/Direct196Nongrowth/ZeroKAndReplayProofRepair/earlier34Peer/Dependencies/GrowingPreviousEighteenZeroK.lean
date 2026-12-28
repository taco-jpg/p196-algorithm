import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks

/-! SOURCE_ONLY_UNCOMPILED. Conditional next-column contraction for the two zero-K-reflected profiles. No actual196 occurrence or global exclusion. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK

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

theorem growing_previous_eighteen_zero_k_profiles
    (m k j c b : Nat → Nat) (N i : Nat)
    (hm : Admissible N m) (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j) (hc : Admissible (N+1) c)
    (hb : Admissible (N+1) b)
    (hRoom : 0<i ∧ i<N)
    (hMGrow : carry m N=1)
    (hNG : carry k (N+1)=0 ∧ carry j (N+1)=0 ∧ carry c (N+1)=0)
    (hMaps : nextColumns m N i=k i ∧ nextColumns k (N+1) i=j i ∧
      nextColumns j (N+1) i=c i ∧ nextColumns c (N+1) i=b i)
    (hPrevious : m (i-1)=18 ∧ backCarry m N (i-1)=1)
    (hLow : carry m i=1 ∧ carry k i=1 ∧ carry j i=0 ∧ carry c i=0)
    (hBack : backCarry k (N+1) i=0 ∧
      ((backCarry j (N+1) i=1 ∧ backCarry c (N+1) i=1 ∧
        backCarry b (N+1) i=0) ∨ backCarry j (N+1) i=0))
    (hNextRoom : i+1<N)
    (hNextMaps : nextColumns m N (i+1)=k (i+1) ∧
      nextColumns k (N+1) (i+1)=j (i+1)) :
    k i=9 ∧ j i=9 ∧ carry k (i+1)=1 ∧
    backCarry k (N+1) (i+1)=0 ∧ carry j (i+1)=0 ∧
    backCarry j (N+1) (i+1)=backCarry j (N+1) i ∧
    ((m i=0 ∧ carry m (i+1)=0 ∧ backCarry m N i=0) ∨
     (m i=9 ∧ carry m (i+1)=1 ∧ backCarry m N i=1 ∧
      backCarry m N (i+1)=1)) ∧
    ((backCarry j (N+1) i=0 ∧ c i=18) ∨
     (backCarry j (N+1) i=1 ∧ c i=9)) := by
  have hWide : i<N+1 := by omega
  have hM := column_constraints m N i hm hRoom.2
  have hK := column_constraints k (N+1) i hk hWide
  have hJ := column_constraints j (N+1) i hj hWide
  have hC := column_constraints c (N+1) i hc hWide
  have hB := column_constraints b (N+1) i hb hWide
  have hMG := growing_balance m N i hm hRoom.1 hRoom.2 hMGrow
  rw [hMaps.1, hPrevious.1, hPrevious.2, hLow.1] at hMG
  have hKG := nongrowing_balance k (N+1) i hk hWide hNG.1
  rw [hMaps.2.1, hLow.2.1, hBack.1] at hKG
  have hJG := nongrowing_balance j (N+1) i hj hWide hNG.2.1
  rw [hMaps.2.2.1, hLow.2.2.1] at hJG
  have hCG := nongrowing_balance c (N+1) i hc hWide hNG.2.2
  rw [hMaps.2.2.2, hLow.2.2.2] at hCG
  have hKBounds : 8≤k i ∧ k i≤9 := by omega
  have hKNine : k i=9 := by
    apply Classical.byContradiction
    intro hNot
    have hKEight : k i=8 := by omega
    rcases hBack.2 with h110 | hJZero
    · have hInlets :
          m i=9 ∧ carry m (i+1)=1 ∧ backCarry m N i=0 ∧
          carry k (i+1)=0 ∧ backCarry k (N+1) (i+1)=0 ∧
          backCarry j (N+1) (i+1)=0 := by
        omega
      have hIndex : (i+1)-1=i := by omega
      exact _root_.P196.Direct196Nongrowth.GrowingPreviousNineMixedZeroBacks.growing_previous_nine_mixed_zero_backs_impossible
        m k j N (i+1) hm hk hj ⟨by omega,hNextRoom⟩ hMGrow hNG.1
        hNextMaps.1 hNextMaps.2 (by simpa only [hIndex] using hInlets.1)
        ⟨hInlets.2.1,hInlets.2.2.2.1⟩
        (by simpa only [hIndex] using hInlets.2.2.1)
        ⟨hInlets.2.2.2.2.1,hInlets.2.2.2.2.2⟩
    · omega
  omega

#print axioms P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK.growing_previous_eighteen_zero_k_profiles
end P196.Direct196Nongrowth.GrowingPreviousEighteenZeroK
