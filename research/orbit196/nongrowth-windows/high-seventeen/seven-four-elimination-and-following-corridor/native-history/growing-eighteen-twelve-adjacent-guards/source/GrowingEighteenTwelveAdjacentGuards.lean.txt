import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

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

theorem nongrowing_lower_one_zero_backs_guarded_small
    (s v : Nat → Nat) (N i : Nat)
    (hs : Admissible N s) (hv : Admissible N v)
    (hi : i<N) (hNG : carry s N=0)
    (hSV : nextColumns s N i=v i)
    (hLow : carry s i=1 ∧ carry v i=0)
    (hBack : backCarry s N i=0 ∧ backCarry v N i=0)
    (hGuard : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s N (i+1))+
        (carry v i+backCarry v N (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s N (i+1)=0 ∧
        carry v i+backCarry v N (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s N (i+1)=2 ∨
          (carry s i+backCarry s N (i+1)=1 ∧
            1≤carry v i+backCarry v N (i+1)))))) :
    s i≤4 ∧ carry s (i+1)=0 ∧ carry v (i+1)=0 ∧
    v i≤9 ∧ v i=2*s i+1+backCarry s N (i+1) := by
  obtain ⟨hSL,hVL⟩ := hLow
  obtain ⟨hSB,hVB⟩ := hBack
  have hSC := column_constraints s N i hs hi
  have hVC := column_constraints v N i hv hi
  have hBalance := nongrowing_balance s N i hs hi hNG
  rw [hSV] at hBalance
  have hSMax : s i≤9 := by omega
  have hVMax : v i≤9 := by omega
  have hNotNine : s i≠9 := by
    intro hNine
    have hSN : carry s (i+1)=1 := by omega
    have hSA : backCarry s N (i+1)=0 := by omega
    have hV : v i=9 := by omega
    have hVA : backCarry v N (i+1)=0 := by omega
    have hReduced := hGuard
    simp [hNine,hSL,hVL,hSA,hVA] at hReduced
  have hSBelow : s i≤8 := by omega
  have hSN : carry s (i+1)=0 := by omega
  have hValue : v i=2*s i+1+backCarry s N (i+1) := by omega
  have hSmall : s i≤4 := by omega
  have hVN : carry v (i+1)=0 := by omega
  exact ⟨hSmall,hSN,hVN,hVMax,hValue⟩

theorem growing_eighteen_twelve_two_guards_impossible
    (q s v : Nat → Nat) (L i : Nat)
    (hq : Admissible L q)
    (hs : Admissible (L+1) s) (hv : Admissible (L+1) v)
    (hRoom : i+1<L)
    (hQGrow : carry q L=1) (hSNG : carry s (L+1)=0)
    (hQS : nextColumns q L (i+1)=s (i+1))
    (hSV : nextColumns s (L+1) i=v i ∧
      nextColumns s (L+1) (i+1)=v (i+1))
    (hCurrent : q i=18 ∧ s i=12)
    (hLow : carry s i=0 ∧ carry v i=1)
    (hGuards : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s (L+1) (i+1))+
        (carry v i+backCarry v (L+1) (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s (L+1) (i+1)=0 ∧
        carry v i+backCarry v (L+1) (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s (L+1) (i+1)=2 ∨
          (carry s i+backCarry s (L+1) (i+1)=1 ∧
            1≤carry v i+backCarry v (L+1) (i+1))))) ∧
      (s (i+1)%5=0 ∨
      (s (i+1)%5=1 ∧ 2*(carry s (i+1)+backCarry s (L+1) (i+2))+
        (carry v (i+1)+backCarry v (L+1) (i+2))≤5) ∨
      (s (i+1)%5=2 ∧ carry s (i+1)+backCarry s (L+1) (i+2)=0 ∧
        carry v (i+1)+backCarry v (L+1) (i+2)≤1) ∨
      (s (i+1)%5=4 ∧
        (carry s (i+1)+backCarry s (L+1) (i+2)=2 ∨
          (carry s (i+1)+backCarry s (L+1) (i+2)=1 ∧
            1≤carry v (i+1)+backCarry v (L+1) (i+2)))))) :
    False := by
  obtain ⟨hQ0,hS0⟩ := hCurrent
  obtain ⟨hSL0,hVL0⟩ := hLow
  obtain ⟨hMapSV0,hMapSV1⟩ := hSV
  obtain ⟨hGuard0,hGuard1⟩ := hGuards
  have hAfterIndex : i+1+1=i+2 := by omega
  have hPreviousIndex : i+1-1=i := by omega
  have hQC0 := column_constraints q L i hq (by omega)
  have hQC1 := column_constraints q L (i+1) hq hRoom
  simp only [hAfterIndex] at hQC1
  have hSC0 := column_constraints s (L+1) i hs (by omega)
  have hVC0 := column_constraints v (L+1) i hv (by omega)
  have hReduced := hGuard0
  simp [hS0,hSL0,hVL0] at hReduced
  have hSB1 : backCarry s (L+1) (i+1)=0 := by omega
  have hVB1 : backCarry v (L+1) (i+1)=0 := by omega
  have hSB0 : backCarry s (L+1) i=1 := by omega
  have hSL1 : carry s (i+1)=1 := by omega
  have hSVBalance := nongrowing_balance s (L+1) i hs (by omega) hSNG
  rw [hMapSV0] at hSVBalance
  have hV0 : v i=4 := by omega
  have hVL1 : carry v (i+1)=0 := by omega
  have hSmall :=
    nongrowing_lower_one_zero_backs_guarded_small s v (L+1) (i+1)
      hs hv (by omega) hSNG hMapSV1 ⟨hSL1,hVL1⟩ ⟨hSB1,hVB1⟩
      (by simpa only [hAfterIndex] using hGuard1)
  have hQL1 : carry q (i+1)=1 := by omega
  have hQB0 : backCarry q L i=1 := by omega
  have hGrow := growing_balance q L (i+1) hq (by omega) hRoom hQGrow
  simp only [hAfterIndex,hPreviousIndex,hQS] at hGrow
  have hQAfter : carry q (i+2)=0 ∨ carry q (i+2)=1 := by omega
  have hLarge : 8≤s (i+1) := by
    rcases hQAfter with hZero|hOne
    · omega
    · omega
  omega

end P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards
