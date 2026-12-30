import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. A next-column contradiction for the surviving Q/S nine row. No actual196 occurrence or additional original guard is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.NongrowingGrowingNineBackObstruction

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

theorem nongrowing_growing_nine_back_impossible
    (r q s : Nat → Nat) (N i : Nat)
    (hr : Admissible N r) (hq : Admissible N q)
    (hs : Admissible (N+1) s)
    (hRoom : 0<i ∧ i<N)
    (hRNG : carry r N=0) (hQGrow : carry q N=1)
    (hRQ : nextColumns r N i=q i)
    (hQS : nextColumns q N i=s i)
    (hRLow : carry r i=0) (hRBack : backCarry r N i=1)
    (hQPrev : q (i-1)=9) (hQLow : carry q i=1)
    (hQBackPrev : backCarry q N (i-1)=1)
    (hQBack : backCarry q N i=1)
    (hSBack : backCarry s (N+1) i=1) : False := by
  have hRC := column_constraints r N i hr hRoom.2
  have hQC := column_constraints q N i hq hRoom.2
  have hSC := column_constraints s (N+1) i hs (by omega)
  have hRBalance := nongrowing_balance r N i hr hRoom.2 hRNG
  have hQBalance := growing_balance q N i hq hRoom.1 hRoom.2 hQGrow
  rw [hRQ,hRLow,hRBack] at hRBalance
  rw [hQS,hQPrev,hQLow,hQBackPrev,hQBack] at hQBalance
  have hQUpper : q i≤17 := by omega
  have hQLower : 9≤q i := by omega
  have hQNext : carry q (i+1)=1 := by omega
  have hSUpper : s i≤8 := by omega
  have hSLower : 9≤s i := by omega
  omega

#print axioms P196.Direct196Nongrowth.NongrowingGrowingNineBackObstruction.nongrowing_growing_nine_back_impossible
end P196.Direct196Nongrowth.NongrowingGrowingNineBackObstruction
