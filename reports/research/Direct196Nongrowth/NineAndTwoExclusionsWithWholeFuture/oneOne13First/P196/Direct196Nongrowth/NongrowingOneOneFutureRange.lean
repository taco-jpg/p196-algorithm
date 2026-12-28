import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Full free-port D/U/R range; no Qzero or S/V reflected-zero premise. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.NongrowingOneOneFutureRange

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

theorem nongrowing_one_one_zero_reflected_range
    (d u r : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hi : i<L)
    (hNG : carry d L=0 ∧ carry u L=0)
    (hMaps : nextColumns d L i=u i ∧ nextColumns u L i=r i)
    (hLow : carry d i=1 ∧ carry u i=1 ∧ carry r i=0)
    (hBack : backCarry d L i=0 ∧ backCarry u L i=1 ∧ backCarry r L i=0) :
    9≤u i ∧ u i≤14 ∧ r i≤9 ∧
    carry u (i+1)=1 ∧ carry r (i+1)=0 ∧
    r i+20=2*u i+1+backCarry u L (i+1) ∧
    ((d i=4 ∧ carry d (i+1)=0 ∧ u i=9+backCarry d L (i+1) ∧
        r i+1=2*backCarry d L (i+1)+backCarry u L (i+1)) ∨
     (d i=5 ∧ carry d (i+1)=0 ∧ u i=11+backCarry d L (i+1) ∧
        r i=3+2*backCarry d L (i+1)+backCarry u L (i+1)) ∨
     (d i=6 ∧ carry d (i+1)=0 ∧ u i=13+backCarry d L (i+1) ∧
        r i=7+2*backCarry d L (i+1)+backCarry u L (i+1)) ∨
     (d i=9 ∧ carry d (i+1)=1 ∧ backCarry d L (i+1)=0 ∧
        u i=9 ∧ r i=0 ∧ backCarry u L (i+1)=1)) := by
  have hD := column_constraints d L i hd hi
  have hU := column_constraints u L i hu hi
  have hR := column_constraints r L i hr hi
  have hDU := nongrowing_balance d L i hd hi hNG.1
  have hUR := nongrowing_balance u L i hu hi hNG.2
  rw [hMaps.1,hLow.1,hBack.1] at hDU
  rw [hMaps.2,hLow.2.1,hBack.2.1] at hUR
  have hRSmall : r i≤9 := by omega
  have hULower : 9≤u i := by omega
  have hULow : carry u (i+1)=1 := by omega
  have hRLow : carry r (i+1)=0 := by omega
  have hUUpper : u i≤14 := by omega
  have hURExact : r i+20=2*u i+1+backCarry u L (i+1) := by omega
  have hDCases : d i=4 ∨ d i=5 ∨ d i=6 ∨ d i=9 := by omega
  refine ⟨hULower,hUUpper,hRSmall,hULow,hRLow,hURExact,?_⟩
  rcases hDCases with hFour | hFive | hSix | hNine
  · exact Or.inl ⟨hFour,by omega,by omega,by omega⟩
  · exact Or.inr (Or.inl ⟨hFive,by omega,by omega,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hSix,by omega,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hNine,by omega,by omega,by omega,by omega,by omega⟩))

#print axioms P196.Direct196Nongrowth.NongrowingOneOneFutureRange.nongrowing_one_one_zero_reflected_range
end P196.Direct196Nongrowth.NongrowingOneOneFutureRange
