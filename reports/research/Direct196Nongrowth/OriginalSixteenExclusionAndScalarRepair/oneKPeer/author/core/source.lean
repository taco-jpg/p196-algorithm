import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. A current-column lower bound under exact reflected-carry alternatives. No following map, future guard, or actual196 occurrence is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.NongrowingOneBackMinimum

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


private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he


private theorem not_ten_le_upper (x : Nat) (h : ¬10≤x) : x≤9 := by
  omega

private theorem reflected_one_small
    (x r : Nat) (hSmall : x≤9) (hBit : r≤1) (hLower : 10≤x+r) :
    x=9 ∧ r=1 := by
  omega

private theorem ten_carry (n : Nat)
    (hLower : 10*n≤10) (hUpper : 10≤10*n+9) : n=1 := by
  omega

private theorem twenty_cancel (x : Nat) (h : x+20=20) : x=0 := by
  omega

private theorem zero_carry (n : Nat) (h : 10*n≤0) : n=0 := by
  omega

private theorem small_reflected_zero
    (x b r : Nat) (hSmall : x≤1) (hBit : r≤1) (hLower : 10*b≤x+r) :
    b=0 := by
  omega

theorem nongrowing_one_back_minimum
    (k j c : Nat → Nat) (L i : Nat)
    (hk : Admissible L k) (hj : Admissible L j) (hc : Admissible L c)
    (hi : i<L)
    (hKNG : carry k L=0) (hJNG : carry j L=0)
    (hKJ : nextColumns k L i=j i) (hJC : nextColumns j L i=c i)
    (hLow : carry k i=1 ∧ carry j i=0)
    (hBackK : backCarry k L i=1)
    (hBackJC : backCarry j L i=1 ∨ backCarry c L i=1) :
    10≤k i := by
  apply Classical.byContradiction
  intro hNot
  have hSmall : k i≤9 := not_ten_le_upper (k i) hNot
  rcases column_constraints k L i hk hi with
    ⟨hKBound,hKLowBit,hKNextBit,hKBackBit,hKAfterBit,hKOrdLo,hKOrdHi,hKRefLo,hKRefHi⟩
  rcases column_constraints j L i hj hi with
    ⟨hJBound,hJLowBit,hJNextBit,hJBackBit,hJAfterBit,hJOrdLo,hJOrdHi,hJRefLo,hJRefHi⟩
  rcases column_constraints c L i hc hi with
    ⟨hCBound,hCLowBit,hCNextBit,hCBackBit,hCAfterBit,hCOrdLo,hCOrdHi,hCRefLo,hCRefHi⟩
  have hKReflect : 10≤k i+backCarry k L (i+1) := by
    simpa only [hBackK] using hKRefLo
  have hKPair := reflected_one_small
    (k i) (backCarry k L (i+1)) hSmall hKAfterBit hKReflect
  have hKNext : carry k (i+1)=1 := ten_carry (carry k (i+1))
    (by simpa only [hKPair.1,hLow.1] using hKOrdLo)
    (by simpa only [hKPair.1,hLow.1] using hKOrdHi)
  have hKBalance := nongrowing_balance k L i hk hi hKNG
  rw [hKJ,hLow.1,hBackK,hKPair.1,hKNext,hKPair.2] at hKBalance
  have hJZero : j i=0 := twenty_cancel (j i) hKBalance
  have hJNext : carry j (i+1)=0 := zero_carry (carry j (i+1))
    (by simpa only [hJZero,hLow.2] using hJOrdLo)
  have hJSmall : j i≤1 := by rw [hJZero]; decide
  have hJBackZero := small_reflected_zero
    (j i) (backCarry j L i) (backCarry j L (i+1))
    hJSmall hJAfterBit hJRefLo
  have hJBalance := nongrowing_balance j L i hj hi hJNG
  rw [hJC,hLow.2,hJZero,hJNext,hJBackZero] at hJBalance
  have hCValue : c i=backCarry j L (i+1) := by
    simpa only [Nat.add_zero,Nat.zero_add,Nat.mul_zero] using hJBalance
  have hCSmall : c i≤1 := hCValue.le.trans hJAfterBit
  have hCBackZero := small_reflected_zero
    (c i) (backCarry c L i) (backCarry c L (i+1))
    hCSmall hCAfterBit hCRefLo
  rcases hBackJC with hJOne | hCOne
  · cases (hJBackZero.symm.trans hJOne)
  · cases (hCBackZero.symm.trans hCOne)

#print axioms P196.Direct196Nongrowth.NongrowingOneBackMinimum.nongrowing_one_back_minimum
end P196.Direct196Nongrowth.NongrowingOneBackMinimum
