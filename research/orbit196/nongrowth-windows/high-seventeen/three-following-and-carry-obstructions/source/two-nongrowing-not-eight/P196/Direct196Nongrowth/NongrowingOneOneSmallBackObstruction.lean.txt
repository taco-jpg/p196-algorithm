import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Two nongrowing actual columns with lower carries one/one, reflected D zero, and a U/R reflected sum at most one exclude current D eight. All following reflected bits remain free. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap

namespace Direct196Nongrowth.NongrowingOneOneSmallBackObstruction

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

theorem one_one_zero_back_ne_eight
    (d u r : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hi : i<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hDU : nextColumns d L i=u i) (hUR : nextColumns u L i=r i)
    (hDLow : carry d i=1) (hULow : carry u i=1)
    (hDBack : backCarry d L i=0)
    (hBackSum : backCarry u L i+backCarry r L i≤1) :
    d i≠8 := by
  intro hEight
  obtain ⟨hDBound,hDLowBound,hDNextLowBound,hDBackBound,hDNextBackBound,
    hDLowMin,hDLowMax,hDBackMin,hDBackMax⟩ := column_constraints d L i hd hi
  obtain ⟨hUBound,hULowBound,hUNextLowBound,hUBackBound,hUNextBackBound,
    hULowMin,hULowMax,hUBackMin,hUBackMax⟩ := column_constraints u L i hu hi
  obtain ⟨hRBound,hRLowBound,hRNextLowBound,hRBackBound,hRNextBackBound,
    hRLowMin,hRLowMax,hRBackMin,hRBackMax⟩ := column_constraints r L i hr hi
  have hDUEq := nongrowing_balance d L i hd hi hDNG
  have hUREq := nongrowing_balance u L i hu hi hUNG
  rw [hDU] at hDUEq
  rw [hUR] at hUREq
  have hDNextLow : carry d (i+1)=0 := by omega
  have hUValue : u i=17+backCarry d L (i+1) := by omega
  have hUBack : backCarry u L i=1 := by omega
  have hUNextLow : carry u (i+1)=1 := by omega
  have hRBack : backCarry r L i=0 := by omega
  have hRLarge : 15≤r i := by omega
  omega

end Direct196Nongrowth.NongrowingOneOneSmallBackObstruction
