import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Next-column bound after the D3 free-port profile and its adjacent guard consequence. No future guard, actual196 occurrence or whole-case conclusion is assumed. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeProfileNextColumnBound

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

theorem three_profile_next_column_bound
    (d u r : Nat → Nat) (L j : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hj : j<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hDU : nextColumns d L j=u j)
    (hUR : nextColumns u L j=r j)
    (hDLow : carry d j=0) (hULow : carry u j=0)
    (hRLow : carry r j=1) (hDBack : backCarry d L j=1)
    (hNotBoth : ¬(backCarry u L j=1 ∧ backCarry r L j=1)) :
    9≤d j ∧ d j≤17 ∧
    (d j=17 →
      backCarry d L (j+1)=0 ∧ u j=14 ∧
      carry d (j+1)=1 ∧ carry u (j+1)=1 ∧
      backCarry u L j=1 ∧ backCarry r L j=0 ∧
      r j=8+backCarry u L (j+1) ∧
      carry r (j+1)=backCarry u L (j+1) ∧
      backCarry u L (j+1)+backCarry r L (j+1)≤1 ∧
      8≤r j ∧ r j≤9) := by
  have hDC := column_constraints d L j hd hj
  have hUC := column_constraints u L j hu hj
  have hRC := column_constraints r L j hr hj
  have eD := nongrowing_balance d L j hd hj hDNG
  have eU := nongrowing_balance u L j hu hj hUNG
  rw [hDU] at eD
  rw [hUR] at eU
  have hLower : 9≤d j := by omega
  have hNotEighteen : d j≠18 := by
    intro hEighteen
    have hDNextLow : carry d (j+1)=1 := by omega
    have hULarge : 16≤u j := by omega
    have hUNextLow : carry u (j+1)=1 := by omega
    have hUBack : backCarry u L j=1 := by omega
    have hRLarge : 12≤r j := by omega
    have hRBack : backCarry r L j=1 := by omega
    exact hNotBoth ⟨hUBack,hRBack⟩
  have hUpper : d j≤17 := by omega
  refine ⟨hLower,hUpper,?_⟩
  intro hSeventeen
  have hDNextLow : carry d (j+1)=1 := by omega
  have hURange : 14≤u j ∧ u j≤15 := by omega
  have hUNextLow : carry u (j+1)=1 := by omega
  have hUBack : backCarry u L j=1 := by omega
  have hRBack : backCarry r L j=0 := by omega
  have hRSmall : r j≤9 := by omega
  have hDNextBack : backCarry d L (j+1)=0 := by omega
  have hUFourteen : u j=14 := by omega
  have hRProfile : r j=8+backCarry u L (j+1) := by omega
  have hRNextLow : carry r (j+1)=backCarry u L (j+1) := by omega
  have hNextBackSum : backCarry u L (j+1)+backCarry r L (j+1)≤1 := by omega
  exact ⟨hDNextBack,hUFourteen,hDNextLow,hUNextLow,hUBack,hRBack,
    hRProfile,hRNextLow,hNextBackSum,(by omega),hRSmall⟩

#print axioms P196.Direct196Nongrowth.ThreeProfileNextColumnBound.three_profile_next_column_bound
end P196.Direct196Nongrowth.ThreeProfileNextColumnBound
