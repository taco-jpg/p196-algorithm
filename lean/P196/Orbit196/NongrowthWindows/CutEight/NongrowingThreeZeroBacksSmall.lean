import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.NongrowingThreeZeroBacksSmall

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

theorem nongrowing_three_zero_backs_small (d u r : Nat → Nat) (L i : Nat)
    (hd : Admissible L d) (hu : Admissible L u) (hr : Admissible L r)
    (hi : i<L) (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hDU : nextColumns d L i=u i) (hUR : nextColumns u L i=r i)
    (hDLow : carry d i=1) (hULow : carry u i=0)
    (hDBack : backCarry d L i=0) (hUBack : backCarry u L i=0)
    (hRBack : backCarry r L i=0) :
    d i≤1 ∧ u i≤4 ∧
    carry d (i+1)=0 ∧ carry u (i+1)=0 ∧
    u i=2*d i+1+backCarry d L (i+1) ∧
    r i=2*u i+backCarry u L (i+1) := by
  have hDReflected := back_bounds d L i hd hi
  have hUReflected := back_bounds u L i hu hi
  have hRReflected := back_bounds r L i hr hi
  have hDUpper : d i≤9 := by omega
  have hUUpper : u i≤9 := by omega
  have hRUpper : r i≤9 := by omega
  have hDLowBounds := low_bounds d i
  have hULowBounds := low_bounds u i
  have hULowNext : carry u (i+1)=0 := by omega
  have hDRelation := ng_relation d L i hd hi hDNG
  rw [hDU] at hDRelation
  have hURelation := ng_relation u L i hu hi hUNG
  rw [hUR] at hURelation
  have hUFour : u i≤4 := by omega
  have hDLowNext : carry d (i+1)=0 := by omega
  have hDOne : d i≤1 := by omega
  have hUExact : u i=2*d i+1+backCarry d L (i+1) := by omega
  have hRExact : r i=2*u i+backCarry u L (i+1) := by omega
  exact ⟨hDOne,hUFour,hDLowNext,hULowNext,hUExact,hRExact⟩

end P196.Direct196Nongrowth.NongrowingThreeZeroBacksSmall
