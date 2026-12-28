import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Two consecutive D coefficients equal to ten contradict
only the SAME current raw DoubleLowGuard. All following reflected ports remain
actual carry values. No following S guard or extra after-bit assignment is used.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.TenTenFutureGuardObstruction
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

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


private theorem narrow_ten_bit (bit after : Nat)
    (hAfter : after≤1) (hLo : 10*bit≤10+after)
    (hHi : 10+after≤10*bit+9) : bit=1 := by
  omega

private theorem narrow_twenty_one (u : Nat)
    (hEq : u+20=21) : u=1 := by
  omega

private theorem narrow_next_one_two (u after : Nat)
    (hAfter : after≤1) (hEq : u+20=21+after) :
    u=1+after ∧ u≤2 := by
  omega

private theorem narrow_small_low_zero (x low nxt : Nat)
    (hX : x≤8) (hLow : low≤1) (hLo : 10*nxt≤x+low) :
    nxt=0 := by
  omega

private theorem narrow_small_back_zero (x after back : Nat)
    (hX : x≤5) (hAfter : after≤1) (hLo : 10*back≤x+after) :
    back=0 := by
  omega

private theorem narrow_next_five (r u after : Nat)
    (hU : u≤2) (hAfter : after≤1) (hEq : r=2*u+after) :
    r≤5 := by
  omega

private theorem narrow_thirteen (s : Nat)
    (hEq : s+10=23) : s=13 := by
  omega

private theorem thirteen_guard_impossible (x y : Nat)
    (hGuard : 13%5=0 ∨ (13%5=1 ∧ 2*x+y≤5) ∨
      (13%5=2 ∧ x=0 ∧ y≤1) ∨
      (13%5=4 ∧ (x=2 ∨ (x=1 ∧ 1≤y)))) : False := by
  have hMod : 13%5=3 := by decide
  rw [hMod] at hGuard
  rcases hGuard with hZero | hOne | hTwo | hFour
  · exact (by decide : (3 : Nat)≠0) hZero
  · exact (by decide : (3 : Nat)≠1) hOne.1
  · exact (by decide : (3 : Nat)≠2) hTwo.1
  · exact (by decide : (3 : Nat)≠4) hFour.1


theorem ten_ten_current_guard_impossible
    (d u r q s : Nat → Nat) (L i x y : Nat)
    (hd : Admissible L d) (hu : Admissible L u)
    (hr : Admissible L r) (hq : Admissible L q)
    (hi0 : 0<i) (hRoom : i+1<L)
    (hDNG : carry d L=0) (hUNG : carry u L=0)
    (hRNG : carry r L=0) (hQGrow : carry q L=1)
    (hDU : nextColumns d L i=u i)
    (hUR : nextColumns u L i=r i)
    (hRQ : nextColumns r L i=q i)
    (hQS : nextColumns q L i=s i)
    (hDUNext : nextColumns d L (i+1)=u (i+1))
    (hURNext : nextColumns u L (i+1)=r (i+1))
    (hLow : carry d i=0 ∧ carry u i=0 ∧ carry r i=1 ∧ carry q i=1)
    (hBack : backCarry d L i=1 ∧ backCarry u L i=0 ∧ backCarry r L i=0)
    (hD : d i=10) (hDNext : d (i+1)=10)
    (hQPrevious : q (i-1)=17) (hQBackPrevious : backCarry q L (i-1)=1)
    (hGuard : s i%5=0 ∨ (s i%5=1 ∧ 2*x+y≤5) ∨
      (s i%5=2 ∧ x=0 ∧ y≤1) ∨
      (s i%5=4 ∧ (x=2 ∨ (x=1 ∧ 1≤y)))) : False := by
  obtain ⟨hDL,hUL,hRL,hQL⟩ := hLow
  obtain ⟨hDB,hUB,hRB⟩ := hBack
  have hi : i<L := by omega
  have hIndex : i+1+1=i+2 := by omega
  have hDC := column_constraints d L i hd hi
  have hUC := column_constraints u L i hu hi
  have hRC := column_constraints r L i hr hi
  have hQC := column_constraints q L i hq hi
  have hDNC := column_constraints d L (i+1) hd hRoom
  have hUNC := column_constraints u L (i+1) hu hRoom
  have hRNC := column_constraints r L (i+1) hr hRoom
  have hDLowLo : 10*carry d (i+1)≤10+0 := by
    simpa only [hD,hDL] using hDC.2.2.2.2.2.1
  have hDLowHi : 10+0≤10*carry d (i+1)+9 := by
    simpa only [hD,hDL] using hDC.2.2.2.2.2.2.1
  have hDLNext := narrow_ten_bit (carry d (i+1)) 0
    (by decide) hDLowLo hDLowHi
  have hDAfterBit : backCarry d L (i+2)≤1 := by
    simpa only [hIndex] using hDNC.2.2.2.2.1
  have hDBackLo : 10*backCarry d L (i+1)≤10+backCarry d L (i+2) := by
    simpa only [hIndex,hDNext] using hDNC.2.2.2.2.2.2.2.1
  have hDBackHi : 10+backCarry d L (i+2)≤10*backCarry d L (i+1)+9 := by
    simpa only [hIndex,hDNext] using hDNC.2.2.2.2.2.2.2.2
  have hDBNext := narrow_ten_bit (backCarry d L (i+1))
    (backCarry d L (i+2)) hDAfterBit hDBackLo hDBackHi
  have eD := nongrowing_balance d L i hd hi hDNG
  have hUEquation : u i+20=21 := by
    simpa only [hDU,hD,hDL,hDB,hDLNext,hDBNext] using eD
  have hUOne := narrow_twenty_one (u i) hUEquation
  have hULowLo : 10*carry u (i+1)≤1+0 := by
    simpa only [hUOne,hUL] using hUC.2.2.2.2.2.1
  have hULNext := narrow_small_low_zero 1 0 (carry u (i+1))
    (by decide) (by decide) hULowLo
  have hDNextLowLo : 10*carry d (i+2)≤10+1 := by
    simpa only [hIndex,hDNext,hDLNext] using hDNC.2.2.2.2.2.1
  have hDNextLowHi : 10+1≤10*carry d (i+2)+9 := by
    simpa only [hIndex,hDNext,hDLNext] using hDNC.2.2.2.2.2.2.1
  have hDLTwo := narrow_ten_bit (carry d (i+2)) 1
    (by decide) hDNextLowLo hDNextLowHi
  have eDNext := nongrowing_balance d L (i+1) hd hRoom hDNG
  have hUNextEquation : u (i+1)+20=21+backCarry d L (i+2) := by
    simpa only [hIndex,hDUNext,hDNext,hDLNext,hDBNext,hDLTwo] using eDNext
  have hUNextBound := narrow_next_one_two (u (i+1)) (backCarry d L (i+2))
    hDAfterBit hUNextEquation
  have hUAfterBit : backCarry u L (i+2)≤1 := by
    simpa only [hIndex] using hUNC.2.2.2.2.1
  have hUNextBackLo :
      10*backCarry u L (i+1)≤u (i+1)+backCarry u L (i+2) := by
    simpa only [hIndex] using hUNC.2.2.2.2.2.2.2.1
  have hUBNext := narrow_small_back_zero (u (i+1))
    (backCarry u L (i+2)) (backCarry u L (i+1))
    (Nat.le_trans hUNextBound.2 (by decide : 2≤5)) hUAfterBit hUNextBackLo
  have eU := nongrowing_balance u L i hu hi hUNG
  have hRTwo : r i=2 := by
    simpa only [hUR,hUOne,hUL,hUB,hULNext,hUBNext,
      Nat.mul_zero,Nat.zero_add,Nat.add_zero] using eU
  have hRLowLo : 10*carry r (i+1)≤2+1 := by
    simpa only [hRTwo,hRL] using hRC.2.2.2.2.2.1
  have hRLNext := narrow_small_low_zero 2 1 (carry r (i+1))
    (by decide) (by decide) hRLowLo
  have hUNextLowLo : 10*carry u (i+2)≤u (i+1)+0 := by
    simpa only [hIndex,hULNext] using hUNC.2.2.2.2.2.1
  have hULTwo := narrow_small_low_zero (u (i+1)) 0 (carry u (i+2))
    (Nat.le_trans hUNextBound.2 (by decide : 2≤8)) (by decide) hUNextLowLo
  have eUNext := nongrowing_balance u L (i+1) hu hRoom hUNG
  have hRNextEquation : r (i+1)=2*u (i+1)+backCarry u L (i+2) := by
    simpa only [hIndex,hURNext,hULNext,hUBNext,hULTwo,
      Nat.mul_zero,Nat.zero_add,Nat.add_zero] using eUNext
  have hRNextBound := narrow_next_five (r (i+1)) (u (i+1))
    (backCarry u L (i+2)) hUNextBound.2 hUAfterBit hRNextEquation
  have hRAfterBit : backCarry r L (i+2)≤1 := by
    simpa only [hIndex] using hRNC.2.2.2.2.1
  have hRNextBackLo :
      10*backCarry r L (i+1)≤r (i+1)+backCarry r L (i+2) := by
    simpa only [hIndex] using hRNC.2.2.2.2.2.2.2.1
  have hRBNext := narrow_small_back_zero (r (i+1))
    (backCarry r L (i+2)) (backCarry r L (i+1))
    hRNextBound hRAfterBit hRNextBackLo
  have eR := nongrowing_balance r L i hr hi hRNG
  have hQFive : q i=5 := by
    simpa only [hRQ,hRTwo,hRL,hRB,hRLNext,hRBNext,
      Nat.mul_zero,Nat.zero_add,Nat.add_zero] using eR
  have hQLowLo : 10*carry q (i+1)≤5+1 := by
    simpa only [hQFive,hQL] using hQC.2.2.2.2.2.1
  have hQLNext := narrow_small_low_zero 5 1 (carry q (i+1))
    (by decide) (by decide) hQLowLo
  have hQBackLo : 10*backCarry q L i≤5+backCarry q L (i+1) := by
    simpa only [hQFive] using hQC.2.2.2.2.2.2.2.1
  have hQB := narrow_small_back_zero 5 (backCarry q L (i+1))
    (backCarry q L i) (by decide) hQC.2.2.2.2.1 hQBackLo
  have eQ := growing_balance q L i hq hi0 hi hQGrow
  have hSEquation : s i+10=23 := by
    simpa only [hQS,hQFive,hQPrevious,hQBackPrevious,hQL,hQLNext,hQB] using eQ
  have hSThirteen := narrow_thirteen (s i) hSEquation
  exact thirteen_guard_impossible x y (by
    simpa only [hSThirteen] using hGuard)

#print axioms ten_ten_current_guard_impossible
end P196.Direct196Nongrowth.TenTenFutureGuardObstruction
